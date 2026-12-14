//
// Copyright 2022 The Project Oak Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
//

use alloc::{boxed::Box, ffi::CString, vec, vec::Vec};
use core::{
    mem::size_of,
    ops::{Bound, Range, RangeBounds},
};

use oak_hal::{MAX_PHYS_ADDR, MAX_PHYS_ADDR_BITS};
use oak_linux_boot_params::{
    BootE820Entry, BootParams, E820EntryType, KernelInfo, SetupDataNode, XLoadFlags,
};
use x86_64::{
    PhysAddr,
    structures::paging::{PageSize, PhysFrame, Size4KiB, frame::PhysFrameRange},
};
use zerocopy::{FromBytes, IntoBytes, little_endian::U32};

use crate::{BOOT_ALLOC, Measured, cmos::Cmos, fw_cfg::FwCfg};

/// Minimum setup data length indexed by stage0 (covers the `ramdisk_image` and
/// `ramdisk_size` fields at offsets `0x218..0x220`).
const MIN_SETUP_DATA_SIZE: usize = 0x220;

/// Maximum size in bytes of a Linux x86 setup data blob buffered in the
/// short-term heap.
///
/// The x86 boot protocol defines `setup_sects` as a `u8` count of 512-byte
/// sectors, capping valid setup data at `(255 + 1) * 512 = 128 KiB`.
/// See <https://www.kernel.org/doc/html/latest/arch/x86/boot.html#the-real-mode-kernel-header>.
const MAX_SETUP_DATA_SIZE: usize = 128 * 1024;

fn validate_setup_data_size(size: usize) {
    assert!(
        (MIN_SETUP_DATA_SIZE..=MAX_SETUP_DATA_SIZE).contains(&size),
        "setup data size {size} out of bounds"
    );
}

/// Top 16 MiB below 4 GiB reserved for the x86 PC firmware ROM decode window.
///
/// The stage0 firmware ROM (BFV) lives at the top of this window and is
/// pre-mapped at launch (`BIOS_SIZE <= 16M` is enforced in `layout.ld`), so
/// host-supplied E820 `RAM` must never overlap this range.
pub const FIRMWARE_ROM_GUARD: Range<u64> = 0xFF00_0000..0x1_0000_0000;

/// Errors returned by [`validate_acceptance_range`] when a candidate memory
/// range cannot be accepted safely.
#[derive(thiserror::Error, Debug, Clone, PartialEq, Eq)]
pub enum AcceptanceRangeError {
    #[error("inverted memory range [{start:#x}, {end:#x})")]
    Inverted { start: u64, end: u64 },
    #[error("memory range [{start:#x}, {end:#x}) is below allowed acceptance floor {min_addr:#x}")]
    BelowMinAddr { start: u64, end: u64, min_addr: u64 },
    #[error("memory range [{start:#x}, {end:#x}) overlaps firmware ROM window")]
    OverlapsFirmwareRom { start: u64, end: u64 },
    #[error("invalid physical address range [{start:#x}, {end:#x})")]
    InvalidPhysAddr { start: u64, end: u64 },
}

/// Validates a half-open guest physical RAM range `[range.start, range.end)`
/// before hardware memory acceptance and rounds it inward to 4 KiB page
/// frames.
///
/// Returns an empty `PhysFrameRange<Size4KiB>` if the range is empty or
/// contains no full 4 KiB page. Returns `Err` if the range is inverted, starts
/// below `min_addr` (such as [`crate::PRE_ACCEPTED_LOW_MEMORY_END`] or
/// [`crate::LOW_MEMORY_ACCEPT_LIMIT`]), overlaps [`FIRMWARE_ROM_GUARD`], or
/// has a non-canonical x86-64 physical address.
pub fn validate_acceptance_range(
    range: Range<u64>,
    min_addr: u64,
) -> Result<PhysFrameRange<Size4KiB>, AcceptanceRangeError> {
    if range.start > range.end {
        return Err(AcceptanceRangeError::Inverted { start: range.start, end: range.end });
    }
    if range.start < min_addr {
        return Err(AcceptanceRangeError::BelowMinAddr {
            start: range.start,
            end: range.end,
            min_addr,
        });
    }

    // SECURITY: Defense-in-depth against host-supplied ranges overlapping the
    // pre-mapped firmware ROM window (BFV). Hardware double-acceptance traps
    // (SEV-SNP PVALIDATE CF=1 / TDX ALREADY_ACCEPTED) are the primary
    // mitigation; this check fails before any PSC or TDCALL is issued.
    if range.start < FIRMWARE_ROM_GUARD.end && range.end > FIRMWARE_ROM_GUARD.start {
        return Err(AcceptanceRangeError::OverlapsFirmwareRom {
            start: range.start,
            end: range.end,
        });
    }

    let (Ok(_), Ok(raw_end)) = (PhysAddr::try_new(range.start), PhysAddr::try_new(range.end))
    else {
        return Err(AcceptanceRangeError::InvalidPhysAddr { start: range.start, end: range.end });
    };

    let end_frame = PhysFrame::<Size4KiB>::containing_address(raw_end);
    let start_frame = match range.start.checked_next_multiple_of(Size4KiB::SIZE) {
        Some(aligned_start) if aligned_start < end_frame.start_address().as_u64() => {
            // `aligned_start < end_frame.start_address() <= raw_end`, so it is
            // canonical and 4 KiB-aligned.
            PhysFrame::from_start_address(PhysAddr::new(aligned_start)).unwrap()
        }
        _ => end_frame,
    };
    Ok(PhysFrame::range(start_frame, end_frame))
}

/// Boot metadata for the Linux kernel.
///
/// This wraps one 4K page that contains the memory map and pointers to other
/// information needed for the kernel to boot (e.g. the command line, or SEV
/// metadata).
#[repr(transparent)]
#[derive(Debug)]
pub struct ZeroPage {
    inner: BootParams,
}

impl Default for ZeroPage {
    fn default() -> Self {
        Self::new()
    }
}

pub const BOOT_LOADER_TYPE_UNDEFINED: u8 = 0xFF;

impl ZeroPage {
    /// Constructs a empty zero page, filling in some magic values needed by the
    /// kernel.
    pub fn new() -> Self {
        let mut zero_page = BootParams::zeroed();
        // Magic constants.
        // See https://www.kernel.org/doc/html/latest/arch/x86/boot.html#the-real-mode-kernel-header for more details.
        zero_page.hdr.type_of_loader = BOOT_LOADER_TYPE_UNDEFINED; // loader type undefined
        zero_page.hdr.boot_flag = 0xAA55; // magic number
        zero_page.hdr.header = 0x53726448; // Magic "HdrS" string
        zero_page.hdr.kernel_alignment = 0x1000000; // Magic number from crosvm source.

        ZeroPage { inner: zero_page }
    }

    /// Fills the setup header fields with information from the kernel setup
    /// data if it is available on the fw_cfg device.
    ///
    /// The fw_cfg device will only provide this data when booting a compressed
    /// bzImage kernel, as it is split off from start of the bzImage file.
    ///
    /// See <https://www.kernel.org/doc/html/v6.3/x86/boot.html> for more information.
    ///
    /// Buffers the setup data in the global short-term heap (which must already
    /// be initialized) and panics if its size is outside
    /// `[MIN_SETUP_DATA_SIZE, MAX_SETUP_DATA_SIZE]`. Returns the normalized
    /// setup data buffer and its SHA2-256 digest if present, or `None`
    /// otherwise.
    pub fn try_fill_hdr_from_setup_data<P: crate::Platform>(
        &mut self,
        fw_cfg: &mut FwCfg<P>,
    ) -> Option<(Box<[u8]>, [u8; 32])> {
        let file = fw_cfg.get_setup_file()?;
        let size = file.size();
        validate_setup_data_size(size);
        let mut buf = vec![0u8; size].into_boxed_slice();
        let actual_size = fw_cfg.read_file(&file, &mut buf).expect("could not read setup data");
        assert_eq!(actual_size, size, "setup data did not match expected size");
        let measurement = self.fill_hdr_from_setup_data(&mut buf);
        Some((buf, measurement))
    }

    fn fill_hdr_from_setup_data(&mut self, buf: &mut [u8]) -> [u8; 32] {
        validate_setup_data_size(buf.len());
        // The initial ram disk location and size are not constant. We will
        // overwrite it later anyway, so we overwrite it with zeros before
        // measuring so we can get consistent measurement. See <https://www.kernel.org/doc/html/v6.7/arch/x86/boot.html> for
        // information on the field offsets.
        *U32::mut_from_bytes(&mut buf[0x218..0x21C]).expect("invalid slice for initrd location") =
            U32::ZERO;
        *U32::mut_from_bytes(&mut buf[0x21C..0x220]).expect("invalid slice for initrd size") =
            U32::ZERO;

        let measurement = buf.measure();

        // The header information starts at offset 0x01F1 from the start of the
        // setup data.
        let hdr_start = 0x1F1usize;
        // We can determine the end of the setup header information by adding
        // the value of the byte at offset 0x201 to the value 0x202. That byte
        // is supplied by the untrusted host, and a newer kernel may declare a
        // header larger than the one we keep, so clamp the range to the size of
        // `hdr` and to the data we read.
        let dest = self.inner.hdr.as_mut_bytes();
        let hdr_end =
            (0x202usize + (buf[0x201] as usize)).min(hdr_start + dest.len()).min(buf.len());
        let src = &buf[hdr_start..hdr_end];
        // If we are loading an older kernel, the setup header might be a bit
        // shorter. New fields for more recent versions of the boot protocol are
        // added to the end of the setup header and there is padding after
        // header, so the resulting data stucture should still be understood
        // correctly by the kernel.
        dest[..src.len()].copy_from_slice(src);
        measurement
    }

    /// Fills the E820 memory map (layout of the physical memory of the machine)
    /// in the zero page.
    ///
    /// Uses [`crate::FirmwarePlatform::prefill_e820_table`] when the platform
    /// provides a memory map (such as the TDX HOB list); otherwise reads
    /// `"etc/e820"` from QEMU `fw_cfg` and falls back to querying RTC NVRAM.
    pub fn fill_e820_table<P: crate::Platform + crate::FirmwarePlatform>(
        &mut self,
        fw_cfg: &mut FwCfg<P>,
    ) {
        // Use the platform-specific memory map if the platform provides one;
        // abort on malformed input rather than silently falling back to fw_cfg.
        let e820_entries = match P::prefill_e820_table(&mut self.inner.e820_table)
            .expect("prefilling E820 table from platform")
        {
            Some(e820_entries) => e820_entries,
            None => {
                log::debug!("using fw_cfg to create the E820 table");
                // Safety: BootE820Entry has the same structure as what qemu
                // uses, and we're limiting ourselves to up to 128 entries.
                match unsafe { fw_cfg.read_file_by_name(c"etc/e820", &mut self.inner.e820_table) } {
                    Ok(len_bytes) => len_bytes / size_of::<BootE820Entry>(),
                    Err(err) => {
                        log::warn!("failed to read 'etc/e820': {}, falling back to CMOS", err);

                        // We don't support the early reservation entries, so
                        // panic if there are any.
                        if fw_cfg.read_e820_reservation_table_size().unwrap_or(0) > 0 {
                            panic!("QEMU_E820_RESERVATION_TABLE was not empty!");
                        }

                        build_e820_from_nvram::<P>(&mut self.inner.e820_table)
                            .expect("failed to read from CMOS")
                    }
                }
            }
        };

        self.inner.e820_table[..e820_entries].sort_unstable_by_key(|x| x.addr());
        self.inner.e820_entries = e820_entries as u8;
        self.validate_e820_table(P::guest_phys_addr_size());
        self.apply_legacy_memory_layout();

        for entry in self.inner.e820_table() {
            log::debug!(
                "early E820 entry: [{:#018x}-{:#018x}), len {}, type {}",
                entry.addr(),
                entry.addr() + entry.size(),
                entry.size(),
                entry.entry_type().unwrap()
            );
        }
    }

    /// Overrides the layout of the legacy region [0xA0000,0x100000), whatever
    /// the VMM put there.
    fn apply_legacy_memory_layout(&mut self) {
        // We leave a gap in the region [0xA0000,0xC0000) since historically
        // this contained the VGA frame buffer.
        self.ensure_e820_gap(0xA_0000, 0x2_0000);
        // Reserve [0xC0000,0x100000) (the option ROM area and the SMBIOS range)
        // as Stage0 initializes this memory to handle legacy scans of it.
        // Besides the SMBIOS entry point search, Linux scans [0x80000,0x100000)
        // minus the VGA window for an iBFT on every non-EFI boot
        // (`reserve_ibft_region()`, <https://github.com/torvalds/linux/blob/master/drivers/firmware/iscsi_ibft_find.c>).
        // Left unvalidated under SEV-SNP, that read of 0xC0000 kills the kernel
        // with "Unsupported exit-code 0x404 in early #VC exception".
        self.insert_e820_entry(BootE820Entry::new(0xC_0000, 0x4_0000, E820EntryType::RESERVED));
    }

    /// Returns a reference to the E820 table inside the zero page.
    pub fn e820_table(&self) -> &[BootE820Entry] {
        self.inner.e820_table()
    }

    /// Yields address ranges of E820 entries with `entry_type` clipped to
    /// `window`.
    ///
    /// E820 address range descriptors are defined in ACPI 6.5 Section 15.1:
    /// <https://uefi.org/specs/ACPI/6.5/15_System_Address_Map_Interfaces.html#int-15h-e820h---query-system-address-map>.
    ///
    /// Panics if any matching entry overflows `u64` when computing `addr +
    /// size`.
    pub fn e820_ranges_in(
        &self,
        entry_type: E820EntryType,
        window: impl RangeBounds<u64>,
    ) -> impl Iterator<Item = Range<u64>> + '_ {
        let window_start = match window.start_bound() {
            Bound::Included(&s) => Some(s),
            Bound::Excluded(&s) => s.checked_add(1),
            Bound::Unbounded => Some(0),
        };
        let window_end = match window.end_bound() {
            Bound::Included(&e) => e.saturating_add(1),
            Bound::Excluded(&e) => e,
            Bound::Unbounded => u64::MAX,
        };
        self.e820_table().iter().filter_map(move |entry| {
            if entry.entry_type() != Some(entry_type) {
                return None;
            }
            let start = entry.addr() as u64;
            let end = start.checked_add(entry.size() as u64).unwrap_or_else(|| {
                panic!("invalid E820 entry [{:#x}, +{:#x})", entry.addr(), entry.size())
            });
            let window_start = window_start?;
            let clipped_start = start.max(window_start);
            let clipped_end = end.min(window_end);
            (clipped_start < clipped_end).then_some(clipped_start..clipped_end)
        })
    }

    /// Inserts a new entry into the E820 table in the appropriate position
    /// (sorted by start address).
    ///
    /// If the new entry overlaps with one or more existing entries in the
    /// table, the effect depends on the entry type:
    ///
    /// - If the new entry has the same type as the existing entry the entries
    ///   will be merged into a single entry. Two adjacent entries of the same
    ///   type will also be merged.
    /// - If the new entry has a different type the new entry will be inserted
    ///   as is and the existing entry will be modified (trimmed or split into
    ///   two entries) to avoid the overlap.
    pub fn insert_e820_entry(&mut self, entry: BootE820Entry) {
        // Find the index where the entry must be inserted.
        let mut index = (0..(self.inner.e820_entries as usize))
            .find(|i| entry.addr() <= self.inner.e820_table[*i].addr())
            .unwrap_or(self.inner.e820_entries as usize);
        // Check whether the new entry overlaps with the previous entry.
        if index > 0 && self.inner.e820_table[index - 1].end() >= entry.addr() {
            let mut overlapping = self.inner.e820_table[index - 1];
            if overlapping.entry_type() == entry.entry_type() {
                // Merge the entry with the previous one.
                if overlapping.end() < entry.end() {
                    overlapping.set_size(entry.end() - overlapping.addr());
                    // Copy the modified overlapping entry back.
                    self.inner.e820_table[index - 1] = overlapping;
                }
                index -= 1;
            } else {
                if overlapping.end() > entry.end() {
                    // Split the overlapping range.
                    self.inner.insert_e820_entry(
                        BootE820Entry::new(
                            entry.end(),
                            overlapping.end() - entry.end(),
                            overlapping.entry_type().expect("invalid entry type"),
                        ),
                        index as u8,
                    );
                }

                // Trim the previous one to remove the overlap.
                overlapping.set_size(entry.addr() - overlapping.addr());
                self.inner.insert_e820_entry(entry, index as u8);
                // Copy the modified overlapping entry back.
                self.inner.e820_table[index - 1] = overlapping;
            }
        } else {
            self.inner.insert_e820_entry(entry, index as u8);
        }

        // Check whether the new entry overlaps with any existing later entries.
        let mut entry = self.inner.e820_table[index];
        let mut current = index + 1;
        while current < self.inner.e820_entries as usize
            && entry.end() >= self.inner.e820_table[current].addr()
        {
            if entry.end() >= self.inner.e820_table[current].end() {
                // The new entry completely covers the current one.
                self.inner.delete_e820_entry(current as u8);
            } else if entry.entry_type() == self.inner.e820_table[current].entry_type() {
                // Merge the entries.
                entry.set_size(self.inner.e820_table[current].end() - entry.addr());
                self.inner.delete_e820_entry(current as u8);
            } else {
                // Move and shrink the next entry.
                self.inner.e820_table[current]
                    .set_size(self.inner.e820_table[current].end() - entry.end());
                self.inner.e820_table[current].set_addr(entry.end());
                current += 1;
            }
        }

        // Copy the modified entry back.
        self.inner.e820_table[index] = entry;
    }

    /// Ensures that there are no E820 entries in a range.
    ///
    /// If the gap overlaps with one or more existing entries in the table, they
    /// will be either trimmed or deleted to ensure that there are no entries
    /// covering the gap.
    pub fn ensure_e820_gap(&mut self, start: usize, size: usize) {
        let end = start + size;
        while let Some(index) = (0..(self.inner.e820_entries as usize)).find(|i| {
            let entry = self.inner.e820_table[*i];
            end > entry.addr() && start < entry.end()
        }) {
            let mut entry = self.inner.e820_table[index];
            if entry.addr() < start && entry.end() > end {
                // The entry extends past the gap on both sides, split it.
                let new_entry = BootE820Entry::new(
                    end,
                    entry.end() - end,
                    entry.entry_type().expect("invalid entry type"),
                );
                entry.set_size(start - entry.addr());
                self.inner.e820_table[index] = entry;
                self.insert_e820_entry(new_entry)
            } else if entry.addr() >= start && entry.end() <= end {
                // The entry fits in the gap.
                self.inner.delete_e820_entry(index as u8);
            } else if entry.addr() < start {
                // The entry overlaps with the start of the gap.
                entry.set_size(start - entry.addr());
                self.inner.e820_table[index] = entry;
            } else {
                // The entry overlaps with the end of the gap.
                entry.set_size(entry.end() - end);
                entry.set_addr(end);
                self.inner.e820_table[index] = entry;
            }
        }
    }

    /// Checks if the given range is _not_ covered by any entries int he memory
    /// map.
    pub fn check_e820_gap(&self, range: Range<usize>) -> bool {
        !self
            .e820_table()
            .iter()
            .any(|&entry| entry.addr() < range.end && entry.end() > range.start)
    }

    fn validate_e820_table(&self, guest_phys_addr_bits: u8) {
        let entries = self.e820_table();
        assert!(!entries.is_empty(), "empty E820 table");

        // Non-RAM RESERVED entries such as AMD's 1 TiB HT hole may end at
        // `1 << phys_bits`, while RAM entries must stay strictly below
        // `private_gpa_limit` so even the exclusive end address never sets the
        // encryption/shared bit or fails `PhysAddr::try_new`.
        let private_gpa_limit = 1u64 << guest_phys_addr_bits.min(MAX_PHYS_ADDR_BITS);

        for entry in entries {
            let Some(entry_type) = entry.entry_type() else {
                panic!("unrecognized E820 entry type");
            };
            assert!(entry_type != E820EntryType::INVALID, "uninitialized E820 entry");
            assert!(entry.size() > 0, "zero-length E820 entry at {:#x}", entry.addr());
            let start = entry.addr() as u64;
            let end =
                entry.addr().checked_add(entry.size()).expect("E820 entry address range overflow")
                    as u64;
            assert!(
                end <= MAX_PHYS_ADDR,
                "E820 entry [{:#x}, {:#x}) exceeds 52-bit physical address limit",
                start,
                end
            );
            if entry_type == E820EntryType::RAM {
                assert!(
                    end < private_gpa_limit,
                    "E820 RAM entry [{:#x}, {:#x}) reaches or exceeds private GPA limit {:#x}",
                    start,
                    end,
                    private_gpa_limit
                );
                assert!(
                    !(start < FIRMWARE_ROM_GUARD.end && end > FIRMWARE_ROM_GUARD.start),
                    "E820 RAM entry [{:#x}, {:#x}) overlaps firmware ROM window",
                    start,
                    end
                );
            }
        }

        for pair in entries.windows(2) {
            assert!(
                pair[0].end() <= pair[1].addr(),
                "overlapping or unsorted E820 entries: [{:#x}, {:#x}) and [{:#x}, {:#x})",
                pair[0].addr(),
                pair[0].end(),
                pair[1].addr(),
                pair[1].end()
            );
        }
    }

    pub fn find_e820_entry(&self, addr: usize) -> Option<&BootE820Entry> {
        self.e820_table().iter().find(|&entry| entry.addr() <= addr && entry.end() > addr)
    }

    /// Updates the physical address of the ACPI RSDP table in the zero page.
    pub fn set_acpi_rsdp_addr(&mut self, addr: PhysAddr) {
        self.inner.acpi_rsdp_addr = addr.as_u64();
    }

    /// Updates the pointer to the command line parameter string in the zero
    /// page.
    pub fn set_cmdline<T: AsRef<str>>(&mut self, cmdline: T) {
        let cmdline =
            CString::new(cmdline.as_ref().as_bytes()).expect("invalid kernel command-line");
        let source = cmdline.as_bytes_with_nul();
        // Create and leak a buffer in the boot allocator so that it can outlive
        // Stage 0.
        let mut buf = Vec::with_capacity_in(source.len(), &BOOT_ALLOC);
        buf.resize(buf.capacity(), 0u8);
        buf.copy_from_slice(source);
        let buf = buf.leak();
        self.inner.hdr.cmd_line_ptr = buf.as_ptr() as u32;
        // As per the Linux boot protocol `cmdline_size` does not include the
        // trailing \0.
        self.inner.hdr.cmdline_size = cmdline.as_bytes().len() as u32;
    }

    /// Prepends a `setup_data` node to the linked list in `hdr.setup_data`.
    ///
    /// `setup_data` needs to be mutable because underneath the covers it's a
    /// C-style linked list, and we need to assign the pointer to the next
    /// value in the list to the `next` field in its header.
    pub fn add_setup_data<T: SetupDataNode + ?Sized>(&mut self, setup_data: &'static mut T) {
        // Put our header as the first element in the linked list.
        let header = setup_data.setup_data_header_mut();
        header.next = self.inner.hdr.setup_data;
        self.inner.hdr.setup_data = core::ptr::from_ref(header) as u64;
    }

    /// Sets the address and size of the initial RAM disk.
    pub fn set_initial_ram_disk(&mut self, ram_disk: &'static [u8]) {
        // The address of the RAM disk will always be in the lower 32-bit range
        // of virtual memory since we only identity-map the first 1GiB of RAM
        // and QEMU only provides 32-bit addresses via the fw_cfg device.
        self.inner.hdr.ramdisk_image = ram_disk.as_ptr() as u64 as u32;
        // The size of the RAM disk will always fit into 32 bits since we only
        // map a maximum of 1GiB of RAM.
        self.inner.hdr.ramdisk_size = ram_disk.len() as u32;
    }

    /// Sets the type of loader for direct kernel boot
    pub fn set_type_of_loader(&mut self, loader_type: u8) {
        self.inner.hdr.type_of_loader = loader_type;
    }

    /// Returns the linear memory size starting at the kernel load address
    /// required for kernel initialization and in-place decompression, as
    /// specified by the `init_size` field of the setup header.
    ///
    /// See <https://www.kernel.org/doc/html/latest/arch/x86/boot.html> for more
    /// details.
    pub fn kernel_init_size(&self) -> usize {
        self.inner.hdr.init_size as usize
    }
    /// Parses the kernel's read-only [`KernelInfo`] structure from the
    /// protected-mode `kernel_image` when the boot protocol is 2.15+ and
    /// `hdr.kernel_info_offset` is non-zero.
    pub fn kernel_info<'a>(&self, kernel_image: &'a [u8]) -> Option<&'a KernelInfo> {
        self.inner.hdr.kernel_info(kernel_image)
    }

    /// Returns the recognized extended boot protocol flags from
    /// `hdr.xloadflags`, truncating newer kernel flags unknown to
    /// `oak_linux_boot_params`.
    pub fn xloadflags(&self) -> XLoadFlags {
        XLoadFlags::from_bits_truncate(self.inner.hdr.xloadflags)
    }
}

/// Builds an E820 table by reading the low and high memory amount from CMOS.
///
/// The code is largely based on what SeaBIOS is doing (see `qemu_preinit()` and
/// `qemu_cfg_e820()` in <https://github.com/qemu/seabios/blob/b0d61ecef66eb05bd7a4eb7ada88ec5dab06dfee/src/fw/paravirt.c>),
/// but <https://wiki.osdev.org/Detecting_Memory_%28x86%29> is also a good read on the topic.
fn build_e820_from_nvram<P: crate::Platform>(
    e820_table: &mut [BootE820Entry],
) -> Result<usize, &'static str> {
    // Safety: (a) fw_cfg is available, so we're running under QEMU(ish) and (b)
    // there was no pre-built E820 table in fw_cfg; thus, we can reasonably
    // expect CMOS to available, as that's what SeaBIOS would use in that
    // situation to build the E820 table.
    let mut cmos = unsafe { Cmos::new::<P>() };
    let mut rs = cmos.low_ram_size()?;
    let high = cmos.high_ram_size()?;

    if rs <= 0x100000 {
        panic!("not enough RAM available: only {rs} bytes");
    }

    // Time to put all that we know together.
    // First, we'll leave the top 256K just below the 4G mark reserved for the
    // BIOS itself. Second, leave the last 4 pages of low memory as reserved
    // just below the BIOS area as reserved; according to SeaBIOS, KVM stores
    // some data structures there. Thus, the maximum memory we can have under 4G
    // is 0x1_0000_0000 - (44 * 0x1000) = 0xFFFB_C000.
    if rs > 0xFFFB_C000 {
        rs = 0xFFFB_C000;
    };
    let mut e820_entries = 2;
    e820_table[0] = BootE820Entry::new(0, rs as usize, E820EntryType::RAM);
    e820_table[1] =
        BootE820Entry::new(0xFFFB_C000, 0x1_0000_0000 - 0xFFFB_C000, E820EntryType::RESERVED);

    if high > 0 {
        e820_entries += 1;
        e820_table[2] = BootE820Entry::new(0x1_0000_0000, high as usize, E820EntryType::RAM);
    }

    Ok(e820_entries)
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;

    use super::*;
    use crate::LOW_MEMORY_ACCEPT_LIMIT;

    #[test]
    pub fn insert_e820_entry_empty_table() {
        let expected = [BootE820Entry::new(0, 100, E820EntryType::RAM)];
        let mut zero_page = ZeroPage::new();

        zero_page.insert_e820_entry(BootE820Entry::new(0, 100, E820EntryType::RAM));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn insert_e820_entry_fill_gap() {
        let expected = [BootE820Entry::new(0, 100, E820EntryType::RAM)];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 40, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(60, 40, E820EntryType::RAM));

        zero_page.insert_e820_entry(BootE820Entry::new(40, 20, E820EntryType::RAM));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn insert_e820_entry_fill_gap_overlapping() {
        let expected = [BootE820Entry::new(0, 100, E820EntryType::RAM)];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 40, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(60, 40, E820EntryType::RAM));

        zero_page.insert_e820_entry(BootE820Entry::new(20, 60, E820EntryType::RAM));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn insert_e820_entry_split() {
        let expected = [
            BootE820Entry::new(0, 100, E820EntryType::RAM),
            BootE820Entry::new(100, 100, E820EntryType::RESERVED),
            BootE820Entry::new(200, 100, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 300, E820EntryType::RAM));

        zero_page.insert_e820_entry(BootE820Entry::new(100, 100, E820EntryType::RESERVED));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn insert_e820_entry_disappear() {
        let expected = [BootE820Entry::new(0, 300, E820EntryType::RAM)];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 300, E820EntryType::RAM));

        zero_page.insert_e820_entry(BootE820Entry::new(100, 100, E820EntryType::RAM));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn insert_e820_entry_trim() {
        let expected = [
            BootE820Entry::new(0, 100, E820EntryType::RAM),
            BootE820Entry::new(100, 100, E820EntryType::RESERVED),
            BootE820Entry::new(200, 100, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 150, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(150, 150, E820EntryType::RAM));

        zero_page.insert_e820_entry(BootE820Entry::new(100, 100, E820EntryType::RESERVED));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn insert_e820_entry_cover() {
        let expected = [
            BootE820Entry::new(0, 100, E820EntryType::RAM),
            BootE820Entry::new(100, 100, E820EntryType::RESERVED),
            BootE820Entry::new(200, 100, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 150, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(150, 10, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(160, 140, E820EntryType::RAM));

        zero_page.insert_e820_entry(BootE820Entry::new(100, 100, E820EntryType::RESERVED));

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn gap_e820_no_op() {
        let expected = [
            BootE820Entry::new(0, 150, E820EntryType::RAM),
            BootE820Entry::new(160, 140, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 150, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(160, 140, E820EntryType::RAM));

        zero_page.ensure_e820_gap(150, 10);

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn gap_e820_overlap_1() {
        let expected = [
            BootE820Entry::new(0, 100, E820EntryType::RAM),
            BootE820Entry::new(160, 140, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 150, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(160, 140, E820EntryType::RAM));

        zero_page.ensure_e820_gap(100, 55);

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn gap_e820_overlap_2() {
        let expected = [
            BootE820Entry::new(0, 100, E820EntryType::RAM),
            BootE820Entry::new(180, 120, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 150, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(160, 140, E820EntryType::RAM));

        zero_page.ensure_e820_gap(100, 80);

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn gap_e820_overlap_3() {
        let expected = [
            BootE820Entry::new(0, 100, E820EntryType::RAM),
            BootE820Entry::new(180, 120, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 140, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(150, 10, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(170, 130, E820EntryType::RAM));

        zero_page.ensure_e820_gap(100, 80);

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn gap_e820_cover_1() {
        let expected = [
            BootE820Entry::new(0, 140, E820EntryType::RAM),
            BootE820Entry::new(170, 130, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 140, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(150, 10, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(170, 130, E820EntryType::RAM));

        zero_page.ensure_e820_gap(150, 10);

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn gap_e820_split() {
        let expected = [
            BootE820Entry::new(0, 140, E820EntryType::RAM),
            BootE820Entry::new(170, 130, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 300, E820EntryType::RAM));

        zero_page.ensure_e820_gap(140, 30);

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn legacy_memory_layout() {
        let expected = [
            BootE820Entry::new(0, 0xA_0000, E820EntryType::RAM),
            BootE820Entry::new(0xC_0000, 0x4_0000, E820EntryType::RESERVED),
            BootE820Entry::new(0x10_0000, 0xFF0_0000, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 0xA_0000, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0x10_0000,
            0xFF0_0000,
            E820EntryType::RAM,
        ));

        zero_page.apply_legacy_memory_layout();

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn legacy_memory_layout_overrides_vmm_ram() {
        let expected = [
            BootE820Entry::new(0, 0xA_0000, E820EntryType::RAM),
            BootE820Entry::new(0xC_0000, 0x4_0000, E820EntryType::RESERVED),
            BootE820Entry::new(0x10_0000, 0xFF0_0000, E820EntryType::RAM),
        ];
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 0x1000_0000, E820EntryType::RAM));

        zero_page.apply_legacy_memory_layout();

        assert_eq!(zero_page.e820_table(), &expected[..]);
    }

    #[test]
    pub fn test_gap_exists() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 1000, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(2000, 4000, E820EntryType::RAM));

        assert!(!zero_page.check_e820_gap(0..1000));
        assert!(!zero_page.check_e820_gap(0..100));
        assert!(!zero_page.check_e820_gap(900..2100));
        assert!(!zero_page.check_e820_gap(900..1100));
        assert!(zero_page.check_e820_gap(1000..2000));
        assert!(zero_page.check_e820_gap(1100..1900));
        assert!(!zero_page.check_e820_gap(1100..2100));
        assert!(!zero_page.check_e820_gap(2000..2100));
        assert!(!zero_page.check_e820_gap(2000..4000));
        assert!(!zero_page.check_e820_gap(0..4000));
    }

    #[test]
    pub fn validate_e820_accepts_valid_sorted_table() {
        let addr_bits = 47u8;
        let limit = 1u64 << addr_bits;
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 0x8000_0000, E820EntryType::RAM));
        // RESERVED in the firmware ROM window is allowed.
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0xFFFB_C000,
            0x4_4000,
            E820EntryType::RESERVED,
        ));
        // RAM ending strictly below `limit` is allowed.
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0x1_0000_0000,
            (limit as usize) - 0x1_0000_1000,
            E820EntryType::RAM,
        ));
        // RESERVED may reach `limit` (e.g. AMD HT hole at 1 TiB on 40-bit
        // guests).
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            (limit as usize) - 0x1000,
            0x1000,
            E820EntryType::RESERVED,
        ));

        zero_page.validate_e820_table(addr_bits);
    }

    #[test]
    #[should_panic(expected = "empty E820 table")]
    pub fn validate_e820_rejects_empty_table() {
        let zero_page = ZeroPage::new();
        zero_page.validate_e820_table(47);
    }

    #[test]
    #[should_panic(expected = "unrecognized E820 entry type")]
    pub fn validate_e820_rejects_unrecognized_type() {
        let mut zero_page = ZeroPage::new();
        let mut raw = [0u8; size_of::<BootE820Entry>()];
        raw[8..16].copy_from_slice(&0x1000usize.to_le_bytes());
        raw[16..20].copy_from_slice(&99u32.to_le_bytes());
        let entry = BootE820Entry::read_from_bytes(&raw).unwrap();
        zero_page.inner.append_e820_entry(entry);
        zero_page.validate_e820_table(47);
    }

    #[test]
    #[should_panic(expected = "uninitialized E820 entry")]
    pub fn validate_e820_rejects_uninitialized_entry() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::default());
        zero_page.validate_e820_table(47);
    }

    #[test]
    #[should_panic(expected = "zero-length E820 entry")]
    pub fn validate_e820_rejects_zero_length_entry() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0x1000, 0, E820EntryType::RAM));
        zero_page.validate_e820_table(47);
    }

    #[test]
    #[should_panic(expected = "E820 entry address range overflow")]
    pub fn validate_e820_rejects_address_overflow() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            usize::MAX - 0xfff,
            0x2000,
            E820EntryType::RAM,
        ));
        zero_page.validate_e820_table(52);
    }

    #[test]
    #[should_panic(expected = "exceeds 52-bit physical address limit")]
    pub fn validate_e820_rejects_reserved_above_52_bits() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            MAX_PHYS_ADDR as usize,
            0x1000,
            E820EntryType::RESERVED,
        ));
        zero_page.validate_e820_table(MAX_PHYS_ADDR_BITS);
    }

    #[test]
    #[should_panic(expected = "reaches or exceeds private GPA limit")]
    pub fn validate_e820_rejects_ram_ending_at_private_gpa_limit() {
        let addr_bits = 47u8;
        let limit = 1usize << addr_bits;
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            limit - 0x1000,
            0x1000,
            E820EntryType::RAM,
        ));
        zero_page.validate_e820_table(addr_bits);
    }

    #[test]
    #[should_panic(expected = "overlaps firmware ROM window")]
    pub fn validate_e820_rejects_ram_in_rom_window() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0xFF80_0000,
            0x10_0000,
            E820EntryType::RAM,
        ));
        zero_page.validate_e820_table(47);
    }

    #[test]
    #[should_panic(expected = "overlapping or unsorted E820 entries")]
    pub fn validate_e820_rejects_overlapping_entries() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 0x2000, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(0x1000, 0x2000, E820EntryType::RAM));
        zero_page.validate_e820_table(47);
    }

    #[test]
    #[should_panic(expected = "overlapping or unsorted E820 entries")]
    pub fn validate_e820_rejects_unsorted_entries() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0x2000, 0x1000, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(0x0, 0x1000, E820EntryType::RAM));
        zero_page.validate_e820_table(47);
    }

    #[gtest]
    pub fn fill_hdr_from_setup_data_zeroes_initrd_fields_and_copies_header() {
        let mut zero_page = ZeroPage::new();
        let mut buf = vec![0u8; 0x1000];
        // Declare a header extending to offset 0x202 + 0x6A = 0x26C (full
        // SetupHeader).
        buf[0x201] = 0x6A;
        // Write non-zero initrd location and size that must be zeroed before
        // measuring.
        buf[0x218..0x21C].copy_from_slice(&0x1234_5678u32.to_le_bytes());
        buf[0x21C..0x220].copy_from_slice(&0x9ABC_DEF0u32.to_le_bytes());
        // Write init_size at offset 0x260.
        buf[0x260..0x264].copy_from_slice(&0x0400_0000u32.to_le_bytes());

        let measurement = zero_page.fill_hdr_from_setup_data(&mut buf);

        expect_that!(&buf[0x218..0x220], eq(&[0u8; 8][..]));
        expect_that!(measurement, eq(buf.measure()));
        expect_that!(zero_page.kernel_init_size(), eq(0x0400_0000));

        // Host-supplied header length byte past the buffer end must clamp
        // cleanly.
        let mut clamped_page = ZeroPage::new();
        let mut min_buf = vec![0u8; MIN_SETUP_DATA_SIZE];
        min_buf[0x201] = 0xFF;
        min_buf[0x202..0x206].copy_from_slice(b"HdrS");
        clamped_page.fill_hdr_from_setup_data(&mut min_buf);
        expect_that!(clamped_page.inner.hdr.header, eq(u32::from_le_bytes(*b"HdrS")));
    }

    #[gtest]
    pub fn fill_hdr_from_setup_data_accepts_unaligned_slice() {
        let mut zero_page = ZeroPage::new();
        let mut raw = vec![0u8; MIN_SETUP_DATA_SIZE + 1];
        let buf = &mut raw[1..];
        buf[0x201] = 0xFF;
        buf[0x202..0x206].copy_from_slice(b"HdrS");
        buf[0x218..0x21C].copy_from_slice(&0x1234_5678u32.to_le_bytes());
        buf[0x21C..0x220].copy_from_slice(&0x9ABC_DEF0u32.to_le_bytes());

        let measurement = zero_page.fill_hdr_from_setup_data(buf);

        expect_that!(&buf[0x218..0x220], eq(&[0u8; 8][..]));
        expect_that!(measurement, eq(buf.measure()));
        expect_that!(zero_page.inner.hdr.header, eq(u32::from_le_bytes(*b"HdrS")));
    }

    #[test]
    #[should_panic(expected = "out of bounds")]
    pub fn fill_hdr_from_setup_data_rejects_too_small() {
        let mut zero_page = ZeroPage::new();
        let mut buf = vec![0u8; MIN_SETUP_DATA_SIZE - 1];
        zero_page.fill_hdr_from_setup_data(&mut buf);
    }

    #[test]
    #[should_panic(expected = "out of bounds")]
    pub fn fill_hdr_from_setup_data_rejects_too_large() {
        let mut zero_page = ZeroPage::new();
        let mut buf = vec![0u8; MAX_SETUP_DATA_SIZE + 1];
        zero_page.fill_hdr_from_setup_data(&mut buf);
    }

    #[gtest]
    fn e820_ranges_in_filters_by_type_and_clips_windows() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(0, 0xA_0000, E820EntryType::RAM));
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0xC_0000,
            0x4_0000,
            E820EntryType::RESERVED,
        ));
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0x10_0000,
            0x7FF0_0000,
            E820EntryType::RAM,
        ));
        // Entry straddling the 4 GiB boundary.
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            0xC000_0000,
            0x8000_0000,
            E820EntryType::RAM,
        ));

        let low_ram: Vec<_> =
            zero_page.e820_ranges_in(E820EntryType::RAM, 0xA_0000..0x1_0000_0000).collect();
        expect_that!(
            low_ram,
            elements_are![eq(&(0x10_0000..0x8000_0000)), eq(&(0xC000_0000..0x1_0000_0000))]
        );

        let high_ram: Vec<_> =
            zero_page.e820_ranges_in(E820EntryType::RAM, 0x1_0000_0000..).collect();
        expect_that!(high_ram, elements_are![eq(&(0x1_0000_0000..0x1_4000_0000))]);

        let reserved: Vec<_> =
            zero_page.e820_ranges_in(E820EntryType::RESERVED, ..0x10_0000).collect();
        expect_that!(reserved, elements_are![eq(&(0xC_0000..0x10_0000))]);

        let reserved_inclusive: Vec<_> =
            zero_page.e820_ranges_in(E820EntryType::RESERVED, 0xC_0000..=0xF_FFFF).collect();
        expect_that!(reserved_inclusive, elements_are![eq(&(0xC_0000..0x10_0000))]);
    }

    #[test]
    #[should_panic(expected = "invalid E820 entry")]
    fn e820_ranges_in_panics_on_overflow() {
        let mut zero_page = ZeroPage::new();
        zero_page.inner.append_e820_entry(BootE820Entry::new(
            usize::MAX - 0x100,
            0x200,
            E820EntryType::RAM,
        ));
        let _ = zero_page.e820_ranges_in(E820EntryType::RAM, ..).count();
    }

    fn frame_range(start: u64, end: u64) -> PhysFrameRange<Size4KiB> {
        PhysFrame::range(
            PhysFrame::from_start_address(PhysAddr::new(start)).unwrap(),
            PhysFrame::from_start_address(PhysAddr::new(end)).unwrap(),
        )
    }

    #[gtest]
    fn validate_acceptance_range_rounds_inward_and_handles_empty() {
        // Aligned range passes through unchanged.
        expect_that!(
            validate_acceptance_range(0x10_0000..0x20_0000, 0xA_0000),
            ok(eq(&frame_range(0x10_0000, 0x20_0000)))
        );

        // Unaligned range rounds inward to full 4 KiB pages.
        expect_that!(
            validate_acceptance_range(0x10_0001..0x10_2FFF, 0xA_0000),
            ok(eq(&frame_range(0x10_1000, 0x10_2000)))
        );

        // Empty and sub-page ranges collapse to empty 4 KiB-aligned ranges.
        expect_that!(
            validate_acceptance_range(0x10_0000..0x10_0000, 0xA_0000),
            ok(eq(&frame_range(0x10_0000, 0x10_0000)))
        );
        expect_that!(
            validate_acceptance_range(0x10_0100..0x10_0F00, 0xA_0000),
            ok(eq(&frame_range(0x10_0000, 0x10_0000)))
        );
        expect_that!(
            validate_acceptance_range(0x10_0800..0x10_1800, 0xA_0000),
            ok(eq(&frame_range(0x10_1000, 0x10_1000)))
        );

        // Adjacent to firmware ROM guard (below and above) is accepted.
        expect_that!(
            validate_acceptance_range(0x10_0000..FIRMWARE_ROM_GUARD.start, 0xA_0000),
            ok(eq(&frame_range(0x10_0000, FIRMWARE_ROM_GUARD.start)))
        );
        expect_that!(
            validate_acceptance_range(
                FIRMWARE_ROM_GUARD.end..0x2_0000_0000,
                LOW_MEMORY_ACCEPT_LIMIT
            ),
            ok(eq(&frame_range(FIRMWARE_ROM_GUARD.end, 0x2_0000_0000)))
        );
    }

    #[gtest]
    #[allow(clippy::reversed_empty_ranges)]
    fn validate_acceptance_range_rejects_invalid_ranges() {
        expect_that!(
            validate_acceptance_range(0x20_0000..0x10_0000, 0xA_0000),
            err(eq(&AcceptanceRangeError::Inverted { start: 0x20_0000, end: 0x10_0000 }))
        );
        expect_that!(
            validate_acceptance_range(0x8_0000..0x10_0000, 0xA_0000),
            err(eq(&AcceptanceRangeError::BelowMinAddr {
                start: 0x8_0000,
                end: 0x10_0000,
                min_addr: 0xA_0000,
            }))
        );
        expect_that!(
            validate_acceptance_range(0x8_0000..0x8_0000, 0xA_0000),
            err(eq(&AcceptanceRangeError::BelowMinAddr {
                start: 0x8_0000,
                end: 0x8_0000,
                min_addr: 0xA_0000,
            }))
        );
        expect_that!(
            validate_acceptance_range(0x10_0000..0x20_0000, LOW_MEMORY_ACCEPT_LIMIT),
            err(eq(&AcceptanceRangeError::BelowMinAddr {
                start: 0x10_0000,
                end: 0x20_0000,
                min_addr: LOW_MEMORY_ACCEPT_LIMIT,
            }))
        );
        expect_that!(
            validate_acceptance_range(0xFE00_0000..0xFF00_1000, 0xA_0000),
            err(eq(&AcceptanceRangeError::OverlapsFirmwareRom {
                start: 0xFE00_0000,
                end: 0xFF00_1000,
            }))
        );
        expect_that!(
            validate_acceptance_range(0xFFFF_F000..0x1_0000_1000, 0xA_0000),
            err(eq(&AcceptanceRangeError::OverlapsFirmwareRom {
                start: 0xFFFF_F000,
                end: 0x1_0000_1000,
            }))
        );
        expect_that!(
            validate_acceptance_range(0xFF00_1000..0xFF00_1000, 0xA_0000),
            err(eq(&AcceptanceRangeError::OverlapsFirmwareRom {
                start: 0xFF00_1000,
                end: 0xFF00_1000,
            }))
        );
        expect_that!(
            validate_acceptance_range(0x1_0000_0000..1u64 << 52, LOW_MEMORY_ACCEPT_LIMIT),
            err(eq(&AcceptanceRangeError::InvalidPhysAddr {
                start: 0x1_0000_0000,
                end: 1u64 << 52,
            }))
        );
    }
    #[googletest::test]
    fn kernel_info_requires_protocol_2_15_setup_header() {
        use googletest::prelude::*;
        use oak_linux_boot_params::KernelInfoHeader;

        let fixed_size = KernelInfo::MIN_FIXED_SIZE as u32;
        let offset = 64usize;
        let mut kernel_image = vec![0u8; offset];
        kernel_image.extend_from_slice(KernelInfoHeader::new(fixed_size, fixed_size).as_bytes());
        kernel_image.extend_from_slice(&0x8000_0009u32.to_le_bytes());

        let mut buf = vec![0u8; 0x1000];
        buf[0x201] = 0x6A; // Header extends through 0x26C (kernel_info_offset).
        buf[0x206..0x208].copy_from_slice(&0x020Fu16.to_le_bytes());
        buf[0x268..0x26C].copy_from_slice(&(offset as u32).to_le_bytes());

        let mut zero_page = ZeroPage::new();
        zero_page.fill_hdr_from_setup_data(&mut buf);
        let info = zero_page.kernel_info(&kernel_image).expect("valid KernelInfo");
        expect_that!(info.setup_type_max(), eq(0x8000_0009));

        // Pre-2.15 header (shorter jump) must leave kernel_info_offset unset.
        buf[0x201] = 0x66; // Stops at 0x268 before kernel_info_offset.
        buf[0x206..0x208].copy_from_slice(&0x020Eu16.to_le_bytes());
        let mut old_page = ZeroPage::new();
        old_page.fill_hdr_from_setup_data(&mut buf);
        expect_that!(old_page.kernel_info(&kernel_image), eq(None));
    }
    #[googletest::test]
    fn xloadflags_preserves_known_bits_and_truncates_unknown_bits() {
        use googletest::prelude::*;

        let mut zero_page = ZeroPage::new();
        let expected = XLoadFlags::XLF_KERNEL_64 | XLoadFlags::XLF_CAN_BE_LOADED_ABOVE_4G;
        zero_page.inner.hdr.xloadflags = expected.bits() | (1 << 15);

        expect_that!(zero_page.xloadflags().bits(), eq(expected.bits()));
    }

    #[gtest]
    fn add_setup_data_prepends_nodes_to_linked_list() {
        use oak_linux_boot_params::CCSetupData;

        let first = Box::into_raw(Box::new(CCSetupData::new(core::ptr::null())));
        let second = Box::into_raw(Box::new(CCSetupData::new(core::ptr::null())));

        // Safety: `first` and `second` are unique heap allocations that remain
        // live until `zero_page` goes out of scope below.
        unsafe {
            {
                let mut zero_page = ZeroPage::new();
                zero_page.add_setup_data(&mut *first);
                zero_page.add_setup_data(&mut *second);

                let first_hdr = core::ptr::from_ref((*first).setup_data_header());
                let second_hdr = core::ptr::from_ref((*second).setup_data_header());
                expect_that!(zero_page.inner.hdr.setup_data(), eq(second_hdr));
                let second_next = (*second).setup_data_header().next();
                let first_next = (*first).setup_data_header().next();
                expect_that!(second_next, eq(first_hdr));
                expect_that!(first_next, eq(core::ptr::null()));
            }
            drop(Box::from_raw(second));
            drop(Box::from_raw(first));
        }
    }
}
