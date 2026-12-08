//
// Copyright 2025 The Project Oak Authors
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

//! This module provides functions to build ACPI tables content from commands
//! received from the VMM.

// These data structures (and constants) are derived from
// qemu/hw/acpi/bios-linker-loader.c that defines the interface.

use alloc::vec::Vec;
use core::{ffi::CStr, mem::MaybeUninit, option::Option::Some};

use oak_linux_boot_params::{BootE820Entry, E820EntryType};
use sha2::{Digest, Sha256};
use strum::FromRepr;
use x86_64::VirtAddr;
use zerocopy::{FromBytes, IntoBytes, TryFromBytes};

use crate::{ZeroPage, fw_cfg::FwCfg, pci::PciWindows};

mod commands;
mod files;
pub mod tables;
use commands::{Invoke, LoaderContext, RomfileCommand};
use files::{Files, MemFiles};
use tables::{
    AcpiTable, AcpiTables, Fadt, Madt, Rsdp,
    madt::{
        InterruptSourceOverride, IoApic, LocalApicNmi, MultiprocessorWakeup, ProcessorLocalApic,
        ProcessorLocalX2Apic,
    },
};

type LowMemoryAllocator = linked_list_allocator::LockedHeap;
/// Allocator for low memory in the EBDA: 128K of memory (where the RSDP will be
/// loaded).
static LOW_MEMORY_ALLOCATOR: LowMemoryAllocator = LowMemoryAllocator::empty();

/// EDBA is 128 KiB (0x2_0000).
#[unsafe(link_section = ".ebda")]
static mut EBDA: [MaybeUninit<u8>; 0x2_0000] = [MaybeUninit::uninit(); 0x2_0000];

/// How much memory to reserve for ACPI tables in "high" memory.
const HIGH_MEM_SIZE: usize = 0x10_0000;

// Not using BumpAllocator here because we don't statically know where the
// memory backing the allocator will go.
type HighMemoryAllocator = linked_list_allocator::LockedHeap;
/// Allocator for high memory (where the ACPI tables themselves will go).
pub static HIGH_MEMORY_ALLOCATOR: HighMemoryAllocator = HighMemoryAllocator::empty();

const TABLE_LOADER_FILE_NAME: &CStr = c"etc/table-loader";

#[repr(u8)]
#[derive(Debug, FromRepr)]
pub enum Zone {
    High = 1,
    FSeg = 2,
}

pub fn setup_low_allocator(zero_page: &mut ZeroPage) -> Result<(), &'static str> {
    // Safety: Access is safe since we don't support threads, so there is no
    // concurrent access.
    let edba_slice = unsafe { EBDA.as_mut_slice() };
    // Reserve the memory for ACPI tables.
    zero_page.insert_e820_entry(BootE820Entry::new(
        edba_slice.as_ptr() as usize,
        edba_slice.len(),
        E820EntryType::ACPI,
    ));
    LOW_MEMORY_ALLOCATOR.lock().init_from_slice(edba_slice);
    Ok(())
}

pub fn setup_high_allocator(zero_page: &mut ZeroPage) -> Result<(), &'static str> {
    let mem_start = {
        // Find a suitable 1M gap: we want it to be as close to the 1G mark as
        // possible, but we may have less memory than that.
        let entry = zero_page
            .e820_table()
            .iter()
            .rfind(|&entry| {
                // We're only interested in (a) entries that are regular memory,
                // (b) that start below the 1G mark, with enough space for a 1M
                // chunk, and (c) that leave room for the reservation above the
                // firmware-owned low region (page tables, stack, EBDA, TDX
                // mailboxes, short-term heap).
                entry.entry_type() == Some(E820EntryType::RAM)
                    && entry.addr() < (0x4000_0000 - HIGH_MEM_SIZE)
                    && entry.size() >= HIGH_MEM_SIZE
                    && (entry.end() as u64)
                        >= crate::allocator::HEAP_END.as_u64() + (HIGH_MEM_SIZE as u64)
            })
            .ok_or("could not find memory for ACPI tables")?;
        let mem_end = core::cmp::min(0x4000_0000, entry.end());
        let Some(mem_start) = mem_end.checked_sub(HIGH_MEM_SIZE) else {
            return Err("ACPI memory region too small to reserve HIGH_MEM_SIZE");
        };
        // Defense in depth: never alias firmware-owned memory even if the
        // entry-level filter above changes later.
        if (mem_start as u64) < crate::allocator::HEAP_END.as_u64() {
            return Err("ACPI high memory region would overlap stage0 memory");
        }
        mem_start
    };
    // reserve the memory for ACPI tables
    zero_page.insert_e820_entry(BootE820Entry::new(mem_start, HIGH_MEM_SIZE, E820EntryType::ACPI));

    // Safety: the pointer is not null, we've reserved the 'static memory for
    // ourselves.
    unsafe {
        HIGH_MEMORY_ALLOCATOR.lock().init(mem_start as *mut u8, HIGH_MEM_SIZE);
    }
    Ok(())
}

/// Populates the ACPI tables per linking instructions in `etc/table-loader`.
///
/// Returns the address of the RSDP table.
pub fn build_acpi_tables<P: crate::Platform + crate::FirmwarePlatform>(
    fwcfg: &mut FwCfg<P>,
    acpi_digest: &mut Sha256,
    pci_windows: Option<PciWindows>,
) -> Result<VirtAddr, &'static str> {
    let mut files = MemFiles::new(&LOW_MEMORY_ALLOCATOR, &HIGH_MEMORY_ALLOCATOR);

    let file =
        fwcfg.find(TABLE_LOADER_FILE_NAME).ok_or("Could not find 'etc/table-loader' in fw_cfg")?;

    if file.size() % core::mem::size_of::<RomfileCommand>() != 0 {
        return Err("length of 'etc/table-loader' is not a multiple of command struct size");
    }

    let buf = fwcfg.read_file_vec(&file)?;
    acpi_digest.update(&buf);

    let mut ctx = LoaderContext::new(fwcfg, pci_windows, acpi_digest)?;

    let commands =
        <[RomfileCommand]>::ref_from_bytes(&buf[..]).map_err(|_| "invalid 'etc/table-loader'")?;

    for command in commands {
        command.invoke(&mut files, &mut ctx)?;
    }

    // Up until this point, we've dealt with fw_cfg files. Now we need to deal
    // with the _contents_ of the files as data structures. Ideally there'd be a
    // way how to take the bunch of `Box<[u8]>` structures and turn them into
    // boxed ACPI tables _without moving_, but there is not, so we need to keep
    // track of things by hand.
    //
    // When leaking the files, we lose the file name, so we first need to make a
    // note of where the &[u8] that includes the RSDP was.
    let rsdp_addr =
        VirtAddr::from_ptr(files.find_file_suffix_mut(c"acpi/rsdp").ok_or("RSDP file not found")?);

    // Ensure the tables stick around by leaking the memory holding them.
    let contents = files.leak();

    // One of these must have been the RSDP.
    let mut tables = AcpiTables::new(contents, rsdp_addr)?;

    log::info!("ACPI tables before finalizing:");
    debug_print_acpi_tables(&mut tables)?;

    log::info!("Finalizing RSDP");
    P::finalize_acpi_tables(&mut tables)?;

    log::info!("ACPI tables after finalizing:");
    debug_print_acpi_tables(&mut tables)?;

    Ok(rsdp_addr)
}

/// Prints ACPI metadata including RSDP, RSDT and XSDT (if present).
fn debug_print_acpi_tables(tables: &mut AcpiTables) -> Result<(), &'static str> {
    log::info!("RSDP location: {:#018x}", tables.rsdp as *const dyn Rsdp as *const () as u64);
    log::info!("RSDP: {:?}", tables.rsdp);

    let entries = if let Ok(Some(rsdt)) = tables.rsdt() {
        log::info!("RSDT: {:?}", rsdt);
        log::info!("RSDT entry count: {}", rsdt.len());
        rsdt.iter().collect()
    } else {
        log::info!("No RSDT present");
        Vec::new()
    };

    print_system_data_table_entries(tables, &entries)?;

    let entries = if let Ok(Some(xsdt)) = tables.xsdt() {
        log::info!("XSDT: {:?}", xsdt);
        log::info!("XSDT entry count: {}", xsdt.len());
        xsdt.iter().collect()
    } else {
        log::info!("No XSDT present");
        Vec::new()
    };

    print_system_data_table_entries(tables, &entries)?;
    Ok(())
}

/// Prints RSDT or XSDT entries. Prints extra detail for MADT entry.
fn print_system_data_table_entries(
    tables: &mut AcpiTables,
    entries: &[VirtAddr],
) -> Result<(), &'static str> {
    for &addr in entries {
        // Temporary hack until we've cleaned this up.
        let header = tables.try_parse_header_at(addr).ok_or("invalid header")?;

        log::info!("{}", header);
        if header.signature.as_bytes() == <Madt as AcpiTable>::Signature::default().as_bytes() {
            log::info!("    Entry APIC - It is a MADT, Interrupt Controller Structures:");
            let madt = tables.try_parse_table_at::<Madt>(addr).ok_or("invalid MADT")?;
            for madt_entry in madt.iter() {
                if let Ok(lapic) = ProcessorLocalApic::try_ref_from_bytes(madt_entry.as_bytes()) {
                    log::info!("    -> Local APIC: {:?}", lapic);
                } else if let Ok(x2apic) =
                    ProcessorLocalX2Apic::try_ref_from_bytes(madt_entry.as_bytes())
                {
                    log::info!("    -> Local X2APIC: {:?}", x2apic);
                } else if let Ok(ioapic) = IoApic::try_ref_from_bytes(madt_entry.as_bytes()) {
                    log::info!("    -> I/O APIC: {:?}", ioapic);
                } else if let Ok(ios) =
                    InterruptSourceOverride::try_ref_from_bytes(madt_entry.as_bytes())
                {
                    log::info!("    -> Interrupt Source Override: {:?}", ios);
                } else if let Ok(nmi) = LocalApicNmi::try_ref_from_bytes(madt_entry.as_bytes()) {
                    log::info!("    -> Local APIC NMI: {:?}", nmi);
                } else if let Ok(mpw) =
                    MultiprocessorWakeup::try_ref_from_bytes(madt_entry.as_bytes())
                {
                    log::info!("    -> Multiprocessor Wakeup: {:?}", mpw);
                } else {
                    log::info!(
                        "    -> Unknown structure, type = {}",
                        madt_entry.header.structure_type
                    );
                }
            }
        }
        // FADT is always guaranteed in the RSDT/XSDT as per ACPI spec:
        // https://uefi.org/htmlspecs/ACPI_Spec_6_4_html/05_ACPI_Software_Programming_Model/ACPI_Software_Programming_Model.html#overview-of-the-system-description-table-architecture
        if header.signature.as_bytes() == <dyn Fadt as AcpiTable>::Signature::default().as_bytes() {
            let fadt = tables.try_parse_table_at::<dyn Fadt>(addr).ok_or("invalid FADT")?;
            log::info!("FADT: {:?}", fadt);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::ptr::NonNull;

    use googletest::prelude::*;
    use zeroize::Zeroize;

    use super::{commands::*, *};
    use crate::{
        fw_cfg::{DirEntry, Firmware},
        pci::PCI_CRS_ALLOWLIST_MAX_ENTRY_COUNT,
    };

    struct TestFirmware;

    impl Firmware for TestFirmware {
        fn find(&mut self, _name: &CStr) -> Option<DirEntry> {
            unimplemented!()
        }

        fn read_file(
            &mut self,
            _file: &DirEntry,
            _buf: &mut [u8],
        ) -> core::result::Result<usize, &'static str> {
            unimplemented!()
        }
    }

    type TestFiles = MemFiles<std::alloc::Global, std::alloc::Global>;

    /// Context with no PCI windows and no CRS allowlist.
    fn context<'a>(
        fwcfg: &'a mut TestFirmware,
        acpi_digest: &'a mut Sha256,
    ) -> LoaderContext<'a, TestFirmware> {
        LoaderContext { fwcfg, pci_windows: None, crs_allowlist: None, acpi_digest }
    }

    #[test]
    pub fn test_table_loader_interpretation() {
        let raw = std::fs::read(oak_file_utils::data_path("stage0/testdata/table_loader"))
            .expect("failed to read test data");
        let commands = <[RomfileCommand]>::ref_from_bytes(&raw[..]).unwrap();

        let expected_commands: [RomfileCommand; 20] = [
            Allocate::new("etc/acpi/rsdp", 16, Zone::FSeg).into(),
            Allocate::new("etc/acpi/tables", 64, Zone::High).into(),
            AddChecksum::new("etc/acpi/tables", 73, 64, 8293).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8393, 4).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8397, 4).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8497, 8).into(),
            AddChecksum::new("etc/acpi/tables", 8366, 8357, 244).into(),
            AddChecksum::new("etc/acpi/tables", 8610, 8601, 120).into(),
            AddChecksum::new("etc/acpi/tables", 8730, 8721, 56).into(),
            AddChecksum::new("etc/acpi/tables", 8786, 8777, 60).into(),
            AddChecksum::new("etc/acpi/tables", 8846, 8837, 40).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8913, 4).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8917, 4).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8921, 4).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8925, 4).into(),
            AddPointer::new("etc/acpi/tables", "etc/acpi/tables", 8929, 4).into(),
            AddChecksum::new("etc/acpi/tables", 8886, 8877, 56).into(),
            AddPointer::new("etc/acpi/rsdp", "etc/acpi/tables", 16, 4).into(),
            AddChecksum::new("etc/acpi/rsdp", 8, 0, 20).into(),
            RomfileCommand::default(),
        ];

        assert_that!(&commands[0], eq(&expected_commands[0]));
        assert_that!(commands, container_eq(expected_commands));
    }

    #[test]
    pub fn test_add_checksum() {
        let mut files = TestFiles::default();
        let (mut fwcfg, mut digest) = (TestFirmware, Sha256::default());
        let mut ctx = context(&mut fwcfg, &mut digest);

        files.new_file(
            c"test",
            &[0xD4, 0x0A, 0x1B, 0x73, 0x0F, 0x3A, 0x0F, 0x41, 0x00, 0xA7, 0x0A, 0x14, 0x00],
        );

        AddChecksum::new("test", 12, 0, 12)
            .invoke(&mut files, &mut ctx)
            .expect("failed to compute checksum");

        assert_that!(
            files.get_file(c"test"),
            ok(eq(&[0xD4, 0x0A, 0x1B, 0x73, 0x0F, 0x3A, 0x0F, 0x41, 0x00, 0xA7, 0x0A, 0x14, 0x36]))
        );
    }

    #[gtest]
    pub fn test_add_checksum_simple() {
        let mut files = TestFiles::default();
        let (mut fwcfg, mut digest) = (TestFirmware, Sha256::default());
        let mut ctx = context(&mut fwcfg, &mut digest);

        // File does not exist.
        expect_that!(
            AddChecksum::new("test", 12, 0, 12).invoke(&mut files, &mut ctx),
            err(anything())
        );

        files.new_file(c"test", &[0x00, 0x00, 0x00, 0x00]);

        // Offset past the end of file.
        expect_that!(
            AddChecksum::new("test", 4, 0, 3).invoke(&mut files, &mut ctx),
            err(anything())
        );

        // Start past the end of file.
        expect_that!(
            AddChecksum::new("test", 3, 4, 1).invoke(&mut files, &mut ctx),
            err(anything())
        );

        // Offset would read beyond the file.
        expect_that!(
            AddChecksum::new("test", 0, 3, 2).invoke(&mut files, &mut ctx),
            err(anything())
        );

        // `start + length` overflows u32 but wraps below the file length, so a
        // naive bounds check would pass and then read out of range.
        expect_that!(
            AddChecksum::new("test", 0, 1, u32::MAX).invoke(&mut files, &mut ctx),
            err(anything())
        );

        // Finally, a basic success test (although we don't check the result)
        expect_that!(AddChecksum::new("test", 0, 1, 3).invoke(&mut files, &mut ctx), ok(()));

        expect_that!(AddChecksum::new("test", 3, 0, 3).invoke(&mut files, &mut ctx), ok(()));
    }

    #[gtest]
    pub fn test_add_pci_root_stage1_rejects_out_of_range_offset() {
        let mut files = TestFiles::default();
        let (mut fwcfg, mut digest) = (TestFirmware, Sha256::default());
        let mut ctx = context(&mut fwcfg, &mut digest);
        files.new_file(c"test", &[0u8; 64]);

        // A host-controlled offset past the end of the file must be rejected
        // instead of panicking on an out-of-range slice write.
        expect_that!(
            AddPciRootStage1::new("test", 0xFFFF_FFF0).invoke(&mut files, &mut ctx),
            err(anything())
        );
    }

    #[gtest]
    pub fn test_add_pci_root_stage2_rejects_out_of_range_offset() {
        let mut files = TestFiles::default();
        let (mut fwcfg, mut digest) = (TestFirmware, Sha256::default());
        let mut ctx = context(&mut fwcfg, &mut digest);
        files.new_file(c"test", &[0u8; 64]);

        expect_that!(
            AddPciRootStage2::new("test", 0xFFFF_FFF0).invoke(&mut files, &mut ctx),
            err(anything())
        );
    }

    /// Serves `allowlist`, if any, as the host's `etc/pci-crs-whitelist`, runs
    /// `commands` on a zeroed 64-byte `test` file, and returns the resulting
    /// file contents and ACPI digest.
    fn build_with_crs_allowlist(
        commands: &[&dyn Invoke<crate::fw_cfg::TestFirmware, TestFiles>],
        allowlist: Option<&[(u32, u32)]>,
    ) -> (Vec<u8>, [u8; 32]) {
        let mut fwcfg = crate::fw_cfg::TestFirmware::default();
        if let Some(allowlist) = allowlist {
            fwcfg.files.insert(
                c"etc/pci-crs-whitelist".to_owned(),
                allowlist
                    .iter()
                    .flat_map(|(address, length)| [address.to_le_bytes(), length.to_le_bytes()])
                    .flatten()
                    .collect(),
            );
        }
        let mut files = TestFiles::default();
        files.new_file(c"test", &[0u8; 64]);
        let pci_windows = PciWindows {
            pci_window_16: 0xc000..0xffff,
            pci_window_32: 0x8000_0000..0xfc00_0000,
            pci_window_64: 0..0,
        };
        let mut digest = Sha256::default();

        let mut ctx = LoaderContext::new(&mut fwcfg, Some(pci_windows), &mut digest)
            .expect("failed to read host inputs");
        for command in commands {
            command.invoke(&mut files, &mut ctx).expect("failed to invoke command");
        }

        (files.get_file(c"test").unwrap().to_vec(), digest.finalize().into())
    }

    #[gtest]
    pub fn test_add_pci_root_stages_measure_crs_allowlist() {
        // The allowlist is read from fw_cfg, so the VMM can serve a different
        // one for the same `etc/table-loader`.
        let allowlist = [(0xfec0_0000, 0x1000); PCI_CRS_ALLOWLIST_MAX_ENTRY_COUNT];
        let other_allowlist = [(0x0000_0000, 0x8000_0000); PCI_CRS_ALLOWLIST_MAX_ENTRY_COUNT];
        let commands: [&dyn Invoke<_, _>; 2] =
            [&AddPciRootStage1::new("test", 0), &AddPciRootStage2::new("test", 8)];

        let (file, digest) = build_with_crs_allowlist(&commands, Some(&allowlist));
        let (other_file, other_digest) =
            build_with_crs_allowlist(&commands, Some(&other_allowlist));

        // The allowlist changes the tables, so it must change the digest too.
        expect_that!(other_file, not(eq(&file[..])));
        expect_that!(other_digest, not(eq(digest)));
    }

    #[gtest]
    pub fn test_crs_allowlist_absent_and_zeroed_measure_differently() {
        let (_, absent) = build_with_crs_allowlist(&[], None);
        let (_, zeroed) = build_with_crs_allowlist(&[], Some(&[(0, 0)]));

        expect_that!(zeroed, not(eq(absent)));
    }

    #[gtest]
    pub fn test_add_pointer() {
        let mut files = TestFiles::default();
        let (mut fwcfg, mut digest) = (TestFirmware, Sha256::default());
        let mut ctx = context(&mut fwcfg, &mut digest);

        // Obviously we have no idea where exactly that file lands so we need to
        // dynamically determine its location.
        // The file size is 8 bytes, so it'll fit any 64-bit address.
        files.new_file(c"test", &[0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]);
        let address = files.get_file(c"test").unwrap().as_ptr() as usize;

        // Check 1: can we just write our own address?
        AddPointer::new("test", "test", 0, 8)
            .invoke(&mut files, &mut ctx)
            .expect("failed to add pointer");

        let expected = address.to_le_bytes();
        expect_that!(files.get_file(c"test"), ok(eq(&expected[..])));

        // Check 2: are offsets respected?
        let offset: usize = 0x030201;
        files.get_file_mut(c"test").unwrap().copy_from_slice(&offset.to_le_bytes());

        let expected = (address + offset).to_le_bytes();
        AddPointer::new("test", "test", 0, 8)
            .invoke(&mut files, &mut ctx)
            .expect("failed to add pointer");
        expect_that!(files.get_file(c"test"), ok(eq(&expected[..])));

        let address: usize = 0xAABBCCDD;
        files.new_file_ptr(c"32bit", NonNull::new(address as *mut u8).unwrap()).unwrap();

        // Check 3: store a most definitely 32-bit address and see that it
        // works.
        files.get_file_mut(c"test").unwrap().zeroize();
        AddPointer::new("test", "32bit", 0, 8)
            .invoke(&mut files, &mut ctx)
            .expect("failed to add pointer");
        expect_that!(files.get_file(c"test"), ok(eq(&address.to_le_bytes()[..])));

        // Check 4: write that address to just 4 bytes -- the last 4 bytes to
        // make it complicated.
        files.get_file_mut(c"test").unwrap().zeroize();
        let expected: [u8; 8] = [0x00, 0x00, 0x00, 0x00, 0xDD, 0xCC, 0xBB, 0xAA];
        AddPointer::new("test", "32bit", 4, 4)
            .invoke(&mut files, &mut ctx)
            .expect("failed to add pointer");
        expect_that!(files.get_file(c"test"), ok(eq(&expected[..])));
    }

    #[gtest]
    pub fn test_command_rejects_file_name_without_nul_terminator() {
        let mut files = TestFiles::default();
        let (mut fwcfg, mut digest) = (TestFirmware, Sha256::default());
        let mut ctx = context(&mut fwcfg, &mut digest);

        // A malicious VMM can fill the entire fixed-size name field of a
        // table-loader command with no NUL terminator. Interpreting the name
        // must return an error instead of panicking. Build the command from raw
        // bytes because the safe constructors always append a terminator.
        let mut raw = vec![0u8; core::mem::size_of::<RomfileCommand>()];
        raw[0] = CommandTag::AddChecksum as u8;
        raw[4..4 + ROMFILE_LOADER_FILESZ].fill(0xFF);
        let commands = <[RomfileCommand]>::ref_from_bytes(&raw[..]).unwrap();

        expect_that!(commands[0].invoke(&mut files, &mut ctx), err(anything()));
    }

    #[gtest]
    pub fn test_setup_high_allocator_rejects_below_heap_end() {
        let mut zero_page = ZeroPage::new();
        // RAM region only goes up to 0x200000 (2 MiB), which is < HEAP_END +
        // HIGH_MEM_SIZE (3 MiB)
        zero_page.insert_e820_entry(BootE820Entry::new(0, 0x200000, E820EntryType::RAM));
        expect_that!(setup_high_allocator(&mut zero_page), err(anything()));
    }

    #[gtest]
    pub fn test_romfile_command_ref_from_bytes_accepts_unaligned_slice() {
        let mut raw = vec![0u8; 1 + core::mem::size_of::<RomfileCommand>()];
        let alloc = Allocate::new("test", 16, Zone::High);
        raw[1..5].copy_from_slice(&(CommandTag::Allocate as u32).to_le_bytes());
        raw[5..].copy_from_slice(alloc.as_bytes());
        let expected: RomfileCommand = alloc.into();
        let parsed = <[RomfileCommand]>::ref_from_bytes(&raw[1..]).unwrap();
        expect_that!(parsed, eq(&[expected][..]));

        expect_that!(<[RomfileCommand]>::ref_from_bytes(&raw[..]), err(anything()));
    }
}
