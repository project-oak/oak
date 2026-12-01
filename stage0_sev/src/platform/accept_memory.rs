//
// Copyright 2024 The Project Oak Authors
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

use alloc::boxed::Box;
use core::{
    pin::Pin,
    sync::atomic::{AtomicUsize, Ordering},
};

use oak_hal::PageAssignment;
use oak_linux_boot_params::{BootE820Entry, E820EntryType};
use oak_sev_guest::{
    ghcb::PageStateChangeError,
    instructions::{InstructionError, PageSize as SevPageSize, Validation, pvalidate},
    msr::{
        PageAssignment as MsrPageAssignment, SevStatus, SnpPageStateChangeRequest,
        change_snp_page_state,
    },
};
use oak_stage0::paging::{
    PageTable,
    page_table_level::{Leaf, PD, PT},
};
use x86_64::{
    PhysAddr, VirtAddr,
    instructions::tlb,
    structures::paging::{
        Page, PageSize, PageTableFlags, PhysFrame, Size1GiB, Size2MiB, Size4KiB,
        frame::PhysFrameRange,
        page::{AddressNotAligned, NotGiantPageSize},
    },
};
use zeroize::Zeroize;

use crate::platform::{GHCB_WRAPPER, IntoMsrPageAssignment, Sev, sev_status};

//
// Page tables come in three sizes: for 1 GiB, 2 MiB and 4 KiB pages. However,
// `PVALIDATE` can only be invoked on 2 MiB and 4 KiB pages.
// This trait translates between the page sizes defined in the x86_64 crate
// (`Size4KiB`, `Size2MiB`) and the sizes defined in `oak_sev_guest` crate
// (`Page4KiB`, `Page2MiB`). There is no mapping for `Size1GiB` as pages of that
// size can't be used for valitation.
trait ValidatablePageSize {
    const SEV_PAGE_SIZE: SevPageSize;
}

impl ValidatablePageSize for Size4KiB {
    const SEV_PAGE_SIZE: SevPageSize = SevPageSize::Page4KiB;
}

impl ValidatablePageSize for Size2MiB {
    const SEV_PAGE_SIZE: SevPageSize = SevPageSize::Page2MiB;
}

trait Validate<S: PageSize> {
    fn pvalidate(&self, counter: &AtomicUsize) -> Result<(), InstructionError>;
}

impl<S: PageSize + ValidatablePageSize> Validate<S> for Page<S> {
    fn pvalidate(&self, counter: &AtomicUsize) -> Result<(), InstructionError> {
        pvalidate(self.start_address().as_u64() as usize, S::SEV_PAGE_SIZE, Validation::Validated)?;
        let start = Page::from_start_address(self.start_address()).unwrap();
        let end = Page::from_start_address(VirtAddr::new(self.start_address().as_u64() + S::SIZE))
            .unwrap();
        // non-inclusive end
        let range = Page::<Size4KiB>::range(start, end);

        // Read the first and last byte of each 4K page validated to evict cache
        // (CVE-2025-38560)
        range.for_each(|page| {
            let _val = unsafe { page.start_address().as_ptr::<u8>().read_volatile() };
            // Due to the nature of CVE-2025-38560, we have to force a flush
            // for each 4K page even if these are huge pages
            let _val2 = unsafe {
                page.start_address().as_ptr::<u8>().add(Size4KiB::SIZE as usize - 1).read_volatile()
            };
        });

        counter.fetch_add(1, Ordering::SeqCst);
        Ok(())
    }
}

/// Container for a page of virtual memory, and the page table that controls the
/// mappings for that page.
struct MappedPage<L: Leaf> {
    pub page: Page<L::Size>,
    pub page_table: Pin<Box<PageTable<L>, &'static oak_stage0::BootAllocator>>,
}

impl<L: Leaf + Unpin> MappedPage<L> {
    pub fn new(vaddr: VirtAddr) -> Result<Self, AddressNotAligned> {
        let mapped_page = Self {
            page: Page::from_start_address(vaddr)?,
            page_table: Pin::new(Box::new_in(PageTable::new(), &oak_stage0::BOOT_ALLOC)),
        };
        Ok(mapped_page)
    }
}

fn pvalidate_range<S: NotGiantPageSize + ValidatablePageSize, L: Leaf, F>(
    range: &PhysFrameRange<S>,
    memory: &mut MappedPage<L>,
    flags: PageTableFlags,
    success_counter: &AtomicUsize,
    mut f: F,
) -> Result<(), InstructionError>
where
    F: FnMut(PhysAddr, InstructionError) -> Result<(), InstructionError>,
{
    // Create a copy as we'll be consuming the range as we call `next()`, below.
    let mut range = *range;

    // A page table consists of 512 entries; let's figure out what the pages
    // would be.
    let start = Page::from_start_address(memory.page.start_address()).unwrap();
    let pages = Page::<S>::range(start, start + 512);

    // We have 512 entries to play with, but the frame range can contain many
    // more entries than that. Thus, we need to iterate over the range in chunks
    // of 512; the easiest way to do it is to iterate (mutably) over the page
    // directory itself, and for each entry, fetch the next entry in the range.
    // If we've covered everything, `range.next()` will return `None`, and
    // the count will be zero once we've covered everything.
    memory.page_table.set(PageTable::new());

    // Safety: the call to `get_unchecked_mut` is safe as we will _not_ move the
    // value out of `Pin`.
    while unsafe { memory.page_table.as_mut().get_unchecked_mut() }
        .iter_mut()
        .filter_map(|entry| range.next().map(|frame| (entry, frame)))
        .map(|(entry, frame)| {
            entry.set_address::<Sev>(
                frame.start_address(),
                PageTableFlags::PRESENT | PageTableFlags::NO_EXECUTE | flags,
                PageAssignment::Private,
            )
        })
        .count()
        > 0
    {
        // We now know we've filled in at least one entry of the page table, and
        // thus have something to validate.
        tlb::flush_all();

        if let Some(err) = memory
            .page_table
            .iter()
            .zip(pages)
            .filter(|(entry, _)| !entry.is_unused())
            .map(|(entry, page)| (entry, page.pvalidate(success_counter)))
            .map(|(entry, result)| result.or_else(|err| f(entry.address::<Sev>(), err)))
            .find(|result| result.is_err())
        {
            return err;
        }

        // Clear out the page table, ready for the next iteration.
        memory.page_table.set(PageTable::new());
    }

    Ok(())
}

mod counters {
    use core::sync::atomic::AtomicUsize;

    /// Number of PVALIDATE invocations that did not change Validated state.
    pub static ERROR_VALIDATION_STATUS_NOT_UPDATED: AtomicUsize = AtomicUsize::new(0);

    /// Number of FAIL_SIZEMISMATCH errors when invoking PVALIDATE on 2 MiB
    /// pages.
    pub static ERROR_FAIL_SIZE_MISMATCH: AtomicUsize = AtomicUsize::new(0);

    /// Number of successful PVALIDATE invocations on 2 MiB pages.
    pub static VALIDATED_2M: AtomicUsize = AtomicUsize::new(0);

    /// Number of successful PVALIDATE invocations on 4 KiB pages.
    pub static VALIDATED_4K: AtomicUsize = AtomicUsize::new(0);

    /// Number of Page State Change retries after hypervisor interruption.
    pub static PSC_RETRIES: AtomicUsize = AtomicUsize::new(0);
}

trait Validatable4KiB {
    /// Validate a region of memory using 4 KiB pages.
    ///
    /// Args:
    ///   pt: pointer to the page table we can mutate to map 4 KiB pages to
    ///       memory
    fn pvalidate(&self, pt: &mut MappedPage<PT>) -> Result<(), InstructionError>;
}

impl Validatable4KiB for PhysFrameRange<Size4KiB> {
    fn pvalidate(&self, pt: &mut MappedPage<PT>) -> Result<(), InstructionError> {
        pvalidate_range(self, pt, PageTableFlags::empty(), &counters::VALIDATED_4K, |addr, err| {
            match err {
                InstructionError::ValidationStatusNotUpdated => {
                    // SECURITY: CF=1 during first-touch acceptance means the
                    // RMP entry for this GPA was already Validated=1. Under SNP
                    // this indicates a double-validation / page-aliasing attack
                    // by the hypervisor (the hypervisor can RMPUPDATE a second
                    // SPA to the same GPA and have us PVALIDATE it). AMD 56421
                    // and the Linux/OVMF reference implementations require this
                    // to be fatal.
                    panic!(
                        "PVALIDATE CF=1 (double-validation) at GPA {:#x}; possible \
                         hypervisor page-aliasing attack",
                        addr.as_u64()
                    );
                }
                other => Err(other),
            }
        })
    }
}

trait Validatable2MiB {
    /// Validate a region of memory using 2 MiB pages, falling back to 4 KiB if
    /// necessary.
    ///
    /// Args:
    ///   pd: pointer to the page directory we can mutate to map 2 MiB pages to
    /// memory   pt: pointer to the page table we can mutate to map 4 KiB
    /// pages to memory   encrypted: value of the encrypted bit in the page
    /// table
    fn pvalidate(
        &self,
        pd: &mut MappedPage<PD>,
        pt: &mut MappedPage<PT>,
    ) -> Result<(), InstructionError>;
}

impl Validatable2MiB for PhysFrameRange<Size2MiB> {
    fn pvalidate(
        &self,
        pd: &mut MappedPage<PD>,
        pt: &mut MappedPage<PT>,
    ) -> Result<(), InstructionError> {
        pvalidate_range(
            self,
            pd,
            PageTableFlags::HUGE_PAGE,
            &counters::VALIDATED_2M,
            |addr, err| match err {
                InstructionError::FailSizeMismatch => {
                    // 2MiB is no go, fail back to 4KiB pages.
                    counters::ERROR_FAIL_SIZE_MISMATCH.fetch_add(1, Ordering::SeqCst);
                    // This will not panic as every address that is 2
                    // MiB-aligned is by definition also 4 KiB-aligned.
                    let start = PhysFrame::<Size4KiB>::from_start_address(addr).unwrap();
                    let range = PhysFrame::range(start, start + 512);
                    range.pvalidate(pt)
                }
                InstructionError::ValidationStatusNotUpdated => {
                    // SECURITY: CF=1 during first-touch acceptance indicates a
                    // double-validation / page-aliasing attack by the
                    // hypervisor. See the 4 KiB path above for details. This
                    // must be fatal.
                    panic!(
                        "PVALIDATE CF=1 (double-validation) at GPA {:#x}; possible \
                         hypervisor page-aliasing attack",
                        addr.as_u64()
                    );
                }
                other => Err(other),
            },
        )
    }
}

/// Number of `Interrupted` retries between periodic progress log messages.
///
/// Logs roughly every few seconds to minutes when spinning, depending on
/// `VMGEXIT` round-trip latency.
const PSC_RETRY_LOG_INTERVAL: usize = 1_000_000;

/// Performs a Page State Change on `frame`, retrying indefinitely while
/// interrupted by the hypervisor.
///
/// # Panics
///
/// Panics if the GHCB is not initialized or the hypervisor returns a
/// non-retryable error.
fn page_state_change_frame<S: NotGiantPageSize>(
    frame: PhysFrame<S>,
    assignment: MsrPageAssignment,
) {
    let gpa = frame.start_address().as_u64();
    let mut current_page = None;

    for attempts in 1usize.. {
        // Keep the GHCB spinlock guard scoped to this block so it is dropped
        // before logging or panicking (both write to serial over the GHCB).
        let result = {
            let mut ghcb = GHCB_WRAPPER.get().expect("GHCB not initialized");
            ghcb.page_state_change(frame, assignment, current_page)
        };
        match result {
            Ok(()) => return,
            Err(PageStateChangeError::Interrupted { cur_page }) => {
                let total_retries = counters::PSC_RETRIES.fetch_add(1, Ordering::SeqCst) + 1;
                if total_retries.is_multiple_of(PSC_RETRY_LOG_INTERVAL) {
                    log::warn!(
                        "page state change for GPA {gpa:#x} (size={:#x}, cur_page={cur_page}) \
                         still retrying after {attempts} attempts ({total_retries} total)",
                        S::SIZE,
                    );
                }
                current_page = Some(cur_page);
            }
            Err(err) => panic!(
                "page state change for GPA {gpa:#x} (size={:#x}, start_page={}, \
                 attempts={attempts}): {err}",
                S::SIZE,
                current_page.unwrap_or_default(),
            ),
        }
    }
    unreachable!("usize retry counter exhausted");
}

trait PageStateChange {
    /// Performs a Page State Change on all frames in `self`, retrying while
    /// interrupted by the hypervisor.
    ///
    /// # Panics
    ///
    /// Panics if the GHCB is not initialized or the hypervisor returns a
    /// non-retryable error.
    fn page_state_change(&self, assignment: MsrPageAssignment);
}

impl<S: NotGiantPageSize> PageStateChange for PhysFrameRange<S> {
    fn page_state_change(&self, assignment: MsrPageAssignment) {
        // Future optimization: do this operation in batches of 253 frames
        // (that's how many can fit in one PageStateChange request) instead of
        // one at a time.
        for frame in *self {
            page_state_change_frame(frame, assignment);
        }
    }
}

/// Calls `PVALIDATE` on all memory ranges specified in the E820 table with type
/// `RAM`.
pub fn validate_memory(e820_table: &[BootE820Entry]) {
    log::info!("starting SEV-SNP memory validation");

    let mut page_tables = oak_stage0::paging::PAGE_TABLE_REFS.get().unwrap().lock();

    // Page directory, for validation with 2 MiB pages.
    let mut validation_pd = MappedPage::new(VirtAddr::new(Size1GiB::SIZE)).unwrap();
    // For virtual address space, we currently shouldn't have anything at the
    // second gigabyte, so we can map the page to virtual address [1 GiB..2
    // GiB).
    if page_tables.pdpt[1].flags().contains(PageTableFlags::PRESENT) {
        panic!("PDPT[1] is in use");
    }
    page_tables.pdpt[1].set_lower_level_table::<Sev>(
        validation_pd.page_table.as_ref(),
        PageTableFlags::PRESENT | PageTableFlags::NO_EXECUTE,
    );

    // Page table, for validation with 4 KiB pages.
    let mut validation_pt = MappedPage::new(VirtAddr::new(Size2MiB::SIZE)).unwrap();
    // Find a location for our (temporary) page table. The initial page tables
    // map [0..2MiB), so it should be safe to put our temporary mappings at
    // [2..4MiB).
    if page_tables.pd_0[1].flags().contains(PageTableFlags::PRESENT) {
        panic!("PD_0[1] is in use");
    }
    page_tables.pd_0[1].set_lower_level_table::<Sev>(
        validation_pt.page_table.as_ref(),
        PageTableFlags::PRESENT | PageTableFlags::NO_EXECUTE,
    );

    // We already pvalidated the memory in the first 640KiB of RAM in the boot
    // assembly code. We avoid redoing this as calling pvalidate again on these
    // pages leads to unexpected results, such us removing the shared state from
    // the RMP for the fw_cfg DMA buffer.
    let min_addr = 0xA0000;

    // SECURITY: The stage0 firmware ROM is mapped just below 4 GiB and was
    // launched as PAGE_TYPE_NORMAL (RMP.Validated=1) by SNP_LAUNCH_UPDATE. A
    // malicious hypervisor must not be able to make us issue PSC+PVALIDATE over
    // those GPAs, or it can create validated page aliases for our own
    // .text/.rodata (SNP double-validation attack).
    for entry in e820_table {
        if entry.entry_type() != Some(E820EntryType::RAM) || entry.addr() < min_addr {
            continue;
        }

        let end = entry.addr().checked_add(entry.size()).unwrap_or_else(|| {
            panic!("invalid E820 RAM entry [{:#x}, +{:#x})", entry.addr(), entry.size())
        });

        // Defense-in-depth: refuse to accept memory that overlaps the firmware
        // ROM window. The CF=1 panic above is the primary mitigation; this
        // check makes the attack fail before any PSC is even issued.
        if (entry.addr() as u64) < oak_stage0::FIRMWARE_ROM_GUARD.end
            && (end as u64) > oak_stage0::FIRMWARE_ROM_GUARD.start
        {
            panic!(
                "hypervisor-supplied E820 RAM entry [{:#x}, {:#x}) overlaps firmware ROM \
                 window; refusing to PVALIDATE",
                entry.addr(),
                end
            );
        }

        let (Ok(start), Ok(limit)) =
            (PhysAddr::try_new(entry.addr() as u64), PhysAddr::try_new(end as u64))
        else {
            panic!("invalid E820 RAM physical address range [{:#x}, {:#x})", entry.addr(), end);
        };
        let start_address = start.align_up(Size4KiB::SIZE);
        let limit_address = limit.align_down(Size4KiB::SIZE);

        assert!(
            start_address <= limit_address,
            "invalid E820 RAM entry [{:#x}, {:#x})",
            entry.addr(),
            end
        );

        // Attempt to validate as many pages as possible using 2 MiB pages (aka
        // hugepages).
        let hugepage_start = start_address.align_up(Size2MiB::SIZE);
        let hugepage_limit = limit_address.align_down(Size2MiB::SIZE);

        // If start_address == hugepage_start, we're aligned with 2M address
        // boundary. Otherwise, we need to process any 4K pages before the
        // alignment. Note that limit_address may be less than hugepage_start,
        // which means that the E820 entry was less than 2M in size and didn't
        // cross a 2M boundary.
        if hugepage_start > start_address {
            let limit = core::cmp::min(hugepage_start, limit_address);
            // We know the addresses are aligned to at least 4K, so the unwraps
            // are safe.
            let range = PhysFrame::<Size4KiB>::range(
                PhysFrame::from_start_address(start_address).unwrap(),
                PhysFrame::from_start_address(limit).unwrap(),
            );
            range.page_state_change(MsrPageAssignment::Private);
            range.pvalidate(&mut validation_pt).expect("failed to validate memory");
        }

        // If hugepage_limit > hugepage_start, we've got some contiguous 2M
        // chunks that we can process as hugepages.
        if hugepage_limit > hugepage_start {
            // These unwraps can't fail as we've made sure that the addresses
            // are 2 MiB-aligned.
            let range = PhysFrame::<Size2MiB>::range(
                PhysFrame::from_start_address(hugepage_start).unwrap(),
                PhysFrame::from_start_address(hugepage_limit).unwrap(),
            );
            range.page_state_change(MsrPageAssignment::Private);
            range
                .pvalidate(&mut validation_pd, &mut validation_pt)
                .expect("failed to validate memory");
        }

        // And finally, we may have some trailing 4K pages in [hugepage_limit,
        // limit_address) that we need to process.
        if limit_address > hugepage_limit {
            let start = core::cmp::max(start_address, hugepage_limit);
            // We know the addresses are aligned to at least 4K, so the unwraps
            // are safe.
            let range = PhysFrame::<Size4KiB>::range(
                PhysFrame::from_start_address(start).unwrap(),
                PhysFrame::from_start_address(limit_address).unwrap(),
            );
            range.page_state_change(MsrPageAssignment::Private);
            range.pvalidate(&mut validation_pt).expect("failed to validate memory");
        }
    }

    // Locate the legacy range [0xC_0000, 0x10_0000) (option ROM area and SMBIOS
    // range) in the E820 table.
    // Unwrap() will panic if entry not found with expected start, size, and
    // type.
    let legacy_range_entry = e820_table
        .iter()
        .find(|entry| {
            entry.addr() == 0xC_0000
                && entry.size() == 0x4_0000
                && entry.entry_type() == Some(E820EntryType::RESERVED)
        })
        .expect("couldn't find legacy memory range");

    // Pvalidate the legacy range since legacy code may scan it even if the
    // range is marked as reserved: the SMBIOS entry point table search, and
    // Linux's iBFT search, which reads 0xC0000 onwards before it has a GHCB, so
    // an unvalidated page there is a fatal #VC (error code 0x404).
    let range = PhysFrame::<Size4KiB>::range(
        PhysFrame::from_start_address(PhysAddr::new(legacy_range_entry.addr() as u64)).unwrap(),
        PhysFrame::from_start_address(PhysAddr::new(
            (legacy_range_entry.addr() + legacy_range_entry.size()) as u64,
        ))
        .unwrap(),
    );
    range.pvalidate(&mut validation_pt).expect("failed to validate legacy memory");

    // Safety: the E820 table indicates that this is the correct memory segment.
    let legacy_range_bytes = unsafe {
        core::slice::from_raw_parts_mut::<u8>(
            legacy_range_entry.addr() as *mut u8,
            legacy_range_entry.size(),
        )
    };
    // Zeroize the legacy range bytes to avoid legacy code reading garbage.
    legacy_range_bytes.zeroize();

    page_tables.pd_0[1].set_unused();
    page_tables.pdpt[1].set_unused();
    tlb::flush_all();
    log::info!("SEV-SNP memory validation complete.");
    log::info!("  Validated using 2 MiB pages: {}", counters::VALIDATED_2M.load(Ordering::SeqCst));
    log::info!("  Validated using 4 KiB pages: {}", counters::VALIDATED_4K.load(Ordering::SeqCst));
    log::info!(
        "  Valid state not updated: {}",
        counters::ERROR_VALIDATION_STATUS_NOT_UPDATED.load(Ordering::SeqCst)
    );
    log::info!(
        "  RMP page size mismatch errors (fallback to 4K): {}",
        counters::ERROR_FAIL_SIZE_MISMATCH.load(Ordering::SeqCst)
    );
    log::info!(
        "  Page state change retries (interrupted): {}",
        counters::PSC_RETRIES.load(Ordering::SeqCst)
    );
}

pub fn change_frame_state(
    frame: PhysFrame<Size4KiB>,
    state: PageAssignment,
) -> Result<(), &'static str> {
    if sev_status().contains(SevStatus::SNP_ACTIVE) {
        let request = SnpPageStateChangeRequest::new(
            frame.start_address().as_u64() as usize,
            state.into_msr(),
        )
        .expect("invalid address for page location");
        change_snp_page_state(request)?;
    }
    Ok(())
}

/// Rescinds validation for a 4 KiB page in the RMP when transitioning from
/// Private to Shared under SEV-SNP.
pub fn invalidate_page(page: Page<Size4KiB>) -> Result<(), &'static str> {
    if sev_status().contains(SevStatus::SNP_ACTIVE) {
        match pvalidate(
            page.start_address().as_u64() as usize,
            SevPageSize::Page4KiB,
            Validation::Unvalidated,
        ) {
            Ok(()) => {}
            Err(InstructionError::ValidationStatusNotUpdated) => {
                // SECURITY: CF=1 when rescinding validation means the frame the
                // hypervisor currently presents for this GPA is already
                // Validated=0, i.e. it is not the frame we validated at boot.
                // Ignoring it leaves the original frame Validated=1, and the
                // subsequent revalidation of the substituted frame succeeds
                // with CF=0, so the hypervisor ends up with two validated
                // frames for one GPA (page aliasing). Every page reaching this
                // function is Validated=1 beforehand, so CF=1 is never benign
                // here. Must be fatal, matching revalidate_page below and the
                // first-touch policy at lines 207-218.
                panic!(
                    "PVALIDATE CF=1 (unexpected unvalidated state) on share at GPA {:#x}; \
                     possible hypervisor page-aliasing attack",
                    page.start_address().as_u64()
                );
            }
            Err(_) => return Err("shared page invalidation failed"),
        }
    }
    Ok(())
}

pub fn revalidate_page(page: Page<Size4KiB>) -> Result<(), &'static str> {
    if sev_status().contains(SevStatus::SNP_ACTIVE) {
        let counter = AtomicUsize::new(0);
        match page.pvalidate(&counter) {
            Ok(()) => {}
            Err(InstructionError::ValidationStatusNotUpdated) => {
                // SECURITY: CF=1 on re-validation means the hypervisor did not
                // honour the Private->Shared->Private round-trip and the RMP
                // entry is still Validated=1 - a double-validation /
                // page-aliasing attack signal. Must be fatal, matching the
                // first-touch policy at lines 207-218 above.
                panic!(
                    "PVALIDATE CF=1 (double-validation) on unshare at GPA {:#x}; \
                     possible hypervisor page-aliasing attack",
                    page.start_address().as_u64()
                );
            }
            Err(_) => return Err("shared page revalidation failed"),
        }
    }
    Ok(())
}
