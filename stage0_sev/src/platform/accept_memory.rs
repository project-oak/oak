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
use spinning_top::{Spinlock, guard::SpinlockGuard};
use x86_64::{
    PhysAddr, VirtAddr,
    instructions::tlb,
    structures::paging::{
        Page, PageSize, PageTableFlags, PageTableIndex, PhysFrame, Size2MiB, Size4KiB,
        frame::PhysFrameRange, page::NotGiantPageSize,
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

fn pvalidate_range<S: NotGiantPageSize + ValidatablePageSize, L: Leaf, F>(
    range: &PhysFrameRange<S>,
    base_page: Page<S>,
    page_table: &PageTable<L>,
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
    let pages = Page::<S>::range(base_page, base_page + 512);

    // We have 512 entries to play with, but the frame range can contain many
    // more entries than that. Thus, we need to iterate over the range in chunks
    // of 512; the easiest way to do it is to iterate over the page directory
    // itself, and for each entry, fetch the next entry in the range. If we've
    // covered everything, `range.next()` will return `None`, and the count
    // will be zero once we've covered everything.
    page_table.zero();

    while page_table
        .iter()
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

        if let Some(err) = page_table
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
        page_table.zero();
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

fn pvalidate_4k_frames(
    range: &PhysFrameRange<Size4KiB>,
    pt: &PageTable<PT>,
) -> Result<(), InstructionError> {
    pvalidate_range(
        range,
        VALIDATION_4K_PAGE,
        pt,
        PageTableFlags::empty(),
        &counters::VALIDATED_4K,
        |addr, err| match err {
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
        },
    )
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

/// Virtual pages in unused `PDPT` slots reserved temporarily for SEV-SNP
/// `PVALIDATE` mappings.
///
/// Virtual addresses `[1 GiB, 2 GiB)` (`PDPT[1]`) and `[2 GiB, 3 GiB)`
/// (`PDPT[2]`) are unused by stage0, so mounting validation tables here avoids
/// colliding with `PD_0[1..512]` (which `paging::map_additional_memory`
/// populates for `[2 MiB, 1 GiB)`).
const VALIDATION_2M_PAGE: Page<Size2MiB> = Page::from_page_table_indices_2mib(
    PageTableIndex::new(0),
    PageTableIndex::new(1),
    PageTableIndex::new(0),
);
const VALIDATION_4K_PAGE: Page<Size4KiB> = Page::from_page_table_indices(
    PageTableIndex::new(0),
    PageTableIndex::new(2),
    PageTableIndex::new(0),
    PageTableIndex::new(0),
);

/// Singleton storage for the temporary SEV-SNP `PVALIDATE` page tables.
static VALIDATION_PAGE_TABLES: Spinlock<ValidationPageTables> =
    Spinlock::new(ValidationPageTables::new());

/// Temporary page tables used to map physical frames during SEV-SNP
/// `PVALIDATE`.
struct ValidationPageTables {
    pd_2m: PageTable<PD>,
    pd_for_4k: PageTable<PD>,
    pt_4k: PageTable<PT>,
}

impl ValidationPageTables {
    const fn new() -> Self {
        Self { pd_2m: PageTable::new(), pd_for_4k: PageTable::new(), pt_4k: PageTable::new() }
    }

    /// Mounts the singleton validation page tables into `PAGE_TABLE_REFS` and
    /// returns an RAII guard that unmounts them and flushes the TLB on drop.
    fn mount() -> MountedValidationPageTables {
        let tables =
            VALIDATION_PAGE_TABLES.try_lock().expect("validation page tables already mounted");
        let pdpt_2m_idx = VALIDATION_2M_PAGE.p3_index();
        let pdpt_4k_idx = VALIDATION_4K_PAGE.p3_index();
        // SAFETY: `VALIDATION_PAGE_TABLES` is a `static` in identity-mapped
        // `.bss`, and nothing in this module takes `&mut ValidationPageTables`
        // via `SpinlockGuard::deref_mut` (all mutations go through
        // `&self`/`UnsafeCell`), so `pt_4k` is never moved or dropped.
        // `MountedValidationPageTables::drop` unmounts `PDPT[2]` and flushes
        // the TLB before releasing the spinlock.
        unsafe {
            tables.pd_for_4k[VALIDATION_4K_PAGE.p2_index()].set_lower_level_table::<Sev>(
                Pin::new_unchecked(&tables.pt_4k),
                PageTableFlags::PRESENT | PageTableFlags::NO_EXECUTE,
            );
        }

        let page_tables = oak_stage0::paging::PAGE_TABLE_REFS.get().unwrap().lock();
        assert!(
            !page_tables.pdpt()[pdpt_2m_idx].flags().contains(PageTableFlags::PRESENT),
            "PDPT[{}] is in use",
            u16::from(pdpt_2m_idx),
        );
        assert!(
            !page_tables.pdpt()[pdpt_4k_idx].flags().contains(PageTableFlags::PRESENT),
            "PDPT[{}] is in use",
            u16::from(pdpt_4k_idx),
        );

        // SAFETY: `tables.pd_2m` and `tables.pd_for_4k` live in the identity-
        // mapped static `VALIDATION_PAGE_TABLES` and are never moved (nothing
        // takes `&mut ValidationPageTables` via `SpinlockGuard::deref_mut`; all
        // mutations go through `&self`/`UnsafeCell`), remaining alive at their
        // fixed addresses until `MountedValidationPageTables::drop` clears
        // these `PDPT` entries and flushes the TLB.
        unsafe {
            page_tables.pdpt()[pdpt_2m_idx].set_lower_level_table::<Sev>(
                Pin::new_unchecked(&tables.pd_2m),
                PageTableFlags::PRESENT | PageTableFlags::NO_EXECUTE,
            );
            page_tables.pdpt()[pdpt_4k_idx].set_lower_level_table::<Sev>(
                Pin::new_unchecked(&tables.pd_for_4k),
                PageTableFlags::PRESENT | PageTableFlags::NO_EXECUTE,
            );
        }

        MountedValidationPageTables { tables }
    }
}

/// RAII guard that keeps the temporary validation page tables mounted in
/// `PAGE_TABLE_REFS` and unmounts + flushes the TLB on drop.
struct MountedValidationPageTables {
    tables: SpinlockGuard<'static, ValidationPageTables>,
}

impl MountedValidationPageTables {
    /// Validates a region of memory using 4 KiB pages.
    fn pvalidate_4k(&mut self, range: &PhysFrameRange<Size4KiB>) -> Result<(), InstructionError> {
        pvalidate_4k_frames(range, &self.tables.pt_4k)
    }

    /// Validates a region of memory using 2 MiB pages, falling back to 4 KiB if
    /// necessary.
    fn pvalidate_2m(&mut self, range: &PhysFrameRange<Size2MiB>) -> Result<(), InstructionError> {
        pvalidate_range(
            range,
            VALIDATION_2M_PAGE,
            &self.tables.pd_2m,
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
                    pvalidate_4k_frames(&range, &self.tables.pt_4k)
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

impl Drop for MountedValidationPageTables {
    fn drop(&mut self) {
        let page_tables = oak_stage0::paging::PAGE_TABLE_REFS.get().unwrap().lock();
        page_tables.pdpt()[VALIDATION_2M_PAGE.p3_index()].set_unused();
        page_tables.pdpt()[VALIDATION_4K_PAGE.p3_index()].set_unused();
        tlb::flush_all();
        self.tables.pt_4k.zero();
        self.tables.pd_2m.zero();
    }
}

/// Calls `PVALIDATE` on all memory ranges specified in the E820 table with type
/// `RAM`.
pub fn validate_memory(e820_table: &[BootE820Entry]) {
    log::info!("starting SEV-SNP memory validation");

    let mut mounted = ValidationPageTables::mount();

    // We already pvalidated the memory in the first 640KiB of RAM in the boot
    // assembly code. We avoid redoing this as calling pvalidate again on these
    // pages leads to unexpected results, such us removing the shared state from
    // the RMP for the fw_cfg DMA buffer.
    let min_addr = oak_stage0::PRE_ACCEPTED_LOW_MEMORY_END as usize;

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
            mounted.pvalidate_4k(&range).expect("failed to validate memory");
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
            mounted.pvalidate_2m(&range).expect("failed to validate memory");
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
            mounted.pvalidate_4k(&range).expect("failed to validate memory");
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
    mounted.pvalidate_4k(&range).expect("failed to validate legacy memory");
    drop(mounted);

    // Safety: the E820 table indicates that this is the correct memory segment.
    let legacy_range_bytes = unsafe {
        core::slice::from_raw_parts_mut::<u8>(
            legacy_range_entry.addr() as *mut u8,
            legacy_range_entry.size(),
        )
    };
    // Zeroize the legacy range bytes to avoid legacy code reading garbage.
    legacy_range_bytes.zeroize();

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
