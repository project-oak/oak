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

use core::sync::atomic::Ordering;

use x86_64::{
    PhysAddr,
    structures::paging::{
        PageSize, PhysFrame, Size2MiB, Size4KiB, frame::PhysFrameRange, page::NotGiantPageSize,
    },
};
pub mod counters {
    use core::sync::atomic::AtomicUsize;

    /// Number of FAIL_SIZEMISMATCH errors when invoking TDG.MEM.PAGE.ACCEPT on
    /// 2 MiB pages.
    pub static ERROR_FAIL_SIZE_MISMATCH: AtomicUsize = AtomicUsize::new(0);

    /// Number of successful TDG.MEM.PAGE.ACCEPT invocations on 2 MiB pages.
    pub static ACCEPTED_2M: AtomicUsize = AtomicUsize::new(0);

    /// Number of successful TDG.MEM.PAGE.ACCEPT invocations on 4 KiB pages.
    pub static ACCEPTED_4K: AtomicUsize = AtomicUsize::new(0);
}

pub trait TdAcceptPage {
    fn accept_page(&self) -> Result<(), &'static str>;
}

impl<S: NotGiantPageSize + oak_tdx_guest::tdcall::TdxSize> TdAcceptPage for PhysFrameRange<S> {
    fn accept_page(&self) -> Result<(), &'static str> {
        for frame in *self {
            if frame.size() == 4096 {
                oak_tdx_guest::tdcall::accept_memory(frame).expect("map 4k cannot fail");
                counters::ACCEPTED_4K.fetch_add(1, Ordering::SeqCst);
            } else {
                use oak_tdx_guest::tdcall::AcceptMemoryError;
                match oak_tdx_guest::tdcall::accept_memory(frame) {
                    Ok(()) => {
                        counters::ACCEPTED_2M.fetch_add(1, Ordering::SeqCst);
                    }
                    Err(AcceptMemoryError::AlreadyAccepted) => {
                        // SECURITY: TDX_PAGE_ALREADY_ACCEPTED during
                        // first-touch acceptance means the Secure EPT leaf for
                        // this GPA is already MAPPED, i.e. the untrusted host
                        // made us "accept" memory that is already in use (for
                        // example the firmware's own BFV, merged into a 2 MiB
                        // leaf with TDH.MEM.PAGE.PROMOTE). The TDX module does
                        // not zero such a page, so it must never be handed out
                        // as fresh RAM. Treat it as fatal, exactly like the 4
                        // KiB path above and like the SEV-SNP PVALIDATE
                        // CF=1 (double-validation) handling in stage0_sev.
                        panic!(
                            "TDG.MEM.PAGE.ACCEPT returned ALREADY_ACCEPTED for the 2 MiB page at GPA \
                             {:#x}; possible hypervisor memory-map attack",
                            frame.start_address().as_u64()
                        );
                    }
                    Err(AcceptMemoryError::PageSizeMisMatch) => {
                        // cannot accept as 2MiB. let's try 4KiB
                        counters::ERROR_FAIL_SIZE_MISMATCH.fetch_add(1, Ordering::SeqCst);
                        let start_addr_u64 = frame.start_address().as_u64();
                        let limit_addr_u64 = start_addr_u64 + 2 * 1024 * 1024;
                        let start_address = PhysAddr::new(start_addr_u64);
                        let limit = PhysAddr::new(limit_addr_u64);
                        let range = PhysFrame::<Size4KiB>::range(
                            PhysFrame::from_start_address(start_address).unwrap(),
                            PhysFrame::from_start_address(limit).unwrap(),
                        );
                        range.accept_page().unwrap();
                    }
                    _ => {
                        // InvalidOperandInRcx or OperandBusy
                        panic!("oops");
                    }
                }
            }
        }

        Ok(())
    }
}

pub fn accept_memory_range(range: PhysFrameRange<Size4KiB>) {
    if range.is_empty() {
        return;
    }
    let start_address = range.start.start_address();
    let limit_address = range.end.start_address();

    // Attempt to validate as many pages as possible using 2 MiB pages (aka
    // hugepages).
    let hugepage_start = start_address.align_up(Size2MiB::SIZE);
    let hugepage_limit = limit_address.align_down(Size2MiB::SIZE);

    // If start_address == hugepage_start, we're aligned with 2M address
    // boundary. Otherwise, we need to process any 4K pages before the
    // alignment. Note that limit_address may be less than hugepage_start, which
    // means that the E820 entry was less than 2M in size and didn't cross a 2M
    // boundary.
    if hugepage_start > start_address {
        let limit = core::cmp::min(hugepage_start, limit_address);
        // We know the addresses are aligned to at least 4K, so the unwraps are
        // safe.
        let leading = PhysFrame::<Size4KiB>::range(
            range.start,
            PhysFrame::from_start_address(limit).unwrap(),
        );
        leading.accept_page().unwrap();
    }

    // If hugepage_limit > hugepage_start, we've got some contiguous 2M chunks
    // that we can process as hugepages.
    if hugepage_limit > hugepage_start {
        // These unwraps can't fail as we've made sure that the addresses are 2
        // MiB-aligned.
        let huge = PhysFrame::<Size2MiB>::range(
            PhysFrame::from_start_address(hugepage_start).unwrap(),
            PhysFrame::from_start_address(hugepage_limit).unwrap(),
        );
        huge.accept_page().unwrap();
    }
    // And finally, we may have some trailing 4K pages in [hugepage_limit,
    // limit_address) that we need to process.
    if limit_address > hugepage_limit {
        let start = core::cmp::max(start_address, hugepage_limit);
        // We know the addresses are aligned to at least 4K, so the unwraps are
        // safe.
        let trailing =
            PhysFrame::<Size4KiB>::range(PhysFrame::from_start_address(start).unwrap(), range.end);
        trailing.accept_page().unwrap();
    }
}
