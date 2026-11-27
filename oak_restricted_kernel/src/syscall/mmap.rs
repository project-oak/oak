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

use core::{
    cmp::max,
    ffi::{c_int, c_size_t, c_void},
    iter::repeat_with,
    ops::DerefMut,
    slice,
};

use oak_hal::PageAssignment;
use oak_restricted_kernel_interface::{
    Errno,
    syscalls::{MmapFlags, MmapProtection},
};
use x86_64::{
    VirtAddr,
    structures::paging::{
        FrameAllocator, Page, PageSize, PageTableFlags, Size2MiB, mapper::Mapper,
    },
};

use crate::{
    FRAME_ALLOCATOR, PAGE_TABLES,
    mm::{encryption_aware_page_table_flags, is_user_range},
};

pub fn mmap(
    addr: Option<VirtAddr>,
    size: usize,
    prot: MmapProtection,
    flags: MmapFlags,
) -> Result<&'static mut [u8], Errno> {
    if size == 0 {
        log::warn!("invalid size passed to mmap: {}", size);
        return Err(Errno::EINVAL);
    }

    if !flags.contains(MmapFlags::MAP_ANONYMOUS) || !flags.contains(MmapFlags::MAP_PRIVATE) {
        log::warn!("invalid flags passed to mmap: {:?}", flags);
        return Err(Errno::EINVAL);
    }

    // Don't touch anything below 2 MiB boundary (we don't want to make 0x0 a
    // valid address). We also need to ensure the address is aligned to a 2 MiB
    // boundary; adjust the address, if we're allowed to do so.
    let addr = if flags.contains(MmapFlags::MAP_FIXED) {
        let addr = addr.ok_or(Errno::EINVAL)?;
        if !addr.is_aligned(Size2MiB::SIZE) || addr.as_u64() < Size2MiB::SIZE {
            log::warn!("mmap: requested address invalid: {:?}", addr);
            return Err(Errno::EINVAL);
        }
        addr
    } else {
        max(addr.unwrap_or(VirtAddr::zero()), VirtAddr::new(Size2MiB::SIZE))
            .align_up(Size2MiB::SIZE)
    };

    // We only deal with 2 MiB pages, so round `size` up to the closest 2 MiB
    // boundary as well. Use a checked rounding so a huge `size` can't wrap to a
    // small one.
    let size =
        (size as u64).checked_next_multiple_of(Size2MiB::SIZE).ok_or(Errno::EINVAL)? as usize;
    let count = size / Size2MiB::SIZE as usize;

    // A fixed mapping must fit in user space. Check this before building the
    // page range below, as `start + count` panics if the range runs past the
    // end of the canonical lower half.
    if flags.contains(MmapFlags::MAP_FIXED) && !is_user_range(addr.as_u64(), size) {
        log::warn!("mmap: requested range not in user space: {:?}, size {}", addr, size);
        return Err(Errno::EINVAL);
    }

    // Allocate enough physical frames to cover the request.
    // Iterator that keeps allocating physical frames.
    let frames = repeat_with(|| FRAME_ALLOCATOR.lock().allocate_frame());

    let pt_flags = encryption_aware_page_table_flags(
        PageTableFlags::PRESENT
            | PageTableFlags::USER_ACCESSIBLE
            | if prot.contains(MmapProtection::PROT_EXEC) {
                PageTableFlags::empty()
            } else {
                PageTableFlags::NO_EXECUTE
            }
            | if prot.contains(MmapProtection::PROT_WRITE) {
                PageTableFlags::WRITABLE
            } else {
                PageTableFlags::empty()
            },
        PageAssignment::Private,
    );

    let pages = {
        // This critical section is rather long...
        let mut pt_guard = PAGE_TABLES.lock();
        let pt = pt_guard.get_mut().unwrap();

        // Now, find a gap in the page tables that satisifies the following:
        //  - in the lower half of virtual memory (user space)
        //  - greater or equal to `addr`
        //  - of at least size `size` (with size rounded up to the next 2 MiB
        //    boundary)
        let pages = if flags.contains(MmapFlags::MAP_FIXED) {
            let start = Page::containing_address(addr);
            let pages = Page::<Size2MiB>::range(start, start + count as u64);
            pt.is_unallocated(pages).map(|()| pages).ok()
        } else {
            pt.find_unallocated_pages(Page::<Size2MiB>::containing_address(addr), count)
        }
        .ok_or_else(|| {
            log::warn!("mmap: could not find suitable virtual addresses for request");
            Errno::ENOMEM
        })?;

        // Ensure the pages are in user space (lower half of virtual memory).
        //
        // Note that PageRange::end is exclusive, so we subtract one to get the
        // last (inclusive) virtual address.
        if pages.start.start_address().as_u64() & (1 << 63) != 0
            || (pages.end.start_address().as_u64() - 1) & (1 << 63) != 0
        {
            log::warn!("mmap: requested pages not in user space: {:?}", pages);
            return Err(Errno::EINVAL);
        }

        // For each page we also need a physical frame to back it to create a
        // mapping.
        for (page, frame) in pages.zip(frames) {
            // Safety: find_unallocated_pages returns, well, unallocated pages
            // and we've held the lock all the time so we can be sure that
            // nobody else has mapped those pages.
            unsafe {
                pt.map_to_with_table_flags(
                    page,
                    frame.ok_or_else(|| {
                        log::warn!(
                            "mmap: could not get physical frame for request (memory exhausted?)"
                        );
                        let valid = FRAME_ALLOCATOR.lock().num_valid_frames();
                        log::debug!(
                            "total number of physical memory frames: {} * 2 MiB, {} * 4 KiB",
                            valid.0,
                            valid.1
                        );
                        let allocated = FRAME_ALLOCATOR.lock().num_allocated_frames();
                        log::debug!(
                            "number of allocated physical memory frames: {} * 2 MiB, {} * 4 KiB",
                            allocated.0,
                            allocated.1
                        );

                        Errno::ENOMEM
                    })?,
                    pt_flags,
                    encryption_aware_page_table_flags(
                        PageTableFlags::PRESENT
                            | PageTableFlags::WRITABLE
                            | PageTableFlags::USER_ACCESSIBLE,
                        PageAssignment::Private,
                    ),
                    FRAME_ALLOCATOR.lock().deref_mut(),
                )
                .map_err(|err| {
                    log::error!(
                        "error updating page tables for address {}: {:?}",
                        page.start_address().as_u64(),
                        err
                    );
                    Errno::ENOMEM
                })?
                .flush();
            }
        }

        pages
    };

    // Safety: we've just allocated and mapped that chunk of memory, so (a) we
    // know it's valid and (b) nobody else can have a reference to it yet.
    let buf = unsafe { slice::from_raw_parts_mut(pages.start.start_address().as_mut_ptr(), size) };
    // Zero out the memory, as required by mmap() semantics.
    buf.fill(0u8);
    Ok(buf)
}

pub fn syscall_mmap(
    addr: *const c_void,
    size: c_size_t,
    prot: usize,
    flags: usize,
    fd: c_int,
    offset: usize,
) -> isize {
    if fd != -1 || offset != 0 {
        log::warn!("mmap syscall called with invalid fd: {} or offset: {}", fd, offset);
    }
    let prot = if let Some(prot) = MmapProtection::from_bits(prot as i32) {
        prot
    } else {
        log::warn!("invalid protection flags passed to mmap: {}", prot);
        return Errno::EINVAL as isize;
    };

    let flags = if let Some(flags) = MmapFlags::from_bits(flags as i32) {
        flags
    } else {
        log::warn!("invalid flags passed to mmap: {}", flags);
        return Errno::EINVAL as isize;
    };

    // Ring 3 must not get an executable page, and there is no `mprotect` to
    // close one later, so this is the only place to refuse it. `EPERM` rather
    // than `EINVAL`: the bit is valid ABI, it is the request that is refused.
    if prot.contains(MmapProtection::PROT_EXEC) {
        log::warn!("mmap: refusing PROT_EXEC; the kernel grants no executable memory to Ring 3");
        return Errno::EPERM as isize;
    }

    // `addr` is untrusted user input; a non-canonical value must not be allowed
    // to panic the kernel (`VirtAddr::new`). Reject it with EINVAL instead.
    let addr = match VirtAddr::try_new(addr as u64) {
        Ok(addr) => addr,
        Err(_) => {
            log::warn!("mmap: non-canonical address passed to mmap");
            return Errno::EINVAL as isize;
        }
    };

    mmap(Some(addr), size, prot, flags).map_or_else(|err| err as isize, |ptr| ptr.as_ptr() as isize)
}
