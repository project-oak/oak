//
// Copyright 2023 The Project Oak Authors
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

use alloc::boxed::Box;
use core::{
    ffi::c_void,
    marker::PhantomData,
    ops::{Index, IndexMut},
    pin::Pin,
    ptr::addr_of_mut,
};

use oak_core::sync::OnceCell;
use spinning_top::Spinlock;
use x86_64::{
    PhysAddr, VirtAddr, align_up,
    instructions::tlb::flush_all,
    structures::paging::{
        Page, PageSize, PageTable as BasePageTable, PageTableIndex, PhysFrame, Size2MiB, Size4KiB,
        page_table::{PageTableEntry as BasePageTableEntry, PageTableFlags},
    },
};

use crate::{BOOT_ALLOC, BootAllocator, Platform, hal::PageAssignment};

unsafe extern "C" {
    #[link_name = "stack_guard_start"]
    static STACK_GUARD_START: c_void;
}

/// The root page-map level 4 table coverting virtual memory ranges 0..128TiB
/// and (16EiB-128TiB)..16EiB.
#[unsafe(link_section = ".boot_data")]
pub static mut PML4: PageTable<page_table_level::PML4> = PageTable::new();
/// The page-directory pointer table covering virtual memory range 0..512GiB.
#[unsafe(link_section = ".boot_data")]
pub static mut PDPT: PageTable<page_table_level::PDPT> = PageTable::new();
/// The page directory covering virtual memory range 0..1GiB.
#[unsafe(link_section = ".boot_data")]
pub static mut PD_0: PageTable<page_table_level::PD> = PageTable::new();
/// The page directory covering virtual memory range 3..4GiB.
#[unsafe(link_section = ".boot_data")]
pub static mut PD_3: PageTable<page_table_level::PD> = PageTable::new();

/// Wrapper for the page table references so that we can access them via a mutex
/// rather than directly via unsafe code.
pub struct PageTableRefs {
    /// The root page-map level 4 table coverting virtual memory ranges
    /// 0..128TiB and (16EiB-128TiB)..16EiB.
    pub pml4: Pin<&'static mut PageTable<page_table_level::PML4>>,

    /// The page-directory pointer table covering virtual memory range
    /// 0..512GiB.
    pub pdpt: Pin<&'static mut PageTable<page_table_level::PDPT>>,

    /// The page directory covering virtual memory range 0..1GiB.
    pub pd_0: Pin<&'static mut PageTable<page_table_level::PD>>,

    /// The page directory covering virtual memory range 3..4GiB.
    pub pd_3: Pin<&'static mut PageTable<page_table_level::PD>>,

    /// The page table covering virtual memory range 0..2MiB where we want 4KiB
    /// pages.
    pub pt_0: Pin<Box<PageTable<page_table_level::PT>, &'static BootAllocator>>,
}

/// References to all the pages tables we care about.
pub static PAGE_TABLE_REFS: OnceCell<Spinlock<PageTableRefs>> = OnceCell::new();

pub mod page_table_level {
    use x86_64::structures::paging::{PageSize, PageTableFlags, Size1GiB, Size2MiB, Size4KiB};

    pub trait PageTableLevel {}

    /// Marker trait for page tables that may have nested page tables.
    pub trait Node: PageTableLevel {
        /// Type of the lower level of page tables in the hierarchy.
        type Nested: PageTableLevel;
    }

    /// Marker trait for page tables that can map memory.
    pub trait Leaf: PageTableLevel {
        /// Flags to be used (e.g. HUGE_PAGE for non-4K pages)
        const FLAGS: PageTableFlags;

        /// Size of the page.
        type Size: PageSize;
    }

    /// Page Map Level 4
    #[derive(Clone)]
    pub enum PML4 {}
    impl PageTableLevel for PML4 {}
    impl Node for PML4 {
        type Nested = PDPT;
    }

    /// Page Directory Pointer Table (Level 3)
    #[derive(Clone)]
    pub enum PDPT {}
    impl PageTableLevel for PDPT {}
    impl Node for PDPT {
        type Nested = PD;
    }
    impl Leaf for PDPT {
        const FLAGS: PageTableFlags = PageTableFlags::HUGE_PAGE;
        type Size = Size1GiB;
    }

    /// Page Directory (Level 2)
    #[derive(Clone)]
    pub enum PD {}
    impl PageTableLevel for PD {}
    impl Node for PD {
        type Nested = PT;
    }
    impl Leaf for PD {
        const FLAGS: PageTableFlags = PageTableFlags::HUGE_PAGE;
        type Size = Size2MiB;
    }

    /// Page Table (Level 1)
    #[derive(Clone)]
    pub enum PT {}
    impl PageTableLevel for PT {}
    impl Leaf for PT {
        const FLAGS: PageTableFlags = PageTableFlags::empty();
        type Size = Size4KiB;
    }
}
pub use page_table_level::{Leaf, PageTableLevel};

/// Thin wrapper around x86::PageTable that uses our PageTableEntry type.
#[repr(transparent)]
#[derive(Default)]
pub struct PageTable<PageTableLevel> {
    inner: BasePageTable,
    phantom: PhantomData<PageTableLevel>,
}

impl<L: PageTableLevel> PageTable<L> {
    pub const fn new() -> Self {
        Self { inner: BasePageTable::new(), phantom: PhantomData }
    }

    pub fn zero(&mut self) {
        self.inner.zero()
    }

    pub fn iter(&self) -> impl Iterator<Item = &PageTableEntry<L>> {
        self.inner.iter().map(|entry| entry.into())
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut PageTableEntry<L>> {
        self.inner.iter_mut().map(|entry| entry.into())
    }
}

impl<L: PageTableLevel> Index<usize> for PageTable<L> {
    type Output = PageTableEntry<L>;

    fn index(&self, index: usize) -> &Self::Output {
        self.inner.index(index).into()
    }
}

impl<L: PageTableLevel> Index<PageTableIndex> for PageTable<L> {
    type Output = PageTableEntry<L>;

    fn index(&self, index: PageTableIndex) -> &Self::Output {
        self.inner.index(index).into()
    }
}

impl<L: PageTableLevel> IndexMut<usize> for PageTable<L> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        self.inner.index_mut(index).into()
    }
}

impl<L: PageTableLevel> IndexMut<PageTableIndex> for PageTable<L> {
    fn index_mut(&mut self, index: PageTableIndex) -> &mut Self::Output {
        self.inner.index_mut(index).into()
    }
}

/// Thin wrapper around x86_64::PageTableEntry that forces use of PageAssignment
/// for addresses.
#[repr(transparent)]
#[derive(Clone)]
pub struct PageTableEntry<PageTableLevel> {
    inner: BasePageTableEntry,
    phantom: PhantomData<PageTableLevel>,
}

impl<L: page_table_level::PageTableLevel, Ln: page_table_level::PageTableLevel> PageTableEntry<L>
where
    L: page_table_level::Node<Nested = Ln>,
{
    /// Sets the entry to point to a lower level page table with the specified
    /// flags.
    ///
    /// Encryption bit is never set, as this is not required for neither SEV nor
    /// TDX.
    pub fn set_lower_level_table<P: Platform>(
        &mut self,
        pt: Pin<&PageTable<Ln>>,
        flags: PageTableFlags,
    ) {
        self.inner.set_addr(PhysAddr::new(pt.get_ref() as *const _ as u64), flags)
    }
}

impl<L: PageTableLevel + Leaf> PageTableEntry<L> {
    /// Map the entry to the specified address in memory with the specified
    /// flags and encryption state.
    ///
    /// You don't need to set the HUGE_PAGE flag; it will be added
    /// automatically.
    ///
    /// Don't use this to set up nested page tables!
    pub fn set_address<P: Platform>(
        &mut self,
        addr: PhysAddr,
        flags: PageTableFlags,
        state: PageAssignment,
    ) {
        let mut flags = flags | L::FLAGS;
        if P::is_memory_encryption_enabled() {
            flags.set_encrypted(match state {
                PageAssignment::Private => true,
                PageAssignment::Shared => false,
            });
        }
        self.inner.set_addr(addr, flags);
    }
}

impl<L: PageTableLevel> PageTableEntry<L> {
    /// Returns the physical address mapped by this entry. May be zero.
    pub fn address<P: Platform>(&self) -> PhysAddr {
        self.inner.addr()
    }

    /// Returns whether the entry is zero.
    pub const fn is_unused(&self) -> bool {
        self.inner.is_unused()
    }

    /// Sets the entry to zero.
    pub fn set_unused(&mut self) {
        self.inner.set_unused()
    }

    /// Returns the flags of this entry.
    pub fn flags(&self) -> PageTableFlags {
        self.inner.flags()
    }
}

impl<L: PageTableLevel> From<&BasePageTableEntry> for &PageTableEntry<L> {
    fn from(value: &BasePageTableEntry) -> Self {
        // Safety: our PageTableEntry is a transparent wrapper so the memory
        // layout is the same and does not impose any extra restrictions on
        // valid values.
        unsafe { &*(value as *const BasePageTableEntry as *const PageTableEntry<L>) }
    }
}

impl<L: PageTableLevel> From<&mut BasePageTableEntry> for &mut PageTableEntry<L> {
    fn from(value: &mut BasePageTableEntry) -> Self {
        // Safety: our PageTableEntry is a transparent wrapper so the memory
        // layout is the same and does not impose any extra restrictions on
        // valid values.
        unsafe { &mut *(value as *mut BasePageTableEntry as *mut PageTableEntry<L>) }
    }
}

/// Initialises the page table references.
pub fn init_page_table_refs<P: Platform>() {
    // Safety: accessing the mutable statics here is safe since we only do it
    // once and protect the mutable references with a mutex. This function can
    // only be called once, since updating `PAGE_TABLE_REFS` twice will panic.
    let pml4 = Pin::static_mut(unsafe { &mut *addr_of_mut!(PML4) });
    let pdpt = Pin::static_mut(unsafe { &mut *addr_of_mut!(PDPT) });
    let mut pd_0 = Pin::static_mut(unsafe { &mut *addr_of_mut!(PD_0) });
    let pd_3 = Pin::static_mut(unsafe { &mut *addr_of_mut!(PD_3) });

    // Set up a new page table that maps the first 2MiB as 4KiB pages (except
    // for the lower 4KiB), so that we can share individual 4KiB pages with the
    // hypervisor as needed. We are using an identity mapping between virtual
    // and physical addresses.
    let mut pt_0 = Pin::new(Box::new_in(PageTable::new(), &BOOT_ALLOC));
    // Index of the 4KiB stack guard page within the first 2MiB.
    let stack_guard_index =
        (core::ptr::addr_of!(STACK_GUARD_START) as u64 / Size4KiB::SIZE) as usize;
    // Let entry 1 map to 4KiB, entry 2 to 8KiB, ... , entry 511 to 2MiB-4KiB:
    // We leave [0,4K) unmapped to make sure null pointer dereferences crash
    // with a page fault, and the stack guard page unmapped to catch stack
    // overflows.
    pt_0.iter_mut().enumerate().skip(1).for_each(|(i, entry)| {
        if i == stack_guard_index {
            return;
        }
        entry.set_address::<P>(
            PhysAddr::new((i as u64) * Size4KiB::SIZE),
            PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::NO_EXECUTE,
            PageAssignment::Private,
        );
    });
    // Let the first entry of PD_0 point to pt_0:
    pd_0[0].set_lower_level_table::<P>(
        pt_0.as_ref(),
        PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::NO_EXECUTE,
    );

    let page_tables = PageTableRefs { pml4, pdpt, pd_0, pd_3, pt_0 };

    if PAGE_TABLE_REFS.set(Spinlock::new(page_tables)).is_err() {
        panic!("page table wrapper already initialized");
    }

    flush_all();
}

/// Identity maps the first 1GiB of memory using 2MiB hugepages, except for the
/// first 2MiB that was already mapped as 512 4KiB pages.
pub fn map_additional_memory<P: Platform>() {
    {
        let mut page_tables = PAGE_TABLE_REFS.get().expect("page tables not initiallized").lock();
        let pd = &mut page_tables.pd_0;
        pd.iter_mut().enumerate().skip(1).for_each(|(i, entry)| {
            entry.set_address::<P>(
                PhysAddr::new((i as u64) * Size2MiB::SIZE),
                PageTableFlags::PRESENT
                    | PageTableFlags::WRITABLE
                    | PageTableFlags::HUGE_PAGE
                    | PageTableFlags::NO_EXECUTE,
                PageAssignment::Private,
            );
        });
    }

    flush_all();
}

// Remaps the first 2MiB of memory, which was previously mapped as 512 4KiB
// pages, as a single 2MiB huge page again, and clears NO_EXECUTE on the first
// 2MiB page and the 2MiB pages covering the loaded kernel image.
pub fn remap_first_huge_page<P: Platform>(kernel_start: VirtAddr, kernel_size: usize) {
    {
        let mut page_tables = PAGE_TABLE_REFS.get().expect("page tables not initiallized").lock();
        let pd = &mut page_tables.pd_0;

        // Allow identity-mapped 2MiB huge pages for the first 2MiB of memory
        // again. We also clear NO_EXECUTE here because the Linux compressed
        // boot stub (startup_64) places and executes a 32-bit trampoline in low
        // memory (< 640 KiB) when transitioning between 4-level and 5-level
        // paging (LA57); see:
        // https://git.kernel.org/pub/scm/linux/kernel/git/stable/linux.git/tree/arch/x86/boot/compressed/pgtable_64.c?h=v6.12.110
        pd[0].set_address::<P>(
            PhysAddr::new(0x0),
            PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::HUGE_PAGE,
            PageAssignment::Private,
        );

        let start_index = (kernel_start.as_u64() / Size2MiB::SIZE) as usize;
        let end_addr =
            align_up(kernel_start.as_u64().saturating_add(kernel_size as u64), Size2MiB::SIZE);
        let end_index = (end_addr / Size2MiB::SIZE) as usize;
        for (i, entry) in pd.iter_mut().enumerate().take(end_index).skip(start_index.max(1)) {
            entry.set_address::<P>(
                PhysAddr::new((i as u64) * Size2MiB::SIZE),
                PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::HUGE_PAGE,
                PageAssignment::Private,
            );
        }
    }

    flush_all();
}

/// Shares a single 4KiB page with the hypervisor.
pub fn share_page<P: Platform>(page: Page<Size4KiB>) {
    let page_start = page.start_address().as_u64();
    // Only the first 2MiB is mapped as 4KiB pages, so make sure we fall in that
    // range.
    assert!((Size4KiB::SIZE..Size2MiB::SIZE).contains(&page_start));

    // We have to invalidate the page in the RMP before sharing it.
    P::invalidate_page(page);

    // In stage0 we use identity mapping, so the page's virtual start address
    // corresponds directly to a physical frame at the same address.
    let frame = PhysFrame::<Size4KiB>::from_start_address(PhysAddr::new(page_start)).unwrap();
    P::change_frame_state(frame, PageAssignment::Shared);

    // Remove the ENCRYPTED bit from the entry that maps the page.
    {
        let mut page_tables = crate::paging::PAGE_TABLE_REFS.get().unwrap().lock();
        let pt = &mut page_tables.pt_0;
        pt[page.p1_index()].set_address::<P>(
            PhysAddr::new(page_start),
            PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::NO_EXECUTE,
            PageAssignment::Shared,
        );
    }
    flush_all();
}

/// Stops sharing a single 4KiB page with the hypervisor when running with AMD
/// SEV-SNP enabled.
pub fn unshare_page<P: Platform>(page: Page<Size4KiB>) {
    let page_start = page.start_address().as_u64();
    // Only the first 2MiB is mapped as 4KiB pages, so make sure we fall in that
    // range.
    assert!((Size4KiB::SIZE..Size2MiB::SIZE).contains(&page_start));
    // In stage0 we use identity mapping, so the page's virtual start address
    // corresponds directly to a physical frame at the same address.
    let frame = PhysFrame::<Size4KiB>::from_start_address(PhysAddr::new(page_start)).unwrap();
    P::change_frame_state(frame, PageAssignment::Private);
    // Mark the page as encrypted.
    {
        let mut page_tables = crate::paging::PAGE_TABLE_REFS.get().unwrap().lock();
        let pt = &mut page_tables.pt_0;
        pt[page.p1_index()].set_address::<P>(
            PhysAddr::new(page_start),
            PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::NO_EXECUTE,
            PageAssignment::Private,
        );
    }
    flush_all();

    // We have to revalidate the page again after un-sharing it.
    P::revalidate_page(page);

    // Zero out the memory after we've marked it as private, as the contents are
    // untrusted.
    //
    // SAFETY: we know the pointer is valid as we've just modified the page
    // table pointing to that address, so the address is valid.
    unsafe {
        core::ptr::write_bytes(page.start_address().as_mut_ptr::<u8>(), 0, Size4KiB::SIZE as usize);
    }
}
