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
    cell::UnsafeCell,
    ffi::c_void,
    marker::{PhantomData, PhantomPinned},
    ops::Index,
    pin::Pin,
    ptr::addr_of,
};

use oak_core::sync::OnceCell;
use spinning_top::Spinlock;
use x86_64::{
    PhysAddr, VirtAddr, align_up,
    instructions::tlb::flush_all,
    structures::paging::{
        Page, PageSize, PageTableIndex, PhysFrame, Size2MiB, Size4KiB,
        page_table::{PageTableEntry as BasePageTableEntry, PageTableFlags},
    },
};

use crate::{BOOT_ALLOC, Platform, hal::PageAssignment};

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
    pml4: Pin<&'static PageTable<page_table_level::PML4>>,

    /// The page-directory pointer table covering virtual memory range
    /// 0..512GiB.
    pdpt: Pin<&'static PageTable<page_table_level::PDPT>>,

    /// The page directory covering virtual memory range 0..1GiB.
    pd_0: Pin<&'static PageTable<page_table_level::PD>>,

    /// The page directory covering virtual memory range 3..4GiB.
    pd_3: Pin<&'static PageTable<page_table_level::PD>>,

    /// The page table covering virtual memory range 0..2MiB where we want 4KiB
    /// pages.
    pt_0: Pin<&'static PageTable<page_table_level::PT>>,
}

// SAFETY: `PageTableRefs` is only constructed once in `init_page_table_refs`
// with exclusive Rust ownership of `PML4`, `PDPT`, `PD_0`, `PD_3`, and the
// leaked `pt_0` allocation, and `PageTable<L>` is `Send`. Because all fields
// are private and getters tie the returned `Pin<&PageTable<L>>` lifetime to
// `&self`, references cannot escape the surrounding `Spinlock`.
unsafe impl Send for PageTableRefs {}

impl PageTableRefs {
    pub fn pml4(&self) -> Pin<&PageTable<page_table_level::PML4>> {
        self.pml4.as_ref()
    }

    pub fn pdpt(&self) -> Pin<&PageTable<page_table_level::PDPT>> {
        self.pdpt.as_ref()
    }

    pub fn pd_0(&self) -> Pin<&PageTable<page_table_level::PD>> {
        self.pd_0.as_ref()
    }

    pub fn pd_3(&self) -> Pin<&PageTable<page_table_level::PD>> {
        self.pd_3.as_ref()
    }

    pub fn pt_0(&self) -> Pin<&PageTable<page_table_level::PT>> {
        self.pt_0.as_ref()
    }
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

const ENTRY_COUNT: usize = 512;

/// Hardware-aliased x86-64 page table.
///
/// Entries are backed by `UnsafeCell` and accessed via volatile operations so
/// active page tables mounted in `CR3` are never aliased through `&mut`
/// (`noalias`). `PhantomPinned` makes the table `!Unpin` so `Pin` enforces
/// address stability and its drop guarantee.
#[repr(C, align(4096))]
pub struct PageTable<PageTableLevel> {
    entries: [PageTableEntry<PageTableLevel>; ENTRY_COUNT],
    _pinned: PhantomPinned,
}

static_assertions::assert_eq_size!(PageTable<page_table_level::PT>, [u8; Size4KiB::SIZE as usize]);
static_assertions::const_assert_eq!(
    core::mem::align_of::<PageTable<page_table_level::PT>>(),
    Size4KiB::SIZE as usize,
);

impl<L: PageTableLevel> PageTable<L> {
    pub const fn new() -> Self {
        Self { entries: [const { PageTableEntry::new() }; ENTRY_COUNT], _pinned: PhantomPinned }
    }

    pub fn zero(&self) {
        for entry in self.iter() {
            entry.set_unused();
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &PageTableEntry<L>> {
        self.entries.iter()
    }
}

impl<L: PageTableLevel> Default for PageTable<L> {
    fn default() -> Self {
        Self::new()
    }
}

impl<L: PageTableLevel> Index<usize> for PageTable<L> {
    type Output = PageTableEntry<L>;

    fn index(&self, index: usize) -> &Self::Output {
        &self.entries[index]
    }
}

impl<L: PageTableLevel> Index<PageTableIndex> for PageTable<L> {
    type Output = PageTableEntry<L>;

    fn index(&self, index: PageTableIndex) -> &Self::Output {
        &self.entries[usize::from(index)]
    }
}

/// Thin wrapper around x86_64::PageTableEntry that forces use of PageAssignment
/// for addresses and uses volatile accesses through `UnsafeCell` to avoid
/// `&mut` aliasing with hardware page-table walks.
#[repr(transparent)]
pub struct PageTableEntry<PageTableLevel> {
    inner: UnsafeCell<BasePageTableEntry>,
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
    ///
    /// # Safety
    ///
    /// `pt` must be identity-mapped (virtual address equals physical address)
    /// and must remain alive at its pinned address until this entry is cleared
    /// and the TLB is flushed.
    pub unsafe fn set_lower_level_table<P: Platform>(
        &self,
        pt: Pin<&PageTable<Ln>>,
        flags: PageTableFlags,
    ) {
        let mut entry = BasePageTableEntry::new();
        entry.set_addr(PhysAddr::new(pt.get_ref() as *const _ as u64), flags);
        self.write(entry);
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
        &self,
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
        let mut entry = BasePageTableEntry::new();
        entry.set_addr(addr, flags);
        self.write(entry);
    }
}

/// Opaque snapshot of a level-1 (`PT`) page table entry that can be saved and
/// later restored.
///
/// Restricted to `PT` (leaf-only) entries so callers cannot bypass
/// `set_lower_level_table` or re-install stale lower-level page-table pointers
/// in `PML4`, `PDPT`, or `PD` entries.
pub struct SavedPageTableEntry(BasePageTableEntry);

impl PageTableEntry<page_table_level::PT> {
    /// Saves the current `PT` entry so it can be restored later via
    /// [`Self::restore`].
    pub fn save(&self) -> SavedPageTableEntry {
        SavedPageTableEntry(self.read())
    }

    /// Restores a previously saved `PT` entry.
    pub fn restore(&self, entry: &SavedPageTableEntry) {
        self.write(entry.0.clone());
    }
}

impl<L: PageTableLevel> PageTableEntry<L> {
    pub const fn new() -> Self {
        Self { inner: UnsafeCell::new(BasePageTableEntry::new()), phantom: PhantomData }
    }

    /// Reads the live page table entry with a volatile load.
    fn read(&self) -> BasePageTableEntry {
        // SAFETY: `self.inner.get()` is valid, 8-byte aligned, and points to an
        // initialized `BasePageTableEntry` (`#[repr(transparent)]` over `u64`).
        // A volatile load avoids creating a Rust reference to hardware-aliased
        // memory while the CPU page-table walker may update ACCESSED/DIRTY
        // bits.
        unsafe { self.inner.get().read_volatile() }
    }

    /// Writes the live page table entry with a volatile store.
    fn write(&self, entry: BasePageTableEntry) {
        // SAFETY: `self.inner.get()` is valid and 8-byte aligned. A volatile
        // store through `UnsafeCell` avoids `&mut` (`noalias`) and prevents
        // dead-store elimination or reordering before TLB flushes or
        // `PVALIDATE`.
        unsafe { self.inner.get().write_volatile(entry) }
    }

    /// Returns the physical address mapped by this entry. May be zero.
    pub fn address<P: Platform>(&self) -> PhysAddr {
        self.read().addr()
    }

    /// Returns whether the entry is zero.
    pub fn is_unused(&self) -> bool {
        self.read().is_unused()
    }

    /// Sets the entry to zero.
    pub fn set_unused(&self) {
        self.write(BasePageTableEntry::new());
    }

    /// Returns the flags of this entry.
    pub fn flags(&self) -> PageTableFlags {
        self.read().flags()
    }
}

impl<L: PageTableLevel> Default for PageTableEntry<L> {
    fn default() -> Self {
        Self::new()
    }
}

/// Initialises the page table references.
pub fn init_page_table_refs<P: Platform>() {
    // SAFETY: `init_page_table_refs` can only succeed once (updating
    // `PAGE_TABLE_REFS` twice panics), giving `PageTableRefs` exclusive Rust
    // access to the boot statics behind its mutex. Creating shared references
    // (`&PageTable`, never `&mut`) avoids `noalias` against hardware page-table
    // walks because entries use `UnsafeCell`.
    let pml4 = Pin::static_ref(unsafe { &*addr_of!(PML4) });
    let pdpt = Pin::static_ref(unsafe { &*addr_of!(PDPT) });
    let pd_0 = Pin::static_ref(unsafe { &*addr_of!(PD_0) });
    let pd_3 = Pin::static_ref(unsafe { &*addr_of!(PD_3) });

    // Set up a new page table that maps the first 2MiB as 4KiB pages (except
    // for the lower 4KiB), so that we can share individual 4KiB pages with the
    // hypervisor as needed. We are using an identity mapping between virtual
    // and physical addresses. Leak immediately into a pinned `'static` shared
    // reference so no `Box` (`Unique`/`noalias`) exists once `PD_0[0]`
    // references `pt_0`.
    let pt_0 = Pin::static_ref(Box::leak(Box::new_in(PageTable::new(), &BOOT_ALLOC)));
    let page_tables = PageTableRefs { pml4, pdpt, pd_0, pd_3, pt_0 };
    // Index of the 4KiB stack guard page within the first 2MiB.
    let stack_guard_index =
        (core::ptr::addr_of!(STACK_GUARD_START) as u64 / Size4KiB::SIZE) as usize;
    // Let entry 1 map to 4KiB, entry 2 to 8KiB, ... , entry 511 to 2MiB-4KiB:
    // We leave [0,4K) unmapped to make sure null pointer dereferences crash
    // with a page fault, and the stack guard page unmapped to catch stack
    // overflows.
    page_tables.pt_0().iter().enumerate().skip(1).for_each(|(i, entry)| {
        if i == stack_guard_index {
            return;
        }
        entry.set_address::<P>(
            PhysAddr::new((i as u64) * Size4KiB::SIZE),
            PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::NO_EXECUTE,
            PageAssignment::Private,
        );
    });

    // Let the first entry of PD_0 point to pt_0.
    // SAFETY: `pt_0` is leaked in identity-mapped `BOOT_ALLOC` memory and is
    // never moved or deallocated.
    unsafe {
        page_tables.pd_0()[0].set_lower_level_table::<P>(
            page_tables.pt_0(),
            PageTableFlags::PRESENT | PageTableFlags::WRITABLE | PageTableFlags::NO_EXECUTE,
        );
    }

    if PAGE_TABLE_REFS.set(Spinlock::new(page_tables)).is_err() {
        panic!("page table wrapper already initialized");
    }

    flush_all();
}

/// Identity maps the first 1GiB of memory using 2MiB hugepages, except for the
/// first 2MiB that was already mapped as 512 4KiB pages.
pub fn map_additional_memory<P: Platform>() {
    {
        let page_tables = PAGE_TABLE_REFS.get().expect("page tables not initiallized").lock();
        let pd = page_tables.pd_0();
        pd.iter().enumerate().skip(1).for_each(|(i, entry)| {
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
        let page_tables = PAGE_TABLE_REFS.get().expect("page tables not initiallized").lock();
        let pd = page_tables.pd_0();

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
        for (i, entry) in pd.iter().enumerate().take(end_index).skip(start_index.max(1)) {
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
        let page_tables = crate::paging::PAGE_TABLE_REFS.get().unwrap().lock();
        let pt = page_tables.pt_0();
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
        let page_tables = crate::paging::PAGE_TABLE_REFS.get().unwrap().lock();
        let pt = page_tables.pt_0();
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
