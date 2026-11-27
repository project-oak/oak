//
// Copyright 2026 The Project Oak Authors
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

#![cfg_attr(not(test), no_std)]

use core::arch::x86_64::CpuidResult;

use x86_64::{
    PhysAddr,
    instructions::port::Port as X86Port,
    structures::{
        paging::{Page, PhysFrame, Size4KiB},
        port::{PortRead, PortWrite},
    },
};

/// Factory for instantiating IO port readers and writers.
pub trait IoPortFactory<'a, T, R: PortReader<T> + 'a, W: PortWriter<T> + 'a> {
    /// Creates a new IO port reader instance.
    fn new_reader(&self, port: u16) -> R;
    /// Creates a new IO port writer instance.
    fn new_writer(&self, port: u16) -> W;
}

/// Reader that can be used to read values from a port.
pub trait PortReader<T> {
    /// Tries to read from the port.
    ///
    /// # Safety
    ///
    /// This function is unsafe because port access could have unsafe
    /// side-effects.
    unsafe fn try_read(&mut self) -> Result<T, &'static str>;
}

/// Writer that can be used to write values to a port.
pub trait PortWriter<T> {
    /// Tries to write a value to the port.
    ///
    /// # Safety
    ///
    /// This function is unsafe because port access could have unsafe
    /// side-effects.
    unsafe fn try_write(&mut self, value: T) -> Result<(), &'static str>;
}

impl<T> PortReader<T> for X86Port<T>
where
    T: PortRead,
{
    unsafe fn try_read(&mut self) -> Result<T, &'static str> {
        Ok(unsafe { self.read() })
    }
}

impl<T> PortWriter<T> for X86Port<T>
where
    T: PortWrite,
{
    unsafe fn try_write(&mut self, value: T) -> Result<(), &'static str> {
        unsafe { self.write(value) };
        Ok(())
    }
}

/// Abstraction around MMIO (memory-mapped I/O) read/write access.
///
/// Normally you can just access the memory directly via
/// `read_volatile`/`write_volatile`, but for SEV-ES and above we need to go via
/// the GHCB to do MMIO.
pub trait Mmio {
    /// Reads an u32 from the MMIO memory region.
    ///
    /// The offset is the number of u32-s (not byte offsets); that is, to read
    /// bytes at [base_address+4, base_address+8) the offset needs to be 1.
    ///
    /// Panics if the read would go outside the memory range.
    fn read_u32(&self, offset: usize) -> u32;

    /// Write an u32 from the MMIO memory region.
    ///
    /// The offset is the number of u32-s (not byte offsets); that is, to read
    /// bytes at [base_address+4, base_address+8) the offset needs to be 1.
    ///
    /// Panics if the read would go outside the memory range.
    ///
    /// # Safety
    ///
    /// The caller needs to guarantee that the value is valid for the register
    /// it is written to.
    unsafe fn write_u32(&mut self, offset: usize, value: u32);

    /// Gets the size in bytes of the MMIO memory region.
    fn region_size(&self) -> usize;
}

/// Architectural maximum physical address width in bits on x86_64.
///
/// See AMD64 Architecture Programmer's Manual Vol. 2, Section 5.1.
pub const MAX_PHYS_ADDR_BITS: u8 = 52;

/// Exclusive upper bound of the x86_64 architectural physical address space.
pub const MAX_PHYS_ADDR: u64 = 1u64 << MAX_PHYS_ADDR_BITS;

/// Extracts the guest physical address width (in bits, capped to
/// [`MAX_PHYS_ADDR_BITS`]) from CPUID leaf `0x8000_0008` ("Long Mode Address
/// Size Identifiers").
///
/// See AMD64 Architecture Programmer's Manual Vol. 3, `CPUID Fn8000_0008_EAX`.
pub fn cpuid_guest_phys_addr_size(cpuid: CpuidResult) -> u8 {
    // EDK2 treads carefully here as sometimes QEMU can report more physical
    // bits than the CPU actually supports. We'll just assume these are correct
    // and the CPUs *have* at least 40 physical address bits. We don't need to
    // support particularly old machines, after all.

    // First, see if GuestPhysAddrSize is set (bits 23:16).
    let guest_bits = ((cpuid.eax >> 16) & 0xFF) as u8;
    let phys_bits = if guest_bits == 0 {
        // Not specified; fall back to PhysAddrSize (bits 7:0).
        (cpuid.eax & 0xFF) as u8
    } else {
        guest_bits
    };
    phys_bits.min(MAX_PHYS_ADDR_BITS)
}

/// Whether a memory page is private to the guest or shared with the hypervisor.
#[derive(Copy, Clone, Debug)]
pub enum PageAssignment {
    /// A memory page that is shared with the hypervisor. The page content will
    /// be unencrypted and will not be integrity protected.
    Shared,
    /// A memory page that is private to the guest. The page content will be
    /// encrypted and integrity protected if the platform supports it.
    Private,
}

pub trait Platform: MsrAccess {
    type Mmio: Mmio;

    /// Performs the CPUID instruction.
    fn cpuid(leaf: u32) -> CpuidResult;

    /// # Safety
    //
    //   - base_address is aligned to u32
    //   - we've checked it's within the page size
    //   - we were promised that he memory is valid
    unsafe fn mmio(base_address: PhysAddr, size: usize) -> Self::Mmio;

    fn port_factory() -> PortFactory;

    /// Platform-specific early initialization.
    ///
    /// This sets up the bare minimum to be able to set up logging; for example,
    /// under SEV-ES and above, we set up the GHCB here, but nothing more.
    ///
    /// This gets executed very early and comes with many restrictions:
    ///   - You do not have access to logging.
    ///   - You do not have access to the heap allocator.
    fn early_initialize_platform();

    /// Ask for the page state to be changed by the hypervisor.
    fn change_frame_state(frame: PhysFrame<Size4KiB>, state: PageAssignment);

    /// Invalidate one page of memory.
    ///
    /// This operation is required for SEV-SNP before going from a PRIVATE state
    /// to a SHARED state. For TDX, this is a no-op as memory sharing is handled
    /// entirely via the MapGPA hypercall.
    fn invalidate_page(page: Page<Size4KiB>);

    /// Validate one page of memory.
    ///
    /// This operation is required for SEV after going from a SHARED state to a
    /// PRIVATE state.
    fn revalidate_page(page: Page<Size4KiB>);

    /// Write Back and Invalidate Cache
    ///
    /// Writes back all modified cache lines in the processor’s internal cache
    /// to main memory and invalidates (flushes) the internal caches.
    fn wbvind();

    /// Returns the number of bits usable for guest-private physical memory
    /// addresses (capped at 52 bits and excluding any memory-encryption C-bit
    /// or TDX shared bit).
    ///
    /// This is dependent on both the (real physical) CPU on the machine and the
    /// VMM, and on confidential platforms must be called after
    /// `early_initialize_platform`.
    fn guest_phys_addr_size() -> u8 {
        cpuid_guest_phys_addr_size(Self::cpuid(0x8000_0008))
    }

    /// Initializes memory encryption if supported and enabled by the platform.
    /// Returns whether memory encryption was enabled.
    fn init_memory_encryption() -> bool;

    /// Whether memory encryption is enabled.
    fn is_memory_encryption_enabled() -> bool;
}

/// Abstraction around MSR (model-specific register) read/write access.
pub trait MsrAccess {
    /// Read the MSR.
    ///
    /// ## Safety
    ///
    /// The caller must guarantee that the MSR is valid.
    unsafe fn read_msr(msr: u32) -> u64;

    /// Write the MSR.
    ///
    /// ## Safety
    ///
    /// The caller must guarantee that the MSR is valid.
    unsafe fn write_msr(msr: u32, value: u64);
}

/// Wrapper that can access a MSR either directly or through the GHCB, depending
/// on the environment.
pub struct Msr {
    msr_id: u32,
}

impl Msr {
    pub const fn new(reg: u32) -> Self {
        Self { msr_id: reg }
    }

    /// Read the MSR.
    ///
    /// ## Safety
    ///
    /// The caller must guarantee that the MSR is valid.
    pub unsafe fn read<A: MsrAccess>(&self) -> u64 {
        unsafe { A::read_msr(self.msr_id) }
    }

    /// Write the MSR.
    ///
    /// ## Safety
    ///
    /// The caller must guarantee that the MSR is valid.
    pub unsafe fn write<A: MsrAccess>(&mut self, val: u64) {
        unsafe { A::write_msr(self.msr_id, val) };
    }
}

/// Holder for port-based IO functions.
///
/// This is not a trait on purpose: `PortFactory` gets stored in a static, so it
/// needs to be Sized.
#[derive(Clone)]
pub struct PortFactory {
    /// # Safety
    ///
    /// The caller must ensure that side effects caused by reading from this
    /// port does not violate memory safety assumptions.
    pub read_u8: unsafe fn(u16) -> Result<u8, &'static str>,
    /// # Safety
    ///
    /// The caller must ensure that side effects caused by reading from this
    /// port does not violate memory safety assumptions.
    pub read_u16: unsafe fn(u16) -> Result<u16, &'static str>,
    /// # Safety
    ///
    /// The caller must ensure that side effects caused by reading from this
    /// port does not violate memory safety assumptions.
    pub read_u32: unsafe fn(u16) -> Result<u32, &'static str>,
    /// # Safety
    ///
    /// The caller must ensure that side effects caused by writing to this
    /// port does not violate memory safety assumptions.
    pub write_u8: unsafe fn(u16, u8) -> Result<(), &'static str>,
    /// # Safety
    ///
    /// The caller must ensure that side effects caused by writing to this
    /// port does not violate memory safety assumptions.
    pub write_u16: unsafe fn(u16, u16) -> Result<(), &'static str>,
    /// # Safety
    ///
    /// The caller must ensure that side effects caused by writing to this
    /// port does not violate memory safety assumptions.
    pub write_u32: unsafe fn(u16, u32) -> Result<(), &'static str>,
}

impl IoPortFactory<'_, u8, Port<u8>, Port<u8>> for PortFactory {
    fn new_reader(&self, port: u16) -> Port<u8> {
        Port::new(port, self.read_u8, self.write_u8)
    }

    fn new_writer(&self, port: u16) -> Port<u8> {
        Port::new(port, self.read_u8, self.write_u8)
    }
}

impl IoPortFactory<'_, u16, Port<u16>, Port<u16>> for PortFactory {
    fn new_reader(&self, port: u16) -> Port<u16> {
        Port::new(port, self.read_u16, self.write_u16)
    }

    fn new_writer(&self, port: u16) -> Port<u16> {
        Port::new(port, self.read_u16, self.write_u16)
    }
}

impl IoPortFactory<'_, u32, Port<u32>, Port<u32>> for PortFactory {
    fn new_reader(&self, port: u16) -> Port<u32> {
        Port::new(port, self.read_u32, self.write_u32)
    }

    fn new_writer(&self, port: u16) -> Port<u32> {
        Port::new(port, self.read_u32, self.write_u32)
    }
}

pub struct Port<T: PortRead + PortWrite> {
    port: u16,
    read: unsafe fn(u16) -> Result<T, &'static str>,
    write: unsafe fn(u16, T) -> Result<(), &'static str>,
}

impl<T: PortRead + PortWrite> Port<T> {
    fn new(
        port: u16,
        read: unsafe fn(u16) -> Result<T, &'static str>,
        write: unsafe fn(u16, T) -> Result<(), &'static str>,
    ) -> Self {
        Self { port, read, write }
    }
}

impl<T: PortRead + PortWrite> PortReader<T> for Port<T> {
    unsafe fn try_read(&mut self) -> Result<T, &'static str> {
        unsafe { (self.read)(self.port) }
    }
}

impl<T: PortRead + PortWrite> PortWriter<T> for Port<T> {
    unsafe fn try_write(&mut self, value: T) -> Result<(), &'static str> {
        unsafe { (self.write)(self.port, value) }
    }
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;

    use super::*;

    fn cpuid_eax(eax: u32) -> CpuidResult {
        CpuidResult { eax, ebx: 0, ecx: 0, edx: 0 }
    }

    #[googletest::test]
    fn cpuid_guest_phys_addr_size_prefers_guest_bits_and_caps_at_52() {
        // GuestPhysAddrSize = 0 falls back to PhysAddrSize (bits 7:0).
        expect_that!(cpuid_guest_phys_addr_size(cpuid_eax(46)), eq(46));
        // Non-zero GuestPhysAddrSize (bits 23:16) takes precedence over
        // PhysAddrSize.
        expect_that!(cpuid_guest_phys_addr_size(cpuid_eax((48 << 16) | 52)), eq(48));
        // Values above the x86_64 52-bit architectural maximum are clamped.
        expect_that!(cpuid_guest_phys_addr_size(cpuid_eax(60)), eq(52));
        expect_that!(cpuid_guest_phys_addr_size(cpuid_eax((60 << 16) | 48)), eq(52));
    }
}
