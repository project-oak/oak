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

//! Defines ACPI structures based on ACPI specification.
//! You can find this specification here:
//! https://uefi.org/htmlspecs/ACPI_Spec_6_4_html/05_ACPI_Software_Programming_Model/ACPI_Software_Programming_Model.html
//!
//! ACPI tables are located in the first 1KB of the EBDA (Extended Bios Data
//! Area) or in the BIOS read-only memory space between 0E0000h and 0FFFFFh. The
//! basic structure of ACPI tables is as follows:
//!
//! - RSDP (Root System Descriptor Pointer) is a structure (not a pointer)
//!   described in ACPI Spec section 5.2.5. Its location is hardcoded by the
//!   firmware, and it's in the first 1KB of the EBDA. In our case we provide
//!   the location using the linker section ".ebda.rsdp" (see layout.ld files).
//!   The RSDP contains optional pointers to an RSDT and an XSDT. Version 1 RSDP
//!   uses an RSDT while v2 may use an XSDT.
//!   - RSDT (Root System Description Table) - ACPI Spec section 5.2.7 contains
//!     a header (our type: `DescriptionHeader`) and a variable number of 4-byte
//!     pointers to the headers (also `DescriptionHeader`) of substructures
//!     described below.
//!   - XSDT (Extended System Description Table) - ACPI Spec section 5.2.8
//!     contains a header (also `DescriptionHeader`) and a variable number of
//!     8-byte pointers to the headers (also `DescriptionHeader`) of
//!     substructures described below.
//!
//!     - RSDT and XSDT entry pointers point to a number of possible
//!       substructures, each with a 4-byte signature, listed in tables 5.5 and
//!       5.6 of ACPI Spec.
//!     - One such substructure is a MADT (Multiple APIC Description Table),
//!       with signature "APIC", described in ACPI Spec section 5.2.12. A MADT
//!       (our type: `Madt`) contains a header (also a `DescriptionHeader`), a
//!       couple more fields, plus a variable number of variable length
//!       "Interrupt Controller Structures". These ICSs can't be represented in
//!       Rust, so they're parsed dynamically (remember that the initial content
//!       of ACPI tables is given to use by the VMM).
//!
//!       - In its "Interrupt Controller Structure" entries (our type:
//!         `ControllerHeader`), a MADT can contain multiple substructures, the
//!         type of each identified by a 1-byte integer (as opposed to a 4-byte
//!         signature)
//!       - We are only interested in a subset of such substructures, like
//!         LocalApic (type=0, section 5.2.12.2), LocalX2Apic(type=9, section
//!         5.2.12.12), and MultiprocessorWakeupStructure (type=0x10, section
//!         5.2.12.19). This last one is used to hand over APs to the OS.
//!
//! Collectively, these structures are referred to as "the ACPI tables".

mod fadt;
pub mod madt;
mod rsdp;
pub mod rsdt;
mod xsdt;

use alloc::vec::Vec;
use core::{default::Default, fmt::Display, ops::Range};

pub use fadt::Fadt;
pub use madt::Madt;
pub use rsdp::Rsdp;
pub use rsdt::Rsdt;
use x86_64::VirtAddr;
pub use xsdt::Xsdt;
use zerocopy::{Immutable, IntoBytes, KnownLayout, TryFromBytes};

type Result<T> = core::result::Result<T, &'static str>;

/// "Alphabet" to construct various ACPI table signatures.
#[allow(dead_code)]
pub mod signature {
    use zerocopy::{Immutable, IntoBytes, KnownLayout, TryFromBytes};

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum A {
        #[default]
        A = b'A',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum C {
        #[default]
        C = b'C',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum D {
        #[default]
        D = b'D',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum F {
        #[default]
        F = b'F',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum I {
        #[default]
        I = b'I',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum P {
        #[default]
        P = b'P',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum R {
        #[default]
        R = b'R',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum S {
        #[default]
        S = b'S',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum T {
        #[default]
        T = b'T',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum X {
        #[default]
        X = b'X',
    }

    #[derive(Copy, Clone, Debug, Default, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
    #[repr(u8)]
    pub enum Space {
        #[default]
        Space = b' ',
    }
}

/// Header common for all ACPI tables.
///
/// See Section 5.2.6, System Description Table Header, in the ACPI
/// specification for more details.
#[derive(Clone, Copy, Debug, Immutable, IntoBytes, KnownLayout, TryFromBytes)]
#[repr(C, packed)]
pub struct DescriptionHeader<S> {
    /// ASCII string representation of the table identifer.
    pub(super) signature: S,

    /// Length of the table, in bytes, including the header.
    length: u32,

    /// Revision of the struture corresponding to the signature field for this
    /// table.
    revision: u8,

    /// The entire table, including the checksum field, must add to zero to be
    /// considered valid.
    checksum: u8,

    /// OEM-supplied string that identifies the OEM.
    oem_id: [u8; 6],

    /// OEM-supplied string that the OEM uses to identify the particular data
    /// table.
    oem_table_id: [u8; 8],

    /// OEM-supplied revision number.
    oem_revision: u32,

    /// Vendor ID of utility that created the table, e.g. the ASL Compiler.
    creator_id: u32,

    /// Revision of the utility that created the table, e.g. revision of the ASL
    /// Compiler.
    creator_revision: u32,
}

impl<S> DescriptionHeader<S> {
    /// Returns the address range where this table is located.
    pub fn addr_range(&self) -> Range<usize> {
        let base = self as *const _ as usize;
        base..base + self.length as usize
    }
}

impl Display for DescriptionHeader<[u8; 4]> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_fmt(format_args!(
            "Entry {} ({:#x}-{:#x}): {:?}",
            // Per the ACPI spec, the signature is in ASCII, which is always
            // valid UTF-8.
            core::str::from_utf8(&self.signature)
                .expect("invalid ACPI table signature; not valid UTF-8"),
            self.addr_range().start,
            self.addr_range().end,
            self
        ))
    }
}

pub trait Checksum {
    fn checksum(&self) -> u8;
}

// If the data structure can be interpreted as bytes, we can provide a default
// implementation.
impl<T: IntoBytes + Immutable + ?Sized> Checksum for T {
    fn checksum(&self) -> u8 {
        self.as_bytes().iter().fold(0u8, |lhs, &rhs| lhs.wrapping_add(rhs))
    }
}

/// An ACPI System Description Table, as per Section 5.2 of the ACPI
/// specification.
pub trait AcpiTable: Checksum {
    /// Signature of the ACPI table. Must be four bytes.
    type Signature: Default;

    fn try_from_bytes(buf: &[u8]) -> Result<(&Self, &[u8])>;
    fn try_from_bytes_mut(buf: &mut [u8]) -> Result<(&mut Self, &mut [u8])>;

    fn header(&self) -> &DescriptionHeader<Self::Signature>;
    fn header_mut(&mut self) -> &mut DescriptionHeader<Self::Signature>;

    fn validate(&self) -> Result<()> {
        if self.checksum() != 0 {
            return Err("ACPI table checksum invalid");
        }

        if self.header().length != size_of_val(self) as u32 {
            return Err("ACPI table length invalid");
        }

        Ok(())
    }

    fn update_checksum(&mut self) {
        let checksum = self.header_mut().checksum.wrapping_sub(self.checksum());
        self.header_mut().checksum = checksum;
    }
}

/// A generic holder for ACPI tables and the byte where we expect to find them.
///
/// Instead of deferencing pointers, accessing ACPI tables can be done safely
/// through this struct as we check that any pointers are pointing to somewhere
/// in the buffers (and ensure there is no overlap between data structures), or
/// we fail.
pub struct AcpiTables<'a> {
    buffers: Vec<&'a mut [u8]>,

    pub rsdp: &'a mut dyn Rsdp,
    rsdt: Option<&'a mut Rsdt>,
    xsdt: Option<&'a mut Xsdt>,
}

impl<'a> AcpiTables<'a> {
    pub fn new(mut buffers: Vec<&'a mut [u8]>, rsdp_addr: VirtAddr) -> Result<Self> {
        let rsdp = buffers
            .extract_if(.., |s| VirtAddr::from_ptr(*s) == rsdp_addr)
            .next()
            .ok_or("RSDP not found")?;
        let rsdp = <dyn Rsdp>::try_from_bytes_mut(rsdp)?;

        Ok(Self { buffers, rsdp, rsdt: None, xsdt: None })
    }

    /// Returns a reference to the RSDT table, if it exists.
    pub fn rsdt(&mut self) -> Result<Option<&mut Rsdt>> {
        if self.rsdt.is_none() {
            let Some(rsdt_ptr) = self.rsdp.rsdt() else {
                return Ok(None);
            };
            let buf = self.find_buf(rsdt_ptr).ok_or("invalid RSDT pointer in RSDP")?;

            let (rsdt, suffix) = Rsdt::try_from_bytes_mut(buf)?;
            if !suffix.is_empty() {
                self.buffers.push(suffix);
            }
            self.rsdt = Some(rsdt)
        }

        Ok(self.rsdt.as_deref_mut())
    }

    /// Returns a reference to the XSDT table, if it exists.
    pub fn xsdt(&mut self) -> Result<Option<&mut Xsdt>> {
        if self.xsdt.is_none() {
            if self.rsdp.xsdt().is_none() {
                return Ok(None);
            }

            let xsdt_ptr = self.rsdp.xsdt().unwrap();
            let buf = self.find_buf(xsdt_ptr).ok_or("invalid XSDT pointer in RSDP")?;

            let (xsdt, suffix) = Xsdt::try_from_bytes_mut(buf)?;
            if !suffix.is_empty() {
                self.buffers.push(suffix);
            }
            self.xsdt = Some(xsdt)
        }

        Ok(self.xsdt.as_deref_mut())
    }

    pub fn try_find_table<T: AcpiTable + ?Sized>(&mut self) -> Result<Option<&T>> {
        let mut entries =
            if let Some(xsdt) = self.xsdt()? { xsdt.iter().collect() } else { Vec::new() };

        if entries.is_empty()
            && let Some(rsdt) = self.rsdt()?
        {
            entries.extend(rsdt.iter());
        }

        if entries.is_empty() {
            return Err("neither XSDT nor RSDT found");
        }

        for entry in entries {
            if let Some(table) = self.try_parse_table_at::<T>(entry) {
                return Ok(Some(table));
            }
        }

        Ok(None)
    }

    pub fn try_find_table_mut<T: AcpiTable + ?Sized>(&mut self) -> Result<Option<&mut T>> {
        let mut entries =
            if let Some(xsdt) = self.xsdt()? { xsdt.iter().collect() } else { Vec::new() };

        if entries.is_empty()
            && let Some(rsdt) = self.rsdt()?
        {
            entries.extend(rsdt.iter());
        }

        if entries.is_empty() {
            return Err("neither XSDT nor RSDT found");
        }

        let mut addr: Option<VirtAddr> = None;

        for entry in entries {
            if self.try_parse_table_at::<T>(entry).is_some() {
                addr = Some(entry);
                break;
            }
        }

        Ok(addr.and_then(|addr| self.try_parse_table_at_mut::<T>(addr)))
    }

    pub fn try_parse_table_at_mut<T: AcpiTable + ?Sized>(
        &mut self,
        addr: VirtAddr,
    ) -> Option<&mut T> {
        for buffer in &mut self.buffers {
            if VirtAddr::from_ptr(*buffer) <= addr
                && VirtAddr::from_ptr(*buffer) + (buffer.len() as u64) > addr
            {
                let start = addr.as_u64() as usize - (buffer.as_ptr() as usize);
                let buffer = &mut buffer[start..];
                let (table, _) = T::try_from_bytes_mut(buffer).ok()?;
                return Some(table);
            }
        }

        None
    }

    pub fn try_parse_table_at<T: AcpiTable + ?Sized>(&self, addr: VirtAddr) -> Option<&T> {
        for buffer in &self.buffers {
            if VirtAddr::from_ptr(*buffer) <= addr
                && VirtAddr::from_ptr(*buffer) + (buffer.len() as u64) > addr
            {
                let buffer = &buffer[addr.as_u64() as usize - (buffer.as_ptr() as usize)..];
                let (table, _) = T::try_from_bytes(buffer).ok()?;
                return Some(table);
            }
        }

        None
    }

    pub fn try_parse_header_at<S: TryFromBytes + Immutable>(
        &self,
        addr: VirtAddr,
    ) -> Option<&DescriptionHeader<S>> {
        for buffer in &self.buffers {
            if VirtAddr::from_ptr(*buffer) <= addr
                && VirtAddr::from_ptr(*buffer) + (buffer.len() as u64) > addr
            {
                let buffer = &buffer[addr.as_u64() as usize - (buffer.as_ptr() as usize)..];
                let (header, _) = DescriptionHeader::<S>::try_ref_from_prefix(buffer).ok()?;
                return Some(header);
            }
        }

        None
    }

    /// Tries to find a buffer that contains the address in the buffers list.
    ///
    /// You can think of the matcher buffer being "prefix-struct-suffix", where
    /// prefix is any number of bytes before the `addr` (may be zero), struct is
    /// the arbitrary number of bytes needed to parse a data structure, and
    /// suffix are the bytes left over (if any).
    ///
    /// This function pushes the prefix bytes (if any) back to the buffers list;
    /// as we don't know what the size of the struct is, the caller needs to
    /// push the suffix bytes (if any) back onto the buffers list.
    fn find_buf(&mut self, addr: VirtAddr) -> Option<&'a mut [u8]> {
        let buf = self
            .buffers
            .extract_if(.., |s| {
                VirtAddr::from_ptr(*s) <= addr && VirtAddr::from_ptr(*s) + (s.len() as u64) > addr
            })
            .next()?;
        let (prefix, buf) =
            buf.split_at_mut_checked(addr.as_u64() as usize - (buf.as_ptr() as usize))?;
        if !prefix.is_empty() {
            self.buffers.push(prefix);
        }
        Some(buf)
    }

    /// Adds a new buffer that may contains an ACPI table.
    ///
    /// This needs to be called whenever an ACPI table is allocated outside the
    /// existing buffers.
    pub fn add_buffer(&mut self, buf: &'a mut [u8]) {
        self.buffers.push(buf);
    }

    /// Replace old_addr with new_addr in the XSDT/ RSDT tables.
    pub fn replace_table_ref(&mut self, old_addr: VirtAddr, new_addr: VirtAddr) -> Result<()> {
        if let Some(xsdt) = self.xsdt()? {
            for entry in xsdt.iter_mut() {
                let entry_addr: VirtAddr = entry.into();
                if entry_addr == old_addr {
                    *entry = new_addr.into();
                }
            }
            xsdt.update_checksum();
        }

        if let Some(rsdt) = self.rsdt()? {
            for entry in rsdt.iter_mut() {
                let entry_addr: VirtAddr = entry.into();
                if entry_addr == old_addr {
                    *entry = new_addr.try_into()?;
                }
            }
            rsdt.update_checksum();
        }

        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;
    use libc;

    use super::*;
    use crate::acpi::tables::rsdp::Rsdp2;

    #[test]
    pub fn test_rsdt() {
        let mut rsdt = Rsdt::new_with_size(1);
        rsdt[0] = 0x12345678.into();
        rsdt.update_checksum();
        let rsdt = rsdt.as_bytes().to_vec();

        // This bypasses the normal allocation methods completely as we need to
        // guarantee that the RSDT lands somewhere in the 32-bit address space.
        // This can't be guaranteed using the normal Rust mechanics, so we need
        // to use the underlying libc code to mmap us a chunk of memory with a
        // 32-bit pointer.
        let rsdt = {
            // Safety: mmap allocates us a new chunk of anonymous memory that
            // was previously unused.
            let raw_ptr = unsafe {
                libc::mmap(
                    std::ptr::null_mut(),
                    rsdt.len(),
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_SHARED | libc::MAP_ANONYMOUS | libc::MAP_32BIT,
                    0,
                    0,
                )
            };
            assert!(!raw_ptr.is_null());
            // Safety: the mmap allocation succeeded, and the length is at least
            // `rsdt.len()`.
            let slice = unsafe { std::slice::from_raw_parts_mut(raw_ptr as *mut u8, rsdt.len()) };
            slice.copy_from_slice(&rsdt);
            slice
        };

        let rsdp = Rsdp2::new(VirtAddr::from_ptr(rsdt)).unwrap().as_bytes().to_vec().leak();

        let rsdp_addr = VirtAddr::from_ptr(rsdp);
        let mut tables = AcpiTables::new(vec![rsdt, rsdp], rsdp_addr).unwrap();

        let test_rsdt = tables.rsdt().unwrap().unwrap();

        assert_that!(
            test_rsdt.iter().collect::<Vec<VirtAddr>>(),
            unordered_elements_are!(eq(&VirtAddr::new(0x12345678)))
        );

        // Note: we leak the `rsdt` here, but it should be okay as this is just
        // a test.
    }

    #[gtest]
    pub fn test_xsdt_only_rsdp_rsdt_none_and_replace_table_ref() {
        let mut xsdt = Vec::from(
            b"XSDT\x2c\x00\x00\x00\x01\x00OEMOEMAAAAAAAABBBBCCCCDDDD\x78\x56\x34\x12\x00\x00\x00\x00",
        );
        let checksum = 0u8.wrapping_sub(xsdt.iter().fold(0u8, |acc, &b| acc.wrapping_add(b)));
        xsdt[9] = checksum;

        let xsdt = xsdt.leak();
        let rsdp = Rsdp2::new_xsdt(VirtAddr::from_ptr(xsdt)).as_bytes().to_vec().leak();
        let rsdp_addr = VirtAddr::from_ptr(rsdp);

        let mut tables = AcpiTables::new(vec![xsdt, rsdp], rsdp_addr).unwrap();
        expect_that!(tables.rsdt(), ok(none()));

        let old_addr = VirtAddr::new(0x1234_5678);
        let new_addr = VirtAddr::new(0x8765_4321);
        expect_that!(tables.replace_table_ref(old_addr, new_addr), ok(()));

        let test_xsdt = tables.xsdt().unwrap().unwrap();
        expect_that!(test_xsdt.validate(), ok(()));
        expect_that!(test_xsdt.iter().collect::<Vec<VirtAddr>>(), elements_are![eq(&new_addr)]);
    }
}
