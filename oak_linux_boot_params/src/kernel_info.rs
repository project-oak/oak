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

//! Read-only Linux x86 `kernel_info` structures (`Boot Protocol` 2.15+).
//!
//! Specification:
//! - Linux x86 Boot Protocol: <https://docs.kernel.org/arch/x86/boot.html#the-kernel-info>

use core::mem::size_of;

use zerocopy::{
    FromBytes, Immutable, IntoBytes, KnownLayout, TryFromBytes, Unaligned, little_endian::U32,
};

/// Minimum Linux x86 boot protocol version that defines
/// [`crate::SetupHeader::kernel_info_offset`].
///
/// See <https://docs.kernel.org/arch/x86/boot.html#the-kernel-info>.
pub const KERNEL_INFO_PROTOCOL_VERSION: u16 = 0x020f;

mod magic {
    use zerocopy::{Immutable, IntoBytes, KnownLayout, TryFromBytes, Unaligned};

    #[derive(
        Copy,
        Clone,
        Debug,
        Default,
        PartialEq,
        Eq,
        Immutable,
        IntoBytes,
        KnownLayout,
        TryFromBytes,
        Unaligned,
    )]
    #[repr(u8)]
    pub enum L {
        #[default]
        L = b'L',
    }

    #[derive(
        Copy,
        Clone,
        Debug,
        Default,
        PartialEq,
        Eq,
        Immutable,
        IntoBytes,
        KnownLayout,
        TryFromBytes,
        Unaligned,
    )]
    #[repr(u8)]
    pub enum T {
        #[default]
        T = b'T',
    }

    #[derive(
        Copy,
        Clone,
        Debug,
        Default,
        PartialEq,
        Eq,
        Immutable,
        IntoBytes,
        KnownLayout,
        TryFromBytes,
        Unaligned,
    )]
    #[repr(u8)]
    pub enum LowerO {
        #[default]
        LowerO = b'o',
    }

    #[derive(
        Copy,
        Clone,
        Debug,
        Default,
        PartialEq,
        Eq,
        Immutable,
        IntoBytes,
        KnownLayout,
        TryFromBytes,
        Unaligned,
    )]
    #[repr(u8)]
    pub enum P {
        #[default]
        P = b'P',
    }
}

/// Four-byte `"LToP"` magic identifying Linux's `kernel_info` structure.
#[repr(C)]
#[derive(
    Copy,
    Clone,
    Debug,
    Default,
    PartialEq,
    Eq,
    Immutable,
    IntoBytes,
    KnownLayout,
    TryFromBytes,
    Unaligned,
)]
pub struct LtopMagic(magic::L, magic::T, magic::LowerO, magic::P);

/// Fixed prefix of Linux's `kernel_info` structure.
///
/// See <https://docs.kernel.org/arch/x86/boot.html#details-of-the-kernel-info-fields>.
#[repr(C)]
#[derive(
    Copy, Clone, Debug, PartialEq, Eq, Immutable, IntoBytes, KnownLayout, TryFromBytes, Unaligned,
)]
pub struct KernelInfoHeader {
    pub header: LtopMagic,
    /// Byte size of the fixed section (including this header) and start offset
    /// of `kernel_info_var_len_data`.
    pub size: U32,
    /// Total byte size of `kernel_info`, including `kernel_info_var_len_data`.
    pub size_total: U32,
}
static_assertions::assert_eq_size!(KernelInfoHeader, [u8; 12usize]);

impl KernelInfoHeader {
    /// Constructs a `"LToP"` `kernel_info` header with the given fixed and
    /// total sizes.
    pub fn new(size: u32, size_total: u32) -> Self {
        Self {
            header: LtopMagic::default(),
            size: U32::new(size),
            size_total: U32::new(size_total),
        }
    }
}

/// Read-only `kernel_info` structure embedded in the protected-mode kernel
/// image.
///
/// The layout starts with [`KernelInfoHeader`], followed by `setup_type_max`,
/// optional future fixed fields up to `header.size`, and variable-length chunks
/// up to `header.size_total`.
///
/// See <https://docs.kernel.org/arch/x86/boot.html#the-kernel-info>.
#[repr(C)]
#[derive(Debug, PartialEq, Eq, Immutable, IntoBytes, KnownLayout, TryFromBytes, Unaligned)]
pub struct KernelInfo {
    pub header: KernelInfoHeader,
    /// Maximal allowed type for `setup_data` and `setup_indirect` structs.
    pub setup_type_max: U32,
    data: [u8],
}

impl KernelInfo {
    /// Minimum size of the fixed portion (`KernelInfoHeader` +
    /// `setup_type_max`).
    pub const MIN_FIXED_SIZE: usize = size_of::<KernelInfoHeader>() + size_of::<U32>();

    /// Parses a [`KernelInfo`] reference from a slice starting at
    /// `hdr.kernel_info_offset` within the protected-mode kernel image.
    ///
    /// Returns `None` if the `"LToP"` magic does not match, sizes are
    /// inconsistent, or `buf` is shorter than `header.size_total`.
    pub fn try_from_bytes(buf: &[u8]) -> Option<&Self> {
        let (header, _) = KernelInfoHeader::try_ref_from_prefix(buf).ok()?;
        let fixed_size = usize::try_from(header.size.get()).ok()?;
        let total_size = usize::try_from(header.size_total.get()).ok()?;
        if fixed_size < Self::MIN_FIXED_SIZE || total_size < fixed_size {
            return None;
        }
        let data_len = total_size - Self::MIN_FIXED_SIZE;
        Self::try_ref_from_prefix_with_elems(buf, data_len).ok().map(|(info, _)| info)
    }

    /// Returns `setup_type_max` as a host `u32`.
    pub const fn setup_type_max(&self) -> u32 {
        self.setup_type_max.get()
    }

    fn var_len_data(&self) -> &[u8] {
        let fixed_extra = usize::try_from(self.header.size.get())
            .ok()
            .and_then(|s| s.checked_sub(Self::MIN_FIXED_SIZE));
        fixed_extra.and_then(|offset| self.data.get(offset..)).unwrap_or(&[])
    }

    /// Iterates over the variable-length chunks in `kernel_info_var_len_data`.
    pub fn iter(&self) -> KernelInfoChunkIter<'_> {
        KernelInfoChunkIter { data: self.var_len_data() }
    }

    /// Returns the first variable-length chunk that decodes as `T`.
    pub fn get_chunk<'a, T>(&'a self) -> Option<&'a T>
    where
        T: ?Sized + 'static,
        &'a T: TryFrom<&'a KernelInfoChunk>,
    {
        self.iter().find_map(|chunk| chunk.try_into().ok())
    }
}

/// Header prefix shared by all variable-length chunks in
/// `kernel_info_var_len_data`.
///
/// See <https://docs.kernel.org/arch/x86/boot.html#the-kernel-info>.
#[repr(C)]
#[derive(
    Copy, Clone, Debug, PartialEq, Eq, FromBytes, IntoBytes, Immutable, KnownLayout, Unaligned,
)]
pub struct KernelInfoChunkHeader<M> {
    pub magic: M,
    /// Total byte length of the chunk, including this header.
    pub size: U32,
}
static_assertions::assert_eq_size!(KernelInfoChunkHeader<[u8; 4]>, [u8; 8usize]);

/// Generic variable-length chunk in `kernel_info_var_len_data`.
#[repr(C)]
#[derive(Debug, PartialEq, Eq, FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned)]
pub struct KernelInfoChunk {
    pub header: KernelInfoChunkHeader<[u8; 4]>,
    data: [u8],
}

/// Iterator over variable-length chunks in [`KernelInfo`].
pub struct KernelInfoChunkIter<'a> {
    data: &'a [u8],
}

impl<'a> Iterator for KernelInfoChunkIter<'a> {
    type Item = &'a KernelInfoChunk;

    fn next(&mut self) -> Option<Self::Item> {
        let size = {
            let (header, _) = KernelInfoChunkHeader::<[u8; 4]>::ref_from_prefix(self.data).ok()?;
            usize::try_from(header.size.get()).ok()?
        };
        if size < size_of::<KernelInfoChunkHeader<[u8; 4]>>() {
            self.data = &[];
            return None;
        }
        let data = core::mem::take(&mut self.data);
        let (item_data, rest) = data.split_at_checked(size)?;
        self.data = rest;
        KernelInfoChunk::ref_from_bytes(item_data).ok()
    }
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;

    use super::*;

    #[repr(C)]
    #[derive(
        Copy,
        Clone,
        Debug,
        PartialEq,
        Eq,
        Immutable,
        IntoBytes,
        KnownLayout,
        TryFromBytes,
        Unaligned,
    )]
    struct TestChunk {
        header: KernelInfoChunkHeader<[u8; 4]>,
        value: U32,
    }

    impl<'a> TryFrom<&'a KernelInfoChunk> for &'a TestChunk {
        type Error = ();

        fn try_from(value: &'a KernelInfoChunk) -> core::result::Result<Self, Self::Error> {
            if &value.header.magic != b"TEST" {
                return Err(());
            }
            TestChunk::try_ref_from_prefix(value.as_bytes()).map(|(chunk, _)| chunk).map_err(|_| ())
        }
    }

    fn build_kernel_info_bytes(extra_fixed: &[u8], chunks: &[(&[u8; 4], &[u8])]) -> Vec<u8> {
        let fixed_size = KernelInfo::MIN_FIXED_SIZE + extra_fixed.len();
        let var_size: usize =
            chunks.iter().map(|(_, p)| size_of::<KernelInfoChunkHeader<[u8; 4]>>() + p.len()).sum();
        let total_size = fixed_size + var_size;

        let mut buf = Vec::with_capacity(total_size);
        buf.extend_from_slice(
            KernelInfoHeader::new(fixed_size as u32, total_size as u32).as_bytes(),
        );
        buf.extend_from_slice(U32::new(0x8000_0009).as_bytes());
        buf.extend_from_slice(extra_fixed);
        for (magic, payload) in chunks {
            let chunk_hdr = KernelInfoChunkHeader {
                magic: **magic,
                size: U32::new(
                    (size_of::<KernelInfoChunkHeader<[u8; 4]>>() + payload.len()) as u32,
                ),
            };
            buf.extend_from_slice(chunk_hdr.as_bytes());
            buf.extend_from_slice(payload);
        }
        buf
    }

    #[gtest]
    fn kernel_info_parses_unaligned_extended_table_and_finds_chunk() {
        let ki_bytes = build_kernel_info_bytes(
            &[0xAA, 0xBB, 0xCC, 0xDD],
            &[(b"SKIP", b"odd"), (b"TEST", &0x1234_5678u32.to_le_bytes())],
        );

        // Place kernel_info at an odd alignment to confirm Unaligned parsing.
        let mut padded = vec![0u8; 3];
        padded.extend_from_slice(&ki_bytes);

        let info = KernelInfo::try_from_bytes(&padded[3..]).expect("valid KernelInfo");
        expect_that!(info.setup_type_max(), eq(0x8000_0009));
        let parsed = info.get_chunk::<TestChunk>().expect("valid TEST chunk");
        expect_that!(parsed.value.get(), eq(0x1234_5678));
    }

    #[gtest]
    fn kernel_info_rejects_malformed_headers_and_chunks() {
        let valid = build_kernel_info_bytes(&[], &[(b"TEST", &1u32.to_le_bytes())]);

        // Bad magic.
        let mut bad_magic = valid.clone();
        bad_magic[0] = b'X';
        expect_that!(KernelInfo::try_from_bytes(&bad_magic), eq(None));

        // Fixed size smaller than KernelInfo::MIN_FIXED_SIZE.
        let mut small_fixed = valid.clone();
        small_fixed[4..8].copy_from_slice(&12u32.to_le_bytes());
        expect_that!(KernelInfo::try_from_bytes(&small_fixed), eq(None));

        // size_total < size.
        let mut inverted_sizes = valid.clone();
        inverted_sizes[8..12].copy_from_slice(&12u32.to_le_bytes());
        expect_that!(KernelInfo::try_from_bytes(&inverted_sizes), eq(None));

        // Truncated buffer (< size_total).
        expect_that!(KernelInfo::try_from_bytes(&valid[..valid.len() - 1]), eq(None));

        // Zero-length chunk terminates iteration.
        let mut zero_chunk = valid.clone();
        zero_chunk[20..24].copy_from_slice(&0u32.to_le_bytes());
        let zero_info = KernelInfo::try_from_bytes(&zero_chunk).expect("valid header");
        expect_that!(zero_info.iter().next(), eq(None));

        // Sub-header chunk (size < KernelInfoChunkHeader) stops iteration.
        let mut subhdr_chunk = valid.clone();
        subhdr_chunk[20..24].copy_from_slice(&4u32.to_le_bytes());
        let subhdr_info = KernelInfo::try_from_bytes(&subhdr_chunk).expect("valid header");
        expect_that!(subhdr_info.iter().next(), eq(None));

        // Chunk extending past size_total stops iteration.
        let mut oversized_chunk = valid.clone();
        oversized_chunk[20..24].copy_from_slice(&100u32.to_le_bytes());
        let oversized_info = KernelInfo::try_from_bytes(&oversized_chunk).expect("valid header");
        expect_that!(oversized_info.iter().next(), eq(None));
    }
}
