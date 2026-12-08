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

use core::{ffi::CStr, fmt::Debug, iter::zip};

use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned, little_endian::U32};

use crate::{
    acpi::{
        commands::{Invoke, LoaderContext, Pad, RomfileName},
        files::Files,
    },
    fw_cfg::Firmware,
};

pub const PCI_ROOT_STAGE1_ALLOWLIST_OFFSET_COUNT: usize = 4;

#[repr(C)]
#[derive(Copy, Clone, Debug, FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
pub struct AllowlistOffset {
    pub start: U32,
    pub end: U32,
}
static_assertions::assert_eq_size!(AllowlistOffset, u64);

#[repr(C)]
#[derive(Copy, Clone, FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
pub struct AddPciRootStage1 {
    file: RomfileName,

    pci32_start_offset: U32,
    pci32_end_offset: U32,
    pci64_valid_offset: U32,
    pci64_start_offset: U32,
    pci64_end_offset: U32,
    pci64_length_offset: U32,
    pci16_io_start_offset: U32,
    pci16_io_end_offset: U32,
    // 8 offsets in 4 pairs.
    allowlist_offsets: [AllowlistOffset; PCI_ROOT_STAGE1_ALLOWLIST_OFFSET_COUNT],
    bus_index: u8,
    _reserved: [u8; 3],
}
static_assertions::assert_eq_size!(AddPciRootStage1, Pad);

impl AddPciRootStage1 {
    pub fn file(&self) -> Result<&CStr, &'static str> {
        CStr::from_bytes_until_nul(&self.file)
            .map_err(|_| "COMMAND_ADD_PCI_ROOT_STAGE1 file name is not NUL-terminated")
    }

    /// Builds a command targeting `file` whose 32-bit window start is written
    /// at `pci32_start_offset`; all other offsets stay zero. Test-only.
    #[cfg(test)]
    pub fn new(file: &str, pci32_start_offset: u32) -> Self {
        let mut cmd = <Self as zerocopy::FromZeros>::new_zeroed();
        cmd.file[..file.len()].copy_from_slice(file.as_bytes());
        cmd.pci32_start_offset = U32::new(pci32_start_offset);
        cmd
    }
}

impl<FW: Firmware, F: Files> Invoke<FW, F> for AddPciRootStage1 {
    fn invoke(&self, files: &mut F, ctx: &mut LoaderContext<'_, FW>) -> Result<(), &'static str> {
        log::warn!("AddPciRootStage1 untested; command: {:?}", self);
        let file = files.get_file_mut(self.file()?)?;

        if self.bus_index != 0 {
            return Err("AddPciRootStage1: only bus 0 supported for now");
        }

        let pci32_start = self.pci32_start_offset.get() as usize;
        let pci32_end = self.pci32_end_offset.get() as usize;
        let pci64_valid = self.pci64_valid_offset.get() as usize;
        let pci64_start = self.pci64_start_offset.get() as usize;
        let pci64_end = self.pci64_end_offset.get() as usize;
        let pci64_length = self.pci64_length_offset.get() as usize;
        let pci16_io_start = self.pci16_io_start_offset.get() as usize;
        let pci16_io_end = self.pci16_io_end_offset.get() as usize;

        let file_len = file.len();
        let write_fits = |offset: usize, size: usize| offset + size <= file_len;
        if !write_fits(pci32_start, size_of::<u32>())
            || !write_fits(pci32_end, size_of::<u32>())
            || !write_fits(pci64_valid, size_of::<u8>())
            || !write_fits(pci64_start, size_of::<u64>())
            || !write_fits(pci64_end, size_of::<u64>())
            || !write_fits(pci64_length, size_of::<u64>())
            || !write_fits(pci16_io_start, size_of::<u16>())
            || !write_fits(pci16_io_end, size_of::<u16>())
            || self.allowlist_offsets.iter().any(|o| {
                !write_fits(o.start.get() as usize, size_of::<u32>())
                    || !write_fits(o.end.get() as usize, size_of::<u32>())
            })
        {
            return Err("AddPciRootStage1 invalid; offsets would overflow file");
        }

        let data = ctx.pci_windows.as_ref().ok_or("no PCI holes for AddPciRootStage1 to add")?;

        file[pci32_start..(pci32_start + size_of_val(&data.pci_window_32.start))]
            .copy_from_slice(&data.pci_window_32.start.to_le_bytes());
        file[pci32_end..(pci32_end + size_of_val(&data.pci_window_32.end))]
            .copy_from_slice(&data.pci_window_32.end.to_le_bytes());

        if data.pci_window_64.start != 0 {
            let len = data.pci_window_64.end - data.pci_window_64.start;
            file[pci64_valid] = 1;
            file[pci64_start..(pci64_start + size_of_val(&data.pci_window_64.start))]
                .copy_from_slice(&data.pci_window_64.start.to_le_bytes());
            file[pci64_end..(pci64_end + size_of_val(&data.pci_window_64.end))]
                .copy_from_slice(&data.pci_window_64.end.to_le_bytes());
            file[pci64_length..(pci64_length + size_of_val(&len))]
                .copy_from_slice(&len.to_le_bytes());
        } else {
            file[pci64_valid] = 0;
        }

        file[pci16_io_start..(pci16_io_start + size_of::<u16>())]
            .copy_from_slice(&data.pci_window_16.start.to_le_bytes());
        file[pci16_io_end..(pci16_io_end + size_of::<u16>())]
            .copy_from_slice(&data.pci_window_16.end.to_le_bytes());

        let crs_allowlist = ctx.crs_allowlist.unwrap_or_default();

        // This command contains the first 4 offsets (8 entries in total)
        for (allowlist_offset, crs_allowlist) in zip(self.allowlist_offsets, crs_allowlist) {
            let offset_start = allowlist_offset.start.get() as usize;
            let offset_end = allowlist_offset.end.get() as usize;

            file[offset_start..offset_start + size_of::<u32>()]
                .copy_from_slice(&crs_allowlist.address.to_le_bytes());
            let end = crs_allowlist.address + crs_allowlist.length - 1;
            file[offset_end..offset_end + size_of::<u32>()].copy_from_slice(&end.to_le_bytes());
        }

        Ok(())
    }
}

impl Debug for AddPciRootStage1 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AddPciRootStage1")
            .field("file", &self.file())
            .field("pci32_start_offset", &self.pci32_start_offset.get())
            .field("pci32_end_offset", &self.pci32_end_offset.get())
            .field("pci64_valid_offset", &self.pci64_valid_offset.get())
            .field("pci64_start_offset", &self.pci64_start_offset.get())
            .field("pci64_end_offset", &self.pci64_end_offset.get())
            .field("pci64_length_offset", &self.pci64_length_offset.get())
            .field("pci16_io_start_offset", &self.pci16_io_start_offset.get())
            .field("pci16_io_end_offset", &self.pci16_io_end_offset.get())
            .field("allowlist_offsets", &self.allowlist_offsets)
            .field("bus_index", &self.bus_index)
            .finish()
    }
}
