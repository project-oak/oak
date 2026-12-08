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

use core::{
    ffi::CStr,
    fmt::{Debug, Formatter, Result as FmtResult},
    mem::size_of_val,
};

use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned, little_endian::U32};

use super::{Invoke, LoaderContext, Pad, RomfileName};
use crate::{acpi::files::Files, fw_cfg::Firmware};

#[repr(C)]
#[derive(Copy, Clone, FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned)]
pub struct AddPciHoles {
    file: RomfileName,
    pci_start_offset_32: U32,
    pci_end_offset_32: U32,
    pci_valid_offset_64: U32,
    pci_start_offset_64: U32,
    pci_end_offset_64: U32,
    pci_length_offset_64: U32,
    _padding: [u8; 44],
}
static_assertions::assert_eq_size!(AddPciHoles, Pad);

impl AddPciHoles {
    pub fn file(&self) -> Result<&CStr, &'static str> {
        CStr::from_bytes_until_nul(&self.file)
            .map_err(|_| "COMMAND_ADD_PCI_HOLES file name is not NUL-terminated")
    }
}

impl<FW: Firmware, F: Files> Invoke<FW, F> for AddPciHoles {
    fn invoke(&self, files: &mut F, ctx: &mut LoaderContext<'_, FW>) -> Result<(), &'static str> {
        let file = files.get_file_mut(self.file()?)?;

        let start_32 = self.pci_start_offset_32.get() as usize;
        let end_32 = self.pci_end_offset_32.get() as usize;
        let valid_64 = self.pci_valid_offset_64.get() as usize;
        let start_64 = self.pci_start_offset_64.get() as usize;
        let end_64 = self.pci_end_offset_64.get() as usize;
        let length_64 = self.pci_length_offset_64.get() as usize;

        if file.len() < start_32
            || file.len() - 4 < start_32
            || file.len() < end_32
            || file.len() - 4 < end_32
            || file.len() < valid_64
            || file.len() - 1 < valid_64
            || file.len() < start_64
            || file.len() - 8 < start_64
            || file.len() < end_64
            || file.len() - 8 < end_64
            || file.len() < length_64
            || file.len() - 8 < length_64
            || file.len() < (4 + 4 + 1 + 8 + 8 + 8)
        {
            return Err("ADD_PCI_HOLES invalid; offsets would overflow file");
        }

        let data = ctx.pci_windows.as_ref().ok_or("no PCI holes for AddPciHoles to add")?;

        // 32 bit
        file[start_32..(start_32 + size_of_val(&data.pci_window_32.start))]
            .copy_from_slice(&data.pci_window_32.start.to_le_bytes());
        file[end_32..(end_32 + size_of_val(&data.pci_window_32.end))]
            .copy_from_slice(&data.pci_window_32.end.to_le_bytes());

        // 64-bit
        if data.pci_window_64.start != 0 {
            let len = data.pci_window_64.end - data.pci_window_64.start;
            file[valid_64] = 1;
            file[start_64..(start_64 + size_of_val(&data.pci_window_64.start))]
                .copy_from_slice(&data.pci_window_64.start.to_le_bytes());
            file[end_64..(end_64 + size_of_val(&data.pci_window_64.end))]
                .copy_from_slice(&data.pci_window_64.end.to_le_bytes());
            file[length_64..(length_64 + size_of_val(&len))].copy_from_slice(&len.to_le_bytes());
        } else {
            file[valid_64] = 0;
        }

        Ok(())
    }
}

impl Debug for AddPciHoles {
    fn fmt(&self, f: &mut Formatter<'_>) -> FmtResult {
        f.debug_struct("AddPciHoles")
            .field("file", &self.file())
            .field("pci_start_offset_32", &self.pci_start_offset_32.get())
            .field("pci_end_offset_32", &self.pci_end_offset_32.get())
            .field("pci_valid_offset_64", &self.pci_valid_offset_64.get())
            .field("pci_start_offset_64", &self.pci_start_offset_64.get())
            .field("pci_end_offset_64", &self.pci_end_offset_64.get())
            .field("pci_length_offset_64", &self.pci_length_offset_64.get())
            .finish()
    }
}
