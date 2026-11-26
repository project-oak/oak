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
//

pub mod mmio;

use core::{
    arch::x86_64::{__cpuid, CpuidResult},
    ops::Range,
};

pub use mmio::*;
use oak_attestation::dice::DiceAttester;
use oak_dice::evidence::TeePlatform;
use oak_hal::PageAssignment;
use oak_linux_boot_params::BootE820Entry;
use oak_stage0_dice::DerivedKey;
use x86_64::{
    registers::model_specific::Msr,
    structures::{
        paging::{Page, PhysFrame, Size4KiB},
        port::{PortRead, PortWrite},
    },
};

use super::PortFactory;
use crate::{acpi::tables::AcpiTables, zero_page::ZeroPage};

pub struct Base {}

impl crate::Platform for Base {
    type Mmio = mmio::Mmio;

    fn cpuid(leaf: u32) -> CpuidResult {
        // Safety: all CPUs we care about are modern enough to support CPUID.
        __cpuid(leaf)
    }

    unsafe fn mmio(base_address: x86_64::PhysAddr, size: usize) -> Self::Mmio {
        unsafe { mmio::Mmio::new(base_address, size) }
    }

    fn port_factory() -> PortFactory {
        // Safety: all these function pointers are marked as unsafe, but you
        // can't have a unsafe closure.
        PortFactory {
            read_u8: |port| unsafe { Ok(u8::read_from_port(port)) },
            read_u16: |port| unsafe { Ok(u16::read_from_port(port)) },
            read_u32: |port| unsafe { Ok(u32::read_from_port(port)) },
            write_u8: |port, value| {
                unsafe { u8::write_to_port(port, value) };
                Ok(())
            },
            write_u16: |port, value| {
                unsafe { u16::write_to_port(port, value) };
                Ok(())
            },
            write_u32: |port, value| {
                unsafe { u32::write_to_port(port, value) };
                Ok(())
            },
        }
    }
    fn early_initialize_platform() {}

    fn change_frame_state(_frame: PhysFrame<Size4KiB>, _state: PageAssignment) {}

    fn invalidate_page(_page: Page<Size4KiB>) {}

    fn revalidate_page(_page: Page<Size4KiB>) {}

    fn wbvind() {
        // Safety: this shouldn't have any (visible) effects that affect Rust
        // safety.
        unsafe {
            core::arch::asm! {
                "wbinvd",
                 options(preserves_flags, nostack)

            }
        }
    }

    fn init_memory_encryption() -> bool {
        false
    }

    fn is_memory_encryption_enabled() -> bool {
        false
    }
}

impl super::FirmwarePlatform for Base {
    fn initialize_platform(_zero_page: &ZeroPage) {}

    fn accept_memory_ranges(_ranges: &[Range<u64>]) {}
    type Attester = DiceAttester;

    fn prefill_e820_table(_: &mut [BootE820Entry]) -> Result<Option<usize>, &'static str> {
        Ok(None)
    }

    fn finalize_acpi_tables(_rsdp: &mut AcpiTables) -> Result<(), &'static str> {
        Ok(())
    }

    fn deinit_platform() {}

    fn populate_zero_page(_zero_page: &mut ZeroPage) {}

    fn get_attester() -> Result<Self::Attester, &'static str> {
        oak_stage0_dice::generate_initial_dice_data(
            oak_stage0_dice::mock_attestation_report,
            Self::tee_platform(),
        )?
        .try_into()
        .map_err(|_| "couldn't convert initial DICE evidence to an attester")
    }

    fn get_derived_key() -> Result<Option<DerivedKey>, &'static str> {
        oak_stage0_dice::mock_derived_key().map(Some)
    }

    fn tee_platform() -> TeePlatform {
        TeePlatform::None
    }

    fn validate_measured_boot(
        _cmdline: &[u8],
        _initrd_digest: &[u8],
        _kernel_setup_data: &[u8],
        _kernel_bytes: &[u8],
    ) -> bool {
        log::debug!("Empty implementation for measured boot");
        true
    }
}

impl oak_hal::MsrAccess for Base {
    unsafe fn read_msr(msr: u32) -> u64 {
        unsafe { Msr::new(msr).read() }
    }

    unsafe fn write_msr(msr: u32, value: u64) {
        unsafe { Msr::new(msr).write(value) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hal::FirmwarePlatform;

    #[test]
    fn get_derived_key_returns_some() {
        assert!(Base::get_derived_key().unwrap().is_some());
    }
}
