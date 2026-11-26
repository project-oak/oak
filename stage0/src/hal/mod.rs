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

pub mod base;

use core::ops::Range;

pub use base::Base;
#[cfg(test)]
use mockall;
use oak_attestation_types::{
    attester::Attester, transparent_attester::TransparentAttester, util::Serializable,
};
use oak_dice::evidence::TeePlatform;
pub use oak_hal::{Mmio, PageAssignment};
use oak_linux_boot_params::BootE820Entry;
use oak_stage0_dice::DerivedKey;

use crate::{acpi::tables::AcpiTables, zero_page::ZeroPage};

#[cfg(test)]
pub mod test_mocks {
    use core::arch::x86_64::CpuidResult;

    use oak_hal::{MsrAccess, PageAssignment, PortFactory};
    use x86_64::{
        PhysAddr,
        structures::paging::{Page, PhysFrame, Size4KiB},
    };

    use super::*;

    mockall::mock! {
        pub Platform {}
        impl oak_hal::Platform for Platform {
            type Mmio = <super::Base as oak_hal::Platform>::Mmio;
            fn cpuid(leaf: u32) -> CpuidResult;
            unsafe fn mmio(base_address: PhysAddr, size: usize) -> <Self as oak_hal::Platform>::Mmio;
            fn port_factory() -> PortFactory;
            fn early_initialize_platform();
            fn change_frame_state(frame: PhysFrame<Size4KiB>, state: PageAssignment);
            fn invalidate_page(page: Page<Size4KiB>);
            fn revalidate_page(page: Page<Size4KiB>);
            fn wbvind();
            fn guest_phys_addr_size() -> u8;
            fn init_memory_encryption() -> bool;
            fn is_memory_encryption_enabled() -> bool;
        }
    }
    impl MsrAccess for MockPlatform {
        unsafe fn read_msr(_msr: u32) -> u64 {
            0
        }
        unsafe fn write_msr(_msr: u32, _value: u64) {}
    }
}
pub use oak_hal::Platform;
#[cfg(test)]
pub use test_mocks::MockPlatform;

#[cfg_attr(test, mockall::automock(
    type Attester = <Base as FirmwarePlatform>::Attester;
))]
pub trait FirmwarePlatform {
    type Attester: Attester + TransparentAttester + Serializable;

    /// Platform-specific initialization.
    ///
    /// This gets executed after `early_initialize_platform()` and some other
    /// auxiliary services, such as logging, have been set up; the main purpose
    /// is to accept guest RAM below [`crate::LOW_MEMORY_ACCEPT_LIMIT`] (4 GiB)
    /// so that stage0 can set up its heap allocator, ACPI tables, kernel, and
    /// initramfs.
    ///
    /// This does mean you do not have access to the heap allocator
    /// (BOOT_ALLOCATOR will still work).
    fn initialize_platform(zero_page: &ZeroPage);

    /// Accepts the given guest physical RAM ranges (half-open `[start, end)`).
    ///
    /// Called after `initialize_platform` for RAM ranges at or above
    /// [`crate::LOW_MEMORY_ACCEPT_LIMIT`] that are not deferred to the guest
    /// OS. Platforms without hardware memory acceptance are a no-op.
    fn accept_memory_ranges(ranges: &[Range<u64>]);

    /// Prefills the E820 table from a platform-specific source (such as the
    /// TDX HOB list), returning `Ok(Some(num_entries))` when populated or
    /// `Ok(None)` when the platform relies on `fw_cfg` or CMOS instead.
    ///
    /// Returning `Err` indicates that the platform-specific memory map is
    /// malformed and aborts boot rather than falling back to `fw_cfg`.
    fn prefill_e820_table(e820_table: &mut [BootE820Entry]) -> Result<Option<usize>, &'static str>;

    /// Platform-specific modifications and validations of ACPI tables, starting
    /// from RSDP, including RSDT, XSDT, APIC aka MADT.
    fn finalize_acpi_tables<'a>(acpi: &mut AcpiTables<'a>) -> Result<(), &'static str>;

    /// Platform-specific cleanups just before stage0 jumps to the kernel.
    ///
    /// The assumption is that after this operation there will no longer be any
    /// memory allocations or uses of the logging interface.
    fn deinit_platform();

    /// Populates platform-specific information in the zero page.
    ///
    /// Example: locations of the SEV Secrets and CPUID pages.
    fn populate_zero_page(zero_page: &mut ZeroPage);

    /// Returns an attester that can be used to extend the attestation
    /// information with an event log entry and serialize the attestation data
    /// so that it can be passed to the next boot stage.
    fn get_attester() -> Result<Self::Attester, &'static str>;

    /// Requests a derived key.
    ///
    /// The key is derived from the VCEK. The key derivation mixes in the VM
    /// launch measurement and guest policy and uses VMPL0.
    ///
    /// We use this key as the unique device secret for deriving compound
    /// devices identifiers for each layer, and eventually a sealing key in
    /// the last layer.
    ///
    /// Returns `None` if the platform does not support a unique device secret.
    fn get_derived_key() -> Result<Option<DerivedKey>, &'static str>;

    fn tee_platform() -> TeePlatform;

    // Validate required components for measured boot. In SEV-SNP, these launch
    // primitives are found in the kernel hashes table
    fn validate_measured_boot(
        cmdline: &[u8],
        initrd_digest: &[u8],
        kernel_setup_data: &[u8],
        kernel_bytes: &[u8],
    ) -> bool;
}

pub use oak_hal::{Msr, Port, PortFactory};
