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

use anyhow::Context;
use oak_attestation_verification_results::set_validity;
use oak_attestation_verification_types::policy::Policy;
use oak_proto_rust::oak::{
    RawDigest, Validity, Variant,
    attestation::v1::{
        BinaryReferenceValue, CbLayer1TransparentEndorsement, CbLayer1TransparentEvent,
        CbLayer1TransparentReferenceValues, CbLayer2TransparentEndorsement,
        CbLayer2TransparentEvent, CbLayer2TransparentReferenceValues, Event,
        EventAttestationResults, KernelEndorsement, KernelLayerReferenceValues, MpmAttachment,
        SignedEndorsement, Stage0TransparentMeasurements, TLogVerificationResults,
        binary_reference_value, kernel_binary_reference_value, text_reference_value,
    },
};
use oak_time::Instant;
use prost::Message;

use crate::{
    compare::{
        compare_kernel_layer_measurement_digests, compare_measurement_digest, compare_text_value,
    },
    expect::{
        acquire_expected_digests, acquire_kernel_event_expected_values,
        acquire_mpm_expected_values, expected_digests_validity,
    },
    extract::stage0_transparent_measurements_to_kernel_layer_data,
    util::{decode_event_proto, decode_protobuf_any},
    validity::intersect_all_validity,
};

const TDX_ROOT_TRANSPARENT_EVENT_TAG: &str = "tdxRootTransparent";
const EMPTY_TYPE_URL: &str = "type.googleapis.com/google.protobuf.Empty";

/// Event policy for transparent stage 0.
///
/// Decodes [`Stage0TransparentMeasurements`] from the evidence, converts to
/// [`KernelLayerData`], and compares against the kernel layer expected values
/// derived from the reference values and endorsements.
pub struct TransparentStage0Policy {
    reference_values: KernelLayerReferenceValues,
}

impl TransparentStage0Policy {
    pub fn new(reference_values: &KernelLayerReferenceValues) -> Self {
        Self { reference_values: reference_values.clone() }
    }
}

impl Policy<[u8]> for TransparentStage0Policy {
    fn verify(
        &self,
        verification_time: Instant,
        evidence: &[u8],
        endorsement: &Variant,
    ) -> anyhow::Result<EventAttestationResults> {
        let event = stage0_transparent_measurements_to_kernel_layer_data(decode_event_proto::<
            Stage0TransparentMeasurements,
        >(
            "type.googleapis.com/oak.attestation.v1.Stage0TransparentMeasurements",
            evidence,
        )?);
        let endorsement: Option<KernelEndorsement> =
            endorsement.try_into().map_err(anyhow::Error::msg)?;

        let (expected_values, tlog_records) = acquire_kernel_event_expected_values(
            verification_time.into_unix_millis(),
            endorsement.as_ref(),
            &self.reference_values,
        )
        .context("acquiring kernel event expected values")?;

        compare_kernel_layer_measurement_digests(&event, &expected_values)
            .context("comparing kernel event digests")?;

        // The validity of the attestation result is the intersection of the
        // validity of the reference values and the validity of the
        // endorsements.
        let validity = intersect_all_validity([
            expected_values.kernel.as_ref().and_then(|k| {
                intersect_all_validity([
                    k.image.as_ref().and_then(expected_digests_validity).cloned(),
                    k.setup_data.as_ref().and_then(expected_digests_validity).cloned(),
                ])
            }),
            expected_values.init_ram_fs.as_ref().and_then(expected_digests_validity).cloned(),
            expected_values.memory_map.as_ref().and_then(expected_digests_validity).cloned(),
            expected_values.acpi.as_ref().and_then(expected_digests_validity).cloned(),
        ]);

        let mut result = EventAttestationResults {
            tlog_verifications: tlog_records.into_iter().collect(),
            ..Default::default()
        };
        if let Some(v) = validity {
            set_validity(&mut result, v);
        }
        Ok(result)
    }
}

/// Event policy for TDX layer 0 transparent events.
///
/// Expects an [`Event`] tagged `"tdxRootTransparent"` carrying an empty
/// `google.protobuf.Empty` payload, and requires all fields of
/// [`KernelLayerReferenceValues`] to explicitly specify `SkipVerification`.
pub struct TdxRootTransparentPolicy {
    reference_values: KernelLayerReferenceValues,
}

impl TdxRootTransparentPolicy {
    pub fn new(reference_values: &KernelLayerReferenceValues) -> Self {
        Self { reference_values: reference_values.clone() }
    }
}

fn ensure_skip_kernel_layer(reference_values: &KernelLayerReferenceValues) -> anyhow::Result<()> {
    let KernelLayerReferenceValues { kernel, kernel_cmd_line_text, init_ram_fs, memory_map, acpi } =
        reference_values;

    anyhow::ensure!(
        matches!(
            kernel.as_ref().and_then(|v| v.r#type.as_ref()),
            Some(kernel_binary_reference_value::Type::Skip(_))
        ),
        "TDX root transparent policy requires SkipVerification for kernel"
    );
    anyhow::ensure!(
        matches!(
            kernel_cmd_line_text.as_ref().and_then(|v| v.r#type.as_ref()),
            Some(text_reference_value::Type::Skip(_))
        ),
        "TDX root transparent policy requires SkipVerification for kernel_cmd_line_text"
    );
    let ensure_skip_binary = |rv: &Option<BinaryReferenceValue>, field: &str| {
        anyhow::ensure!(
            matches!(
                rv.as_ref().and_then(|v| v.r#type.as_ref()),
                Some(binary_reference_value::Type::Skip(_))
            ),
            "TDX root transparent policy requires SkipVerification for {field}"
        );
        Ok(())
    };
    ensure_skip_binary(init_ram_fs, "init_ram_fs")?;
    ensure_skip_binary(memory_map, "memory_map")?;
    ensure_skip_binary(acpi, "acpi")?;
    Ok(())
}

impl Policy<[u8]> for TdxRootTransparentPolicy {
    fn verify(
        &self,
        _verification_time: Instant,
        evidence: &[u8],
        endorsement: &Variant,
    ) -> anyhow::Result<EventAttestationResults> {
        ensure_skip_kernel_layer(&self.reference_values)?;
        let _endorsement: Option<KernelEndorsement> =
            endorsement.try_into().map_err(anyhow::Error::msg)?;

        let event = Event::decode(evidence)
            .map_err(|error| anyhow::anyhow!("failed to decode event: {}", error))?;
        anyhow::ensure!(
            event.tag == TDX_ROOT_TRANSPARENT_EVENT_TAG,
            "unexpected event tag {:?}, expected {:?}",
            event.tag,
            TDX_ROOT_TRANSPARENT_EVENT_TAG
        );
        let any = event.event.as_ref().context("no event found in the `event` field")?;
        decode_protobuf_any::<()>(EMPTY_TYPE_URL, any)?;
        anyhow::ensure!(
            any.value.is_empty(),
            "expected empty payload for {}, found {} bytes",
            EMPTY_TYPE_URL,
            any.value.len()
        );

        Ok(EventAttestationResults::default())
    }
}

/// Event policy for transparent layer 1.
///
/// Decodes [`CbLayer1TransparentEvent`] from the evidence and compares the
/// `runtime_agent_binary`, `userspace`, and `runtime_agent` measurements
/// against the reference values and endorsements.
pub struct TransparentLayer1Policy {
    reference_values: CbLayer1TransparentReferenceValues,
}

impl TransparentLayer1Policy {
    pub fn new(reference_values: &CbLayer1TransparentReferenceValues) -> Self {
        Self { reference_values: reference_values.clone() }
    }
}

impl Policy<[u8]> for TransparentLayer1Policy {
    fn verify(
        &self,
        verification_time: Instant,
        evidence: &[u8],
        endorsement: &Variant,
    ) -> anyhow::Result<EventAttestationResults> {
        let event = decode_event_proto::<CbLayer1TransparentEvent>(
            "type.googleapis.com/oak.attestation.v1.CbLayer1TransparentEvent",
            evidence,
        )?;
        let endorsement: Option<CbLayer1TransparentEndorsement> =
            endorsement.try_into().map_err(anyhow::Error::msg)?;

        // Collect endorsement validity windows from all endorsements.
        let mut endorsement_validities = alloc::vec::Vec::new();

        // Verify runtime agent binary measurement
        let runtime_agent_binary_ref_value = self
            .reference_values
            .runtime_agent_binary
            .as_ref()
            .context("no runtime agent binary reference value")?;
        let runtime_agent_binary_measurement = RawDigest {
            sha2_256: event.runtime_agent_binary_measurement.clone(),
            ..Default::default()
        };
        let (runtime_expected, runtime_record) = acquire_expected_digests(
            verification_time.into_unix_millis(),
            endorsement.as_ref().and_then(|e| e.runtime_agent_binary.as_ref()),
            runtime_agent_binary_ref_value,
        )
        .context("acquiring runtime agent binary expected values")?;
        compare_measurement_digest(&runtime_agent_binary_measurement, &runtime_expected)
            .context("comparing runtime agent binary measurement")?;
        endorsement_validities.push(expected_digests_validity(&runtime_expected).cloned());

        // Verify userspace measurement
        let userspace_ref_value =
            self.reference_values.userspace.as_ref().context("no userspace reference value")?;
        let userspace_measurement =
            RawDigest { sha2_256: event.userspace_measurement.clone(), ..Default::default() };
        let (userspace_expected, userspace_record) = acquire_expected_digests(
            verification_time.into_unix_millis(),
            endorsement.as_ref().and_then(|e| e.userspace.as_ref()),
            userspace_ref_value,
        )
        .context("acquiring userspace expected values")?;
        compare_measurement_digest(&userspace_measurement, &userspace_expected)
            .context("comparing userspace measurement")?;
        endorsement_validities.push(expected_digests_validity(&userspace_expected).cloned());

        // The validity of the attestation result is the intersection of the
        // validity of the reference values and the validity of the
        // endorsements.
        let validity = intersect_all_validity(endorsement_validities);

        let mut result = EventAttestationResults {
            tlog_verifications: [runtime_record, userspace_record].into_iter().flatten().collect(),
            ..Default::default()
        };
        if let Some(v) = validity {
            set_validity(&mut result, v);
        }
        Ok(result)
    }
}

/// Event policy for transparent layer 2.
///
/// Decodes [`CbLayer2TransparentEvent`] from the evidence, and verifies that
/// each package's serialized [`MpmAttachment`] digest matches a corresponding
/// entry in the `binary_mpms` reference values and endorsements. If
/// `binary_mpms` is not specified, the policy falls back to the deprecated
/// singular `binary_mpm` field in both the reference values and endorsements;
/// `binary_mpms` takes precedence when present.
///
/// If fewer endorsements are provided than there are packages in the event the
/// endorsement list is padded with empty [`SignedEndorsement`] defaults so that
/// each package has a corresponding (possibly empty) endorsement. This may be
/// useful in the event that the reference values include a 'Skip' entry.
///
/// NOTE: The ordering of the `binary_mpms` endorsements must match the ordering
/// of the packages in the [`CbLayer2TransparentEvent`].
pub struct TransparentLayer2Policy {
    reference_values: CbLayer2TransparentReferenceValues,
}

impl TransparentLayer2Policy {
    pub fn new(reference_values: &CbLayer2TransparentReferenceValues) -> Self {
        Self { reference_values: reference_values.clone() }
    }

    /// Verifies the layer 2 event by matching reference values to packages
    /// one-to-one.
    ///
    /// The order of the packages in the evidence is not deterministic, so the
    /// reference values are matched to the packages one-to-one rather than by
    /// index: every package must be appraised by a distinct reference value
    /// entry, and the two lists must have the same length.
    pub fn verify_with_strict_ref_values(
        &self,
        verification_time: Instant,
        evidence: &[u8],
        endorsement: &Variant,
    ) -> anyhow::Result<EventAttestationResults> {
        let event = decode_event_proto::<CbLayer2TransparentEvent>(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            evidence,
        )?;
        let endorsement: Option<CbLayer2TransparentEndorsement> =
            endorsement.try_into().map_err(anyhow::Error::msg)?;

        let endorsement = endorsement.unwrap_or_default();

        // If binary_mpms is not specified in the reference values, fall back to
        // the singular binary_mpm field in both the reference values and the
        // endorsement. The deprecated singular reference value carries no
        // position, so it is expanded to one entry per package.
        #[allow(deprecated)]
        let (ref_values, binary_mpms) = if self.reference_values.binary_mpms.is_empty() {
            let ref_values = self
                .reference_values
                .binary_mpm
                .as_ref()
                .map(|rv| alloc::vec![rv.clone(); event.packages.len()])
                .unwrap_or_default();
            let binary_mpms = endorsement.binary_mpm.map(|e| alloc::vec![e]).unwrap_or_default();
            (ref_values, binary_mpms)
        } else {
            (self.reference_values.binary_mpms.clone(), endorsement.binary_mpms)
        };

        anyhow::ensure!(
            ref_values.len() == event.packages.len(),
            "number of reference values ({}) does not match number of packages ({})",
            ref_values.len(),
            event.packages.len()
        );

        anyhow::ensure!(
            binary_mpms.len() <= event.packages.len(),
            "number of endorsements ({}) exceeds number of packages ({})",
            binary_mpms.len(),
            event.packages.len()
        );

        // If fewer endorsements were provided than there are packages (e.g.
        // because reference values include a Skip and the caller omitted
        // endorsements), pad the list with empty SignedEndorsement defaults.
        let mut binary_mpms = binary_mpms;
        if binary_mpms.len() < event.packages.len() {
            binary_mpms.resize_with(event.packages.len(), SignedEndorsement::default);
        }

        // For each package, the reference value entries that accept it.
        let mut candidates: alloc::vec::Vec<alloc::vec::Vec<RefValueCandidate>> =
            alloc::vec::Vec::with_capacity(event.packages.len());

        for (i, package) in event.packages.iter().enumerate() {
            // The ordering of the endorsements must match the order of the
            // packages in the attestation evidence.
            let matching_endorsement = &binary_mpms[i];

            if let Some(ref e) = matching_endorsement.endorsement {
                let mpm_attachment = MpmAttachment::decode(e.subject.as_slice())
                    .context("couldn't parse signed endorsement subject as an MpmAttachment")?;
                anyhow::ensure!(
                    mpm_attachment.package_version == package.mpm_version_id,
                    "Endorsement at index {} (version {}) does not match measurement {}",
                    i,
                    mpm_attachment.package_version,
                    package.mpm_version_id
                );
            }

            let mut accepted = alloc::vec::Vec::new();
            for (j, ref_val) in ref_values.iter().enumerate() {
                if let Ok((expected, validity, tlog_record)) = acquire_mpm_expected_values(
                    verification_time.into_unix_millis(),
                    Some(matching_endorsement),
                    ref_val,
                ) && compare_text_value(&package.mpm_version_id, &expected).is_ok()
                {
                    accepted.push((j, validity, tlog_record));
                }
            }
            anyhow::ensure!(
                !accepted.is_empty(),
                "package {} could not be verified",
                package.mpm_version_id
            );
            candidates.push(accepted);
        }

        // Each reference value entry may be consumed by at most one package, so
        // a `Skip` entry cannot satisfy several packages at once.
        let assignment = match_packages_to_ref_values(&candidates, ref_values.len())
            .context("packages could not be matched one-to-one with reference values")?;

        let mut package_validities: alloc::vec::Vec<Option<Validity>> =
            alloc::vec::Vec::with_capacity(event.packages.len());
        let mut package_verifications: alloc::vec::Vec<TLogVerificationResults> =
            alloc::vec::Vec::new();
        for (accepted, j) in candidates.into_iter().zip(assignment) {
            let (_, validity, tlog_record) = accepted
                .into_iter()
                .find(|(k, _, _)| *k == j)
                .expect("assigned reference value must be a candidate");
            package_validities.push(validity);
            package_verifications.extend(tlog_record);
        }

        let validity = intersect_all_validity(package_validities);

        let mut result = EventAttestationResults {
            tlog_verifications: package_verifications,
            ..Default::default()
        };
        if let Some(v) = validity {
            set_validity(&mut result, v);
        }
        Ok(result)
    }
}

impl Policy<[u8]> for TransparentLayer2Policy {
    fn verify(
        &self,
        verification_time: Instant,
        evidence: &[u8],
        endorsement: &Variant,
    ) -> anyhow::Result<EventAttestationResults> {
        let event = decode_event_proto::<CbLayer2TransparentEvent>(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            evidence,
        )?;
        let endorsement: Option<CbLayer2TransparentEndorsement> =
            endorsement.try_into().map_err(anyhow::Error::msg)?;

        let endorsement = endorsement.unwrap_or_default();

        // If binary_mpms is not specified in the reference values, fall back to
        // the singular binary_mpm field in both the reference values and the
        // endorsement.
        #[allow(deprecated)]
        let (ref_values, binary_mpms) = if self.reference_values.binary_mpms.is_empty() {
            let ref_values = self
                .reference_values
                .binary_mpm
                .as_ref()
                .map(|rv| alloc::vec![rv.clone()])
                .unwrap_or_default();
            let binary_mpms = endorsement.binary_mpm.map(|e| alloc::vec![e]).unwrap_or_default();
            (ref_values, binary_mpms)
        } else {
            (self.reference_values.binary_mpms.clone(), endorsement.binary_mpms)
        };

        anyhow::ensure!(
            binary_mpms.len() <= event.packages.len(),
            "number of endorsements ({}) exceeds number of packages ({})",
            binary_mpms.len(),
            event.packages.len()
        );

        // If fewer endorsements were provided than there are packages (e.g.
        // because reference values include a Skip and the caller omitted
        // endorsements), pad the list with empty SignedEndorsement defaults.
        let mut binary_mpms = binary_mpms;
        if binary_mpms.len() < event.packages.len() {
            binary_mpms.resize_with(event.packages.len(), SignedEndorsement::default);
        }

        let mut package_validities: alloc::vec::Vec<Option<Validity>> =
            alloc::vec::Vec::with_capacity(event.packages.len());
        let mut package_verifications: alloc::vec::Vec<TLogVerificationResults> =
            alloc::vec::Vec::new();

        for (i, package) in event.packages.iter().enumerate() {
            // The ordering of the endorsements must match the order of the
            // packages in the attestation evidence.
            let matching_endorsement = &binary_mpms[i];

            if let Some(ref e) = matching_endorsement.endorsement {
                let mpm_attachment = MpmAttachment::decode(e.subject.as_slice())
                    .context("couldn't parse signed endorsement subject as an MpmAttachment")?;
                anyhow::ensure!(
                    mpm_attachment.package_version == package.mpm_version_id,
                    "Endorsement at index {} (version {}) does not match measurement {}",
                    i,
                    mpm_attachment.package_version,
                    package.mpm_version_id
                );
            }

            // Iterate over reference values to validate the evidence.
            let mut verified = false;
            let mut matched_validity: Option<Validity> = None;
            for ref_val in &ref_values {
                if let Ok((expected, validity, tlog_record)) = acquire_mpm_expected_values(
                    verification_time.into_unix_millis(),
                    Some(matching_endorsement),
                    ref_val,
                ) && compare_text_value(&package.mpm_version_id, &expected).is_ok()
                {
                    verified = true;
                    matched_validity = validity;
                    package_verifications.extend(tlog_record);
                    break;
                }
            }
            anyhow::ensure!(verified, "package {} could not be verified", package.mpm_version_id);
            package_validities.push(matched_validity);
        }

        let validity = intersect_all_validity(package_validities);

        let mut result = EventAttestationResults {
            tlog_verifications: package_verifications,
            ..Default::default()
        };
        if let Some(v) = validity {
            set_validity(&mut result, v);
        }
        Ok(result)
    }
}

/// A reference value entry that accepts a package, along with the validity and
/// transparency log results of that appraisal.
type RefValueCandidate = (usize, Option<Validity>, Option<TLogVerificationResults>);

/// Finds a one-to-one assignment of packages to reference value entries, where
/// `candidates[i]` lists the entries that accept package `i`. Returns the entry
/// assigned to each package, or `None` if no such assignment exists.
fn match_packages_to_ref_values<T, U>(
    candidates: &[alloc::vec::Vec<(usize, T, U)>],
    num_ref_values: usize,
) -> Option<alloc::vec::Vec<usize>> {
    // Augmenting path search: try to give package `i` an entry, displacing the
    // package currently holding it if that package can be moved elsewhere.
    fn assign<T, U>(
        i: usize,
        candidates: &[alloc::vec::Vec<(usize, T, U)>],
        visited: &mut [bool],
        owner: &mut [Option<usize>],
    ) -> bool {
        for (j, _, _) in &candidates[i] {
            let j = *j;
            if visited[j] {
                continue;
            }
            visited[j] = true;
            if owner[j].is_none_or(|k| assign(k, candidates, visited, owner)) {
                owner[j] = Some(i);
                return true;
            }
        }
        false
    }

    let mut owner = alloc::vec![None; num_ref_values];
    for i in 0..candidates.len() {
        let mut visited = alloc::vec![false; num_ref_values];
        if !assign(i, candidates, &mut visited, &mut owner) {
            return None;
        }
    }

    let mut assignment = alloc::vec![0; candidates.len()];
    for (j, i) in owner.into_iter().enumerate() {
        if let Some(i) = i {
            assignment[i] = j;
        }
    }
    Some(assignment)
}

#[cfg(test)]
mod tests {
    use oak_attestation_verification_results::get_validity;
    use oak_digest::{Sha256, raw_to_hex_digest};
    use oak_proto_rust::oak::attestation::v1::{Event, MpmAttachment, MpmPackage};
    use oak_time::make_instant;
    use prost::Message;
    use prost_types::Any;
    use verify_endorsement::MPM_CLAIM_TYPE;

    use super::*;
    use crate::test_util;

    const TEST_TIME: Instant = Instant::from_unix_millis(1_000_000);

    /// Constructs an `oak::Validity` proto from two [`Instant`] values.
    fn make_expected_validity(not_before: Instant, not_after: Instant) -> Validity {
        Validity {
            not_before: Some(not_before.into_timestamp()),
            not_after: Some(not_after.into_timestamp()),
        }
    }

    /// Helper to encode a proto as a serialized [`Event`], the format expected
    /// by [`decode_event_proto`].
    fn encode_event_proto<M: Message>(type_url: &str, msg: &M) -> Vec<u8> {
        let event = Event {
            tag: String::new(),
            event: Some(Any { type_url: type_url.to_string(), value: msg.encode_to_vec() }),
        };
        event.encode_to_vec()
    }

    #[test]
    fn transparent_stage0_verify_skip_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            BinaryReferenceValue, KernelBinaryReferenceValue, SkipVerification, TextReferenceValue,
            binary_reference_value::Type as BrvType,
            kernel_binary_reference_value::Type as KbrvType, text_reference_value::Type as TrvType,
        };

        let skip_brv = BinaryReferenceValue { r#type: Some(BrvType::Skip(SkipVerification {})) };
        let skip_kbrv =
            KernelBinaryReferenceValue { r#type: Some(KbrvType::Skip(SkipVerification {})) };
        let skip_trv = TextReferenceValue { r#type: Some(TrvType::Skip(SkipVerification {})) };

        let measurements = Stage0TransparentMeasurements {
            setup_data_digest: vec![0u8; 32],
            kernel_measurement: vec![0u8; 32],
            ram_disk_digest: vec![0u8; 32],
            memory_map_digest: vec![0u8; 32],
            acpi_digest: vec![0u8; 32],
            kernel_cmdline_digest: vec![0u8; 32],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.Stage0TransparentMeasurements",
            &measurements,
        );
        let reference_values = KernelLayerReferenceValues {
            kernel: Some(skip_kbrv),
            kernel_cmd_line_text: Some(skip_trv),
            init_ram_fs: Some(skip_brv.clone()),
            memory_map: Some(skip_brv.clone()),
            acpi: Some(skip_brv),
        };
        let policy = TransparentStage0Policy::new(&reference_values);

        let result = policy.verify(TEST_TIME, &evidence, &Variant::default());

        let result = result.expect("verification should succeed");
        assert!(get_validity(&result).is_none(), "skip-only policy should not set validity");
    }

    #[test]
    fn transparent_layer1_verify_skip_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            BinaryReferenceValue, SkipVerification, binary_reference_value::Type as BrvType,
        };

        let skip_ref = BinaryReferenceValue { r#type: Some(BrvType::Skip(SkipVerification {})) };
        let event = CbLayer1TransparentEvent {
            runtime_agent_binary_measurement: vec![0u8; 32],
            userspace_measurement: vec![0u8; 32],
            ..Default::default()
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer1TransparentEvent",
            &event,
        );
        let reference_values = CbLayer1TransparentReferenceValues {
            runtime_agent_binary: Some(skip_ref.clone()),
            userspace: Some(skip_ref),
            ..Default::default()
        };
        let policy = TransparentLayer1Policy::new(&reference_values);

        let result = policy.verify(TEST_TIME, &evidence, &Variant::default());

        let result = result.expect("verification should succeed");
        assert!(get_validity(&result).is_none(), "skip-only policy should not set validity");
    }

    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_verify_multiple_packages_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, SkipVerification, mpm_reference_value::Type as MrvType,
        };

        let skip_ref = MpmReferenceValue { r#type: Some(MrvType::Skip(SkipVerification {})) };
        let event = CbLayer2TransparentEvent {
            packages: vec![
                MpmPackage { mpm_version_id: "other/2.0".into(), ..Default::default() },
                MpmPackage { mpm_version_id: "test/1.0".into(), ..Default::default() },
            ],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let (signing_key, _) = test_util::new_random_signing_keypair();

        use oak_proto_rust::oak::attestation::v1::MpmAttachment;
        use prost::Message;
        use verify_endorsement::MPM_CLAIM_TYPE;

        let mpm_attachment_1 = MpmAttachment {
            package_name: "other".into(),
            package_version: "other/2.0".into(),
            ..Default::default()
        };
        let end1 = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment_1.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );
        let mpm_attachment_2 = MpmAttachment {
            package_name: "test".into(),
            package_version: "test/1.0".into(),
            ..Default::default()
        };
        let end2 = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment_2.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );
        let layer2_end =
            CbLayer2TransparentEndorsement { binary_mpm: None, binary_mpms: vec![end1, end2] };
        let endorsement_variant: Variant = layer2_end.into();

        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![skip_ref.clone(), skip_ref],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(TEST_TIME, &evidence, &endorsement_variant);

        assert!(result.is_ok(), "Failed: {:?}", result.err().unwrap());
    }

    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_verify_no_packages_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, SkipVerification, mpm_reference_value::Type as MrvType,
        };

        let skip_ref = MpmReferenceValue { r#type: Some(MrvType::Skip(SkipVerification {})) };
        let event = CbLayer2TransparentEvent { packages: vec![] };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );
        let reference_values =
            CbLayer2TransparentReferenceValues { binary_mpm: Some(skip_ref), binary_mpms: vec![] };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(TEST_TIME, &evidence, &Variant::default());

        assert!(result.is_ok(), "{}", result.unwrap_err());
    }

    #[test]
    fn transparent_stage0_verify_with_signed_endorsement_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            KernelAttachment, SkipVerification, TextReferenceValue,
            text_reference_value::Type as TrvType,
        };
        use verify_endorsement::KERNEL_CLAIM_TYPE;

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let kernel_measurement = Sha256::from([1u8; 32]);
        let setup_data_digest = Sha256::from([2u8; 32]);
        let ram_disk_digest = Sha256::from([3u8; 32]);
        let memory_map_digest = Sha256::from([4u8; 32]);
        let acpi_digest = Sha256::from([5u8; 32]);

        let measurements = Stage0TransparentMeasurements {
            kernel_measurement: Vec::from(kernel_measurement),
            setup_data_digest: Vec::from(setup_data_digest),
            ram_disk_digest: Vec::from(ram_disk_digest),
            memory_map_digest: Vec::from(memory_map_digest),
            acpi_digest: Vec::from(acpi_digest),
            kernel_cmdline_digest: vec![0u8; 32],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.Stage0TransparentMeasurements",
            &measurements,
        );

        let kernel_attachment = KernelAttachment {
            image: Some(raw_to_hex_digest(&RawDigest {
                sha2_256: Vec::from(kernel_measurement),
                ..Default::default()
            })),
            setup_data: Some(raw_to_hex_digest(&RawDigest {
                sha2_256: Vec::from(setup_data_digest),
                ..Default::default()
            })),
            ..Default::default()
        };
        let kernel_signed = test_util::make_signed_endorsement_for_contents(
            &kernel_attachment.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![KERNEL_CLAIM_TYPE],
        );

        let init_ram_fs_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest { sha2_256: Vec::from(ram_disk_digest), ..Default::default() },
            not_before,
            not_after,
            &signing_key,
            vec![],
        );
        let memory_map_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest { sha2_256: Vec::from(memory_map_digest), ..Default::default() },
            not_before,
            not_after,
            &signing_key,
            vec![],
        );
        let acpi_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest { sha2_256: Vec::from(acpi_digest), ..Default::default() },
            not_before,
            not_after,
            &signing_key,
            vec![],
        );

        let kernel_endorsement = KernelEndorsement {
            kernel: Some(kernel_signed),
            init_ram_fs: Some(init_ram_fs_signed),
            memory_map: Some(memory_map_signed),
            acpi: Some(acpi_signed),
            ..Default::default()
        };
        let endorsement_variant: Variant = kernel_endorsement.into();

        // kernel_cmd_line_text is Skip because transparent measurements provide
        // a digest, not the raw command line.
        let skip_trv = TextReferenceValue { r#type: Some(TrvType::Skip(SkipVerification {})) };
        let reference_values = KernelLayerReferenceValues {
            kernel: Some(test_util::kernel_binary_reference_value_for_endorser_pk(public_key)),
            kernel_cmd_line_text: Some(skip_trv),
            init_ram_fs: Some(test_util::binary_reference_value_for_endorser_pk(public_key)),
            memory_map: Some(test_util::binary_reference_value_for_endorser_pk(public_key)),
            acpi: Some(test_util::binary_reference_value_for_endorser_pk(public_key)),
        };
        let policy = TransparentStage0Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        let result = result.expect("verification should succeed");
        let expected_validity = make_expected_validity(not_before, not_after);
        assert_eq!(get_validity(&result), Some(&expected_validity));
    }

    #[test]
    fn transparent_layer1_verify_with_signed_endorsement_succeeds() {
        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let runtime_agent_binary_measurement = Sha256::from([11u8; 32]);
        let userspace_measurement = Sha256::from([12u8; 32]);

        let event = CbLayer1TransparentEvent {
            runtime_agent_binary_measurement: Vec::from(runtime_agent_binary_measurement),
            userspace_measurement: Vec::from(userspace_measurement),
            ..Default::default()
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer1TransparentEvent",
            &event,
        );

        let runtime_agent_binary_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest {
                sha2_256: Vec::from(runtime_agent_binary_measurement),
                ..Default::default()
            },
            not_before,
            not_after,
            &signing_key,
            vec![],
        );
        let userspace_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest { sha2_256: Vec::from(userspace_measurement), ..Default::default() },
            not_before,
            not_after,
            &signing_key,
            vec![],
        );

        let layer1_endorsement = CbLayer1TransparentEndorsement {
            runtime_agent_binary: Some(runtime_agent_binary_signed),
            userspace: Some(userspace_signed),
            ..Default::default()
        };
        let endorsement_variant: Variant = layer1_endorsement.into();

        let ref_value = test_util::binary_reference_value_for_endorser_pk(public_key);
        let reference_values = CbLayer1TransparentReferenceValues {
            runtime_agent_binary: Some(ref_value.clone()),
            userspace: Some(ref_value),
            ..Default::default()
        };
        let policy = TransparentLayer1Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        let result = result.expect("verification should succeed");
        let expected_validity = make_expected_validity(not_before, not_after);
        assert_eq!(get_validity(&result), Some(&expected_validity));
    }

    /// When endorsements carry different validity windows, the result should
    /// contain the intersection: the latest not_before and the earliest
    /// not_after.
    #[test]
    fn transparent_layer1_validity_is_intersection_of_endorsement_windows() {
        let runtime_not_before = make_instant!("2025-08-01T00:00:00Z");
        let runtime_not_after = make_instant!("2025-12-01T00:00:00Z");
        let userspace_not_before = make_instant!("2025-09-15T00:00:00Z");
        let userspace_not_after = make_instant!("2025-11-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let runtime_agent_binary_measurement = Sha256::from([11u8; 32]);
        let userspace_measurement = Sha256::from([12u8; 32]);

        let event = CbLayer1TransparentEvent {
            runtime_agent_binary_measurement: Vec::from(runtime_agent_binary_measurement),
            userspace_measurement: Vec::from(userspace_measurement),
            ..Default::default()
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer1TransparentEvent",
            &event,
        );

        let runtime_agent_binary_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest {
                sha2_256: Vec::from(runtime_agent_binary_measurement),
                ..Default::default()
            },
            runtime_not_before,
            runtime_not_after,
            &signing_key,
            vec![],
        );
        let userspace_signed = test_util::make_signed_endorsement_for_digest(
            &RawDigest { sha2_256: Vec::from(userspace_measurement), ..Default::default() },
            userspace_not_before,
            userspace_not_after,
            &signing_key,
            vec![],
        );

        let layer1_endorsement = CbLayer1TransparentEndorsement {
            runtime_agent_binary: Some(runtime_agent_binary_signed),
            userspace: Some(userspace_signed),
            ..Default::default()
        };
        let endorsement_variant: Variant = layer1_endorsement.into();

        let ref_value = test_util::binary_reference_value_for_endorser_pk(public_key);
        let reference_values = CbLayer1TransparentReferenceValues {
            runtime_agent_binary: Some(ref_value.clone()),
            userspace: Some(ref_value),
            ..Default::default()
        };
        let policy = TransparentLayer1Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        let result = result.expect("verification should succeed");
        // Intersection: max(not_before) = 2025-09-15, min(not_after) =
        // 2025-11-01.
        let expected_validity = make_expected_validity(userspace_not_before, userspace_not_after);
        assert_eq!(get_validity(&result), Some(&expected_validity));
    }

    #[test]
    fn transparent_layer1_verify_with_empty_endorsement_fails() {
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (_signing_key, public_key) = test_util::new_random_signing_keypair();

        let event = CbLayer1TransparentEvent {
            runtime_agent_binary_measurement: vec![11u8; 32],
            userspace_measurement: vec![12u8; 32],
            ..Default::default()
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer1TransparentEvent",
            &event,
        );

        let ref_value = test_util::binary_reference_value_for_endorser_pk(public_key);
        let reference_values = CbLayer1TransparentReferenceValues {
            runtime_agent_binary: Some(ref_value.clone()),
            userspace: Some(ref_value),
            ..Default::default()
        };
        let policy = TransparentLayer1Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &Variant::default());

        assert!(result.is_err());
    }

    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_verify_with_signed_endorsement_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, mpm_reference_value::Type as MrvType,
        };

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let mpm_attachment = MpmAttachment {
            package_name: "test_pkg".into(),
            package_version: "test/1.0".into(),
            ..Default::default()
        };
        let binary_mpm_signed = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );

        let event = CbLayer2TransparentEvent {
            packages: vec![
                MpmPackage { mpm_version_id: "test/1.0".into(), ..Default::default() },
                MpmPackage { mpm_version_id: "test/1.0".into(), ..Default::default() },
            ],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        let layer2_endorsement = CbLayer2TransparentEndorsement {
            binary_mpm: None,
            binary_mpms: vec![binary_mpm_signed.clone(), binary_mpm_signed],
        };
        let endorsement_variant: Variant = layer2_endorsement.into();

        let endorsement_rv = test_util::endorsement_reference_value(public_key);
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![
                MpmReferenceValue { r#type: Some(MrvType::Endorsement(endorsement_rv.clone())) },
                MpmReferenceValue { r#type: Some(MrvType::Endorsement(endorsement_rv)) },
            ],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        let result = result.expect("verification should succeed");
        let expected_validity = make_expected_validity(not_before, not_after);
        assert_eq!(get_validity(&result), Some(&expected_validity));
    }

    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_verify_signed_endorsement_not_present_fails() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, mpm_reference_value::Type as MrvType,
        };

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let mpm_attachment = MpmAttachment {
            package_name: "test_pkg".into(),
            package_version: "endorsed/2.0".into(),
            ..Default::default()
        };
        let binary_mpm_signed = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );

        let layer2_endorsement = CbLayer2TransparentEndorsement {
            binary_mpm: Some(binary_mpm_signed),
            binary_mpms: vec![],
        };
        let endorsement_variant: Variant = layer2_endorsement.into();

        let event = CbLayer2TransparentEvent {
            packages: vec![MpmPackage {
                mpm_version_id: "not_endorsed/1.0".into(),
                ..Default::default()
            }],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        let endorsement_rv = test_util::endorsement_reference_value(public_key);
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: Some(MpmReferenceValue {
                r#type: Some(MrvType::Endorsement(endorsement_rv)),
            }),
            binary_mpms: vec![],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        assert!(result.is_err());
    }

    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_verify_partial_match_fails() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, mpm_reference_value::Type as MrvType,
        };

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let mpm_attachment = MpmAttachment {
            package_name: "test_pkg".into(),
            package_version: "test/1.0".into(),
            ..Default::default()
        };
        let binary_mpm_signed = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );

        // One package matches the endorsement, but the other does not.
        let event = CbLayer2TransparentEvent {
            packages: vec![
                MpmPackage { mpm_version_id: "test/1.0".into(), ..Default::default() },
                MpmPackage { mpm_version_id: "unendorsed/2.0".into(), ..Default::default() },
            ],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        let layer2_endorsement = CbLayer2TransparentEndorsement {
            binary_mpm: None,
            // The second endorsement is duplicate, so it won't match
            // "unendorsed/2.0"
            binary_mpms: vec![binary_mpm_signed.clone(), binary_mpm_signed],
        };
        let endorsement_variant: Variant = layer2_endorsement.into();

        let endorsement_rv = test_util::endorsement_reference_value(public_key);
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![
                MpmReferenceValue { r#type: Some(MrvType::Endorsement(endorsement_rv.clone())) },
                MpmReferenceValue { r#type: Some(MrvType::Endorsement(endorsement_rv)) },
            ],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        assert!(result.is_err());
    }

    /// When `binary_mpms` is set in the reference values, it takes precedence
    /// over `binary_mpm` for both the reference values and the endorsement.
    /// Here the `binary_mpm` ref value requires an endorsement from a key that
    /// is not provided, so it would fail on its own; the `binary_mpms` skip ref
    /// value succeeds.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_binary_mpms_takes_precedence_over_binary_mpm_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, SkipVerification, mpm_reference_value::Type as MrvType,
        };

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, _unused_key) = test_util::new_random_signing_keypair();
        let (_other_key, other_public_key) = test_util::new_random_signing_keypair();

        let mpm_attachment = MpmAttachment {
            package_name: "test_pkg".into(),
            package_version: "test/1.0".into(),
            ..Default::default()
        };
        let binary_mpm_signed = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );

        let event = CbLayer2TransparentEvent {
            packages: vec![MpmPackage { mpm_version_id: "test/1.0".into(), ..Default::default() }],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        // binary_mpms is set in the endorsement; binary_mpm is also set but
        // will be ignored because binary_mpms takes precedence.
        let layer2_endorsement = CbLayer2TransparentEndorsement {
            binary_mpm: Some(binary_mpm_signed.clone()),
            binary_mpms: vec![binary_mpm_signed],
        };
        let endorsement_variant: Variant = layer2_endorsement.into();

        // binary_mpms ref value uses Skip (always passes); binary_mpm ref value
        // requires endorsement from other_public_key which is not provided—it
        // would fail if it were consulted.
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: Some(MpmReferenceValue {
                r#type: Some(MrvType::Endorsement(test_util::endorsement_reference_value(
                    other_public_key,
                ))),
            }),
            binary_mpms: vec![MpmReferenceValue {
                r#type: Some(MrvType::Skip(SkipVerification {})),
            }],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        assert!(result.is_ok(), "Failed: {:?}", result.err().unwrap());
    }

    /// When `binary_mpms` is set in the reference values, the endorsement's
    /// `binary_mpm` field is ignored—only `binary_mpms` in the endorsement is
    /// consulted. Here `endorsement.binary_mpms` is empty while
    /// `endorsement.binary_mpm` is populated. Because the ref value uses Skip,
    /// the missing endorsement is padded with a default and verification
    /// succeeds.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_binary_mpms_in_ref_ignores_endorsement_binary_mpm_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, SkipVerification, mpm_reference_value::Type as MrvType,
        };

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, _) = test_util::new_random_signing_keypair();

        let mpm_attachment = MpmAttachment {
            package_name: "test_pkg".into(),
            package_version: "test/1.0".into(),
            ..Default::default()
        };
        let binary_mpm_signed = test_util::make_signed_endorsement_for_contents(
            &mpm_attachment.encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );

        let event = CbLayer2TransparentEvent {
            packages: vec![MpmPackage { mpm_version_id: "test/1.0".into(), ..Default::default() }],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        // binary_mpm is populated but binary_mpms is empty—the policy must not
        // fall back to binary_mpm because ref_values.binary_mpms is set.
        let layer2_endorsement = CbLayer2TransparentEndorsement {
            binary_mpm: Some(binary_mpm_signed),
            binary_mpms: vec![],
        };
        let endorsement_variant: Variant = layer2_endorsement.into();

        // ref_values.binary_mpms has one entry (Skip), so the binary_mpms path
        // is taken. The endorsement's binary_mpms is empty, but because the ref
        // value is Skip the missing endorsement is padded with a default and
        // verification succeeds—the binary_mpm endorsement field is still
        // ignored.
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![MpmReferenceValue {
                r#type: Some(MrvType::Skip(SkipVerification {})),
            }],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        assert!(result.is_ok(), "Failed: {:?}", result.err().unwrap());
    }

    /// When a Skip reference value is used for every entry in `binary_mpms` and
    /// no endorsements are provided at all, verification should succeed: the
    /// policy pads the (empty) endorsement list with defaults and Skip never
    /// inspects them.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_skip_ref_values_with_no_endorsements_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, SkipVerification, mpm_reference_value::Type as MrvType,
        };

        let skip_ref = MpmReferenceValue { r#type: Some(MrvType::Skip(SkipVerification {})) };
        let event = CbLayer2TransparentEvent {
            packages: vec![
                MpmPackage { mpm_version_id: "pkg_a/1.0".into(), ..Default::default() },
                MpmPackage { mpm_version_id: "pkg_b/2.0".into(), ..Default::default() },
            ],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        // No endorsements provided at all—the caller relies entirely on Skip.
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![skip_ref.clone(), skip_ref],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(TEST_TIME, &evidence, &Variant::default());

        let result = result.expect("verification should succeed");
        assert!(get_validity(&result).is_none(), "skip-only policy should not set validity");
    }

    /// A `Skip` reference value is consumed by a single package: it cannot
    /// satisfy a second package that no other reference value accepts.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_skip_ref_value_does_not_cover_other_packages_fails() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, MpmVersionIds, SkipVerification,
            mpm_reference_value::Type as MrvType,
        };

        let event = CbLayer2TransparentEvent {
            packages: vec![
                MpmPackage { mpm_version_id: "unpinned/9.9".into(), ..Default::default() },
                MpmPackage { mpm_version_id: "pkg_b/2.0".into(), ..Default::default() },
            ],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        // The first package is pinned to a specific version, the second is
        // skipped.
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![
                MpmReferenceValue {
                    r#type: Some(MrvType::Versions(MpmVersionIds {
                        versions: vec!["pkg_a/1.0".into()],
                    })),
                },
                MpmReferenceValue { r#type: Some(MrvType::Skip(SkipVerification {})) },
            ],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result =
            policy.verify_with_strict_ref_values(TEST_TIME, &evidence, &Variant::default());

        assert!(result.is_err(), "the pinned package must not be satisfied by the Skip entry");
    }

    /// Every reference value must be appraised: a prover cannot drop a package
    /// and have the remaining one stand in for the missing reference value.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_fewer_packages_than_ref_values_fails() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, MpmVersionIds, mpm_reference_value::Type as MrvType,
        };

        let event = CbLayer2TransparentEvent {
            packages: vec![MpmPackage { mpm_version_id: "pkg_a/1.0".into(), ..Default::default() }],
        };
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        );

        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![
                MpmReferenceValue {
                    r#type: Some(MrvType::Versions(MpmVersionIds {
                        versions: vec!["pkg_a/1.0".into()],
                    })),
                },
                MpmReferenceValue {
                    r#type: Some(MrvType::Versions(MpmVersionIds {
                        versions: vec!["pkg_b/2.0".into()],
                    })),
                },
            ],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result =
            policy.verify_with_strict_ref_values(TEST_TIME, &evidence, &Variant::default());

        assert!(result.is_err(), "a missing package must not pass verification");
    }

    fn versions_ref_value(
        version: &str,
    ) -> oak_proto_rust::oak::attestation::v1::MpmReferenceValue {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, MpmVersionIds, mpm_reference_value::Type as MrvType,
        };
        MpmReferenceValue {
            r#type: Some(MrvType::Versions(MpmVersionIds { versions: vec![version.into()] })),
        }
    }

    fn layer2_evidence(versions: &[&str]) -> Vec<u8> {
        let event = CbLayer2TransparentEvent {
            packages: versions
                .iter()
                .map(|v| MpmPackage { mpm_version_id: (*v).into(), ..Default::default() })
                .collect(),
        };
        encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.CbLayer2TransparentEvent",
            &event,
        )
    }

    /// The packages may be reported in any order relative to the reference
    /// values.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_packages_out_of_order_succeeds() {
        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![versions_ref_value("pkg_a/1.0"), versions_ref_value("pkg_b/2.0")],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);
        let evidence = layer2_evidence(&["pkg_b/2.0", "pkg_a/1.0"]);

        let result =
            policy.verify_with_strict_ref_values(TEST_TIME, &evidence, &Variant::default());

        assert!(result.is_ok(), "out-of-order packages should verify: {result:?}");
    }

    /// A package accepted by a `Skip` entry gives it up when another package
    /// is only accepted by that entry.
    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_skip_reassigned_to_unpinned_package_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, SkipVerification, mpm_reference_value::Type as MrvType,
        };

        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![
                MpmReferenceValue { r#type: Some(MrvType::Skip(SkipVerification {})) },
                versions_ref_value("pkg_a/1.0"),
            ],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);
        let evidence = layer2_evidence(&["pkg_a/1.0", "pkg_b/2.0"]);

        let result =
            policy.verify_with_strict_ref_values(TEST_TIME, &evidence, &Variant::default());

        assert!(result.is_ok(), "a one-to-one matching exists: {result:?}");
    }

    #[test]
    #[allow(deprecated)]
    fn transparent_layer2_verify_single_ref_value_covers_multiple_packages_succeeds() {
        use oak_proto_rust::oak::attestation::v1::{
            MpmReferenceValue, mpm_reference_value::Type as MrvType,
        };

        let not_before = make_instant!("2025-09-01T00:00:00Z");
        let not_after = make_instant!("2025-12-01T00:00:00Z");
        let verify_time = make_instant!("2025-10-15T00:00:00Z");
        let (signing_key, public_key) = test_util::new_random_signing_keypair();

        let end1 = test_util::make_signed_endorsement_for_contents(
            &MpmAttachment {
                package_name: "pkg_a".into(),
                package_version: "pkg_a/1.0".into(),
                ..Default::default()
            }
            .encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );
        let end2 = test_util::make_signed_endorsement_for_contents(
            &MpmAttachment {
                package_name: "pkg_b".into(),
                package_version: "pkg_b/2.0".into(),
                ..Default::default()
            }
            .encode_to_vec(),
            not_before,
            not_after,
            &signing_key,
            vec![MPM_CLAIM_TYPE],
        );

        let evidence = layer2_evidence(&["pkg_a/1.0", "pkg_b/2.0"]);
        let endorsement_variant: Variant =
            CbLayer2TransparentEndorsement { binary_mpm: None, binary_mpms: vec![end1, end2] }
                .into();

        let reference_values = CbLayer2TransparentReferenceValues {
            binary_mpm: None,
            binary_mpms: vec![MpmReferenceValue {
                r#type: Some(MrvType::Endorsement(test_util::endorsement_reference_value(
                    public_key,
                ))),
            }],
        };
        let policy = TransparentLayer2Policy::new(&reference_values);

        let result = policy.verify(verify_time, &evidence, &endorsement_variant);

        let result = result.expect("verification should succeed");
        let expected_validity = make_expected_validity(not_before, not_after);
        assert_eq!(get_validity(&result), Some(&expected_validity));
    }

    fn all_skip_kernel_layer_reference_values() -> KernelLayerReferenceValues {
        use oak_proto_rust::oak::attestation::v1::{
            KernelBinaryReferenceValue, SkipVerification, TextReferenceValue,
            binary_reference_value::Type as BrvType,
            kernel_binary_reference_value::Type as KbrvType, text_reference_value::Type as TrvType,
        };

        let skip_brv = BinaryReferenceValue { r#type: Some(BrvType::Skip(SkipVerification {})) };
        let skip_kbrv =
            KernelBinaryReferenceValue { r#type: Some(KbrvType::Skip(SkipVerification {})) };
        let skip_trv = TextReferenceValue { r#type: Some(TrvType::Skip(SkipVerification {})) };
        KernelLayerReferenceValues {
            kernel: Some(skip_kbrv),
            kernel_cmd_line_text: Some(skip_trv),
            init_ram_fs: Some(skip_brv.clone()),
            memory_map: Some(skip_brv.clone()),
            acpi: Some(skip_brv),
        }
    }

    fn make_tdx_root_transparent_event(tag: &str, type_url: &str, value: Vec<u8>) -> Vec<u8> {
        Event { tag: tag.to_string(), event: Some(Any { type_url: type_url.to_string(), value }) }
            .encode_to_vec()
    }

    #[test]
    fn tdx_root_transparent_verify_all_skip_succeeds() {
        let reference_values = all_skip_kernel_layer_reference_values();
        let policy = TdxRootTransparentPolicy::new(&reference_values);
        let evidence =
            make_tdx_root_transparent_event("tdxRootTransparent", EMPTY_TYPE_URL, vec![]);

        let empty_result = policy
            .verify(TEST_TIME, &evidence, &Variant::default())
            .expect("empty endorsement should succeed");
        assert!(get_validity(&empty_result).is_none());

        let kernel_endorsement: Variant = KernelEndorsement::default().into();
        let kernel_result = policy
            .verify(TEST_TIME, &evidence, &kernel_endorsement)
            .expect("KernelEndorsement should succeed");
        assert!(get_validity(&kernel_result).is_none());
    }

    #[test]
    fn tdx_root_transparent_wrong_tag_fails() {
        let policy = TdxRootTransparentPolicy::new(&all_skip_kernel_layer_reference_values());
        let evidence = make_tdx_root_transparent_event("Stage0", EMPTY_TYPE_URL, vec![]);

        let err = policy.verify(TEST_TIME, &evidence, &Variant::default()).unwrap_err();
        assert!(format!("{err:#}").contains("unexpected event tag"), "unexpected error: {err:#}");
    }

    #[test]
    fn tdx_root_transparent_missing_inner_event_fails() {
        let policy = TdxRootTransparentPolicy::new(&all_skip_kernel_layer_reference_values());
        let evidence = Event { tag: "tdxRootTransparent".to_string(), event: None }.encode_to_vec();

        let err = policy.verify(TEST_TIME, &evidence, &Variant::default()).unwrap_err();
        assert!(
            format!("{err:#}").contains("no event found in the `event` field"),
            "unexpected error: {err:#}"
        );
    }

    #[test]
    fn tdx_root_transparent_wrong_type_url_fails() {
        let policy = TdxRootTransparentPolicy::new(&all_skip_kernel_layer_reference_values());
        let evidence = encode_event_proto(
            "type.googleapis.com/oak.attestation.v1.Stage0TransparentMeasurements",
            &Stage0TransparentMeasurements::default(),
        );
        // Set tag to tdxRootTransparent while keeping
        // Stage0TransparentMeasurements.
        let mut event = Event::decode(evidence.as_slice()).unwrap();
        event.tag = "tdxRootTransparent".to_string();

        let err =
            policy.verify(TEST_TIME, &event.encode_to_vec(), &Variant::default()).unwrap_err();
        assert!(
            format!("{err:#}").contains(
                "expected message with type url: type.googleapis.com/google.protobuf.Empty"
            ),
            "unexpected error: {err:#}"
        );
    }

    #[test]
    fn tdx_root_transparent_non_empty_or_corrupt_payload_fails() {
        let policy = TdxRootTransparentPolicy::new(&all_skip_kernel_layer_reference_values());

        // Valid protobuf unknown field bytes in Empty must still be rejected.
        let proto_bytes_evidence =
            make_tdx_root_transparent_event("tdxRootTransparent", EMPTY_TYPE_URL, vec![0x08, 0x01]);
        let err = policy.verify(TEST_TIME, &proto_bytes_evidence, &Variant::default()).unwrap_err();
        assert!(format!("{err:#}").contains("expected empty payload"), "unexpected error: {err:#}");

        // Trailing garbage inside Any.value must be rejected by protobuf
        // decoding.
        let garbage_evidence =
            make_tdx_root_transparent_event("tdxRootTransparent", EMPTY_TYPE_URL, vec![0xff]);
        let err = policy.verify(TEST_TIME, &garbage_evidence, &Variant::default()).unwrap_err();
        assert!(
            format!("{err:#}").contains("couldn't decode `google.protobuf.Any`"),
            "unexpected error: {err:#}"
        );

        // Corrupt outer Event bytes must fail decoding.
        let err = policy.verify(TEST_TIME, &[0xff, 0xff], &Variant::default()).unwrap_err();
        assert!(format!("{err:#}").contains("failed to decode event"), "unexpected error: {err:#}");
    }

    #[test]
    fn tdx_root_transparent_wrong_endorsement_type_fails() {
        use oak_proto_rust::oak::attestation::v1::SystemEndorsement;

        let policy = TdxRootTransparentPolicy::new(&all_skip_kernel_layer_reference_values());
        let evidence =
            make_tdx_root_transparent_event("tdxRootTransparent", EMPTY_TYPE_URL, vec![]);
        let wrong_endorsement: Variant = SystemEndorsement::default().into();

        let err = policy.verify(TEST_TIME, &evidence, &wrong_endorsement).unwrap_err();
        assert!(format!("{err:#}").contains("unexpected variant ID"), "unexpected error: {err:#}");
    }

    #[test]
    fn tdx_root_transparent_missing_or_non_skip_fields_fail() {
        use oak_proto_rust::oak::attestation::v1::{
            Digests, KernelBinaryReferenceValue, KernelDigests, StringLiterals, TextReferenceValue,
            binary_reference_value::Type as BrvType,
            kernel_binary_reference_value::Type as KbrvType, text_reference_value::Type as TrvType,
        };

        let evidence =
            make_tdx_root_transparent_event("tdxRootTransparent", EMPTY_TYPE_URL, vec![]);
        let non_skip_brv = BinaryReferenceValue {
            r#type: Some(BrvType::Digests(Digests { digests: vec![RawDigest::default()] })),
        };
        let non_skip_kbrv = KernelBinaryReferenceValue {
            r#type: Some(KbrvType::Digests(KernelDigests::default())),
        };
        let non_skip_trv = TextReferenceValue {
            r#type: Some(TrvType::StringLiterals(StringLiterals {
                value: vec!["console=ttyS0".to_string()],
            })),
        };
        let assert_fails = |field: &str, rvs: KernelLayerReferenceValues| {
            let err = TdxRootTransparentPolicy::new(&rvs)
                .verify(TEST_TIME, &evidence, &Variant::default())
                .unwrap_err();
            assert!(
                format!("{err:#}").contains(&format!("for {field}")),
                "{field} unexpected error: {err:#}"
            );
        };
        let with_rvs = |mutate: &dyn Fn(&mut KernelLayerReferenceValues)| {
            let mut r = all_skip_kernel_layer_reference_values();
            mutate(&mut r);
            r
        };

        for k in [None, Some(KernelBinaryReferenceValue::default()), Some(non_skip_kbrv)] {
            assert_fails("kernel", with_rvs(&|r| r.kernel = k.clone()));
        }
        for t in [None, Some(TextReferenceValue::default()), Some(non_skip_trv)] {
            assert_fails("kernel_cmd_line_text", with_rvs(&|r| r.kernel_cmd_line_text = t.clone()));
        }
        for v in [None, Some(BinaryReferenceValue::default()), Some(non_skip_brv)] {
            assert_fails("init_ram_fs", with_rvs(&|r| r.init_ram_fs = v.clone()));
            assert_fails("memory_map", with_rvs(&|r| r.memory_map = v.clone()));
            assert_fails("acpi", with_rvs(&|r| r.acpi = v.clone()));
        }
    }
}
