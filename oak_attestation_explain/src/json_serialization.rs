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

//! Code to serialize attestation proto messages to JSON, in order to make them
//! human readable. This code is manually maintained for each struct, for two
//! reasons:
//! - to customize output to make it more readable, e.g. if the proto message is
//!   convoluted or to print binary digests as hex;
//! - a mix of lack of official proto support in rust and idiosyncracies of the
//!   bazel build system make it exceedingly difficult to auto-generated JSON
//!   mappings.
//!
//! Unfortunately this means that when these structs are updated, these bindings
//! will also need to be updated. Since the functions in this mod exhaustively
//! destructure each struct, the rust compiler ensures that they serialize all
//! properties, even as new ones are added.
//!
//! This implementation serializes these structs to [`serde_json::Value`], even
//! though in this crate they are eventually converted to yaml. The reason for
//! this is that [`serde_json`] implements a macro that makes this code a lot
//! more maintainable.

use oak_proto_rust::oak::{
    RawDigest,
    attestation::v1::{
        ApplicationLayerData, ApplicationLayerReferenceValues, ContainerLayerData,
        ContainerLayerReferenceValues, ExtractedEvidence, KernelLayerData,
        KernelLayerReferenceValues, OakContainersData, OakContainersReferenceValues,
        OakRestrictedKernelData, OakRestrictedKernelReferenceValues, ReferenceValues,
        RootLayerData, RootLayerReferenceValues, SystemLayerData, SystemLayerReferenceValues, *,
    },
};
use prost_types::{Duration, Timestamp};

macro_rules! json {
    ($($json:tt)+) => {{
        let value = serde_json::json!($($json)+);
        match value {
            serde_json::Value::Object(mut map) => {
                // If a field on the struct is [`None`], it gets serialized as null in JSON.
                // For readability we can omit these null values, as null is the default value.
                map.retain(|_, v| !v.is_null());
                serde_json::Value::Object(map)
            },
            _ => value,
        }
    }};
}

pub fn serialize_root_layer_data(instance: &RootLayerData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let RootLayerData { report } = instance;
    match report {
        Some(root_layer_data::Report::SevSnp(instance)) => {
            json!({ "sev_snp": serialize_amd_attestation_report(instance) })
        }
        Some(root_layer_data::Report::Tdx(instance)) => {
            json!({ "tdx": serialize_intel_tdx_attestation_report(instance) })
        }
        Some(root_layer_data::Report::Fake(instance)) => {
            json!({ "fake": serialize_fake_attestation_report(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_amd_attestation_report(instance: &AmdAttestationReport) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let AmdAttestationReport {
        report_data,
        current_tcb,
        reported_tcb,
        debug,
        initial_measurement,
        product,
        hardware_id,
        vmpl,
        alias_check_complete,
        launch_mit_vector,
        current_mit_vector,
    } = instance;

    json!({
        "report_data": hex::encode(report_data),
        "current_tcb":  current_tcb.as_ref().map(serialize_tcb_version),
        "reported_tcb":  reported_tcb.as_ref().map(serialize_tcb_version),
        "debug": debug,
        "initial_measurement": hex::encode(initial_measurement),
        "product": product,
        "hardware_id": hex::encode(hardware_id),
        "vmpl": vmpl,
        "alias_check_complete": alias_check_complete,
        "launch_mit_vector": launch_mit_vector,
        "current_mit_vector": current_mit_vector,
    })
}

pub fn serialize_intel_tdx_attestation_report(
    instance: &IntelTdxAttestationReport,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let IntelTdxAttestationReport {
        report_data,
        tee_tcb_svn,
        debug,
        mr_td,
        hardware_id,
        cpu_svn,
        pce_svn,
        qe_cpu_svn,
        qe_isv_svn,
    } = instance;

    json!({
        "report_data": hex::encode(report_data),
        "tee_tcb_svn": tee_tcb_svn.as_ref().map(serialize_tdx_tcb_svn),
        "debug": debug,
        "mr_td": hex::encode(mr_td),
        "hardware_id": hex::encode(hardware_id),
        "cpu_svn": hex::encode(cpu_svn),
        "pce_svn": pce_svn,
        "qe_cpu_svn": hex::encode(qe_cpu_svn),
        "qe_isv_svn": qe_isv_svn,
    })
}

pub fn serialize_fake_attestation_report(instance: &FakeAttestationReport) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let FakeAttestationReport { report_data } = instance;

    json!({
        "report_data": hex::encode(report_data),
    })
}

pub fn serialize_kernel_layer_data(instance: &KernelLayerData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let KernelLayerData {
        kernel_image,
        kernel_setup_data,
        kernel_raw_cmd_line,
        init_ram_fs,
        memory_map,
        acpi,
    } = instance;

    json!({
        "kernel_image": kernel_image.as_ref().map(serialize_raw_digest),
        "kernel_setup_data": kernel_setup_data.as_ref().map(serialize_raw_digest),
        "kernel_raw_cmd_line": kernel_raw_cmd_line,
        "init_ram_fs": init_ram_fs.as_ref().map(serialize_raw_digest),
        "memory_map": memory_map.as_ref().map(serialize_raw_digest),
        "acpi": acpi.as_ref().map(serialize_raw_digest),
    })
}

pub fn serialize_application_layer_data(instance: &ApplicationLayerData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let ApplicationLayerData { binary, config } = instance;

    json!({
        "binary": binary.as_ref().map(serialize_raw_digest),
        "config": config.as_ref().map(serialize_raw_digest),
    })
}

pub fn serialize_system_layer_data(instance: &SystemLayerData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let SystemLayerData { system_image } = instance;

    json!({
        "system_image": system_image.as_ref().map(serialize_raw_digest),
    })
}

pub fn serialize_container_layer_data(instance: &ContainerLayerData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let ContainerLayerData {
        bundle,
        config,
        hybrid_encryption_public_key,
        signing_public_key,
        session_binding_public_key,
    } = instance;

    json!({
        "bundle":  bundle.as_ref().map(serialize_raw_digest),
        "config": config.as_ref().map(serialize_raw_digest),
        "hybrid_encryption_public_key": hybrid_encryption_public_key,
        "signing_public_key": signing_public_key,
        "session_binding_public_key": session_binding_public_key,
    })
}

pub fn serialize_event_data(instance: &EventData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let EventData { event } = instance;

    json!({
        "event": event.as_ref().map(serialize_raw_digest),
    })
}

pub fn serialize_oak_restricted_kernel_data(
    instance: &OakRestrictedKernelData,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let OakRestrictedKernelData { root_layer, kernel_layer, application_layer } = instance;

    json!({
        "root_layer":  root_layer.as_ref().map(serialize_root_layer_data),
        "kernel_layer":  kernel_layer.as_ref().map(serialize_kernel_layer_data),
        "application_layer": application_layer.as_ref().map(serialize_application_layer_data),
    })
}

pub fn serialize_oak_containers_data(instance: &OakContainersData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let OakContainersData { root_layer, kernel_layer, system_layer, container_layer } = instance;

    json!({
        "root_layer": root_layer.as_ref().map(serialize_root_layer_data),
        "kernel_layer": kernel_layer.as_ref().map(serialize_kernel_layer_data),
        "system_layer": system_layer.as_ref().map(serialize_system_layer_data),
        "container_layer": container_layer.as_ref().map(serialize_container_layer_data),
    })
}

pub fn serialize_cb_data(instance: &CbData) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let CbData { root_layer, layers } = instance;

    json!({
        "root_layer": root_layer.as_ref().map(serialize_root_layer_data),
        "layers": layers.iter().map(serialize_event_data).collect::<Vec<_>>(),
    })
}

pub fn serialize_oak_standalone_data(instance: &OakStandaloneData) -> serde_json::Value {
    let OakStandaloneData {} = instance;

    json!({})
}

pub fn serialize_extracted_evidence(instance: &ExtractedEvidence) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let ExtractedEvidence { evidence_values, encryption_public_key, signing_public_key } = instance;

    match evidence_values {
        Some(extracted_evidence::EvidenceValues::OakRestrictedKernel(instance)) => {
            json!({ "oak_restricted_kernel": serialize_oak_restricted_kernel_data(instance) })
        }
        Some(extracted_evidence::EvidenceValues::OakContainers(instance)) => {
            json!({ "oak_containers": serialize_oak_containers_data(instance) })
        }
        #[allow(deprecated)]
        Some(extracted_evidence::EvidenceValues::Cb(instance)) => {
            json!({ "cb": serialize_cb_data(instance) })
        }
        Some(extracted_evidence::EvidenceValues::Standalone(instance)) => {
            json!({
                "encryption_public_key": hex::encode(encryption_public_key),
                "signing_public_key": hex::encode(signing_public_key),
                "standalone": serialize_oak_standalone_data(instance)
            })
        }
        None => json!(null),
    }
}

pub fn serialize_tcb_version(instance: &TcbVersion) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let TcbVersion { boot_loader, tee, snp, microcode, fmc } = instance;
    json!({
        "boot_loader": boot_loader,
        "tee": tee,
        "snp": snp,
        "microcode": microcode,
        "fmc": fmc,
    })
}

pub fn serialize_tdx_tcb_svn(instance: &TdxTcbSvn) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let TdxTcbSvn {
        svn_0,
        svn_1,
        svn_2,
        svn_3,
        svn_4,
        svn_5,
        svn_6,
        svn_7,
        svn_8,
        svn_9,
        svn_10,
        svn_11,
        svn_12,
        svn_13,
        svn_14,
        svn_15,
    } = instance;
    json!({
        "svn_0": svn_0,
        "svn_1": svn_1,
        "svn_2": svn_2,
        "svn_3": svn_3,
        "svn_4": svn_4,
        "svn_5": svn_5,
        "svn_6": svn_6,
        "svn_7": svn_7,
        "svn_8": svn_8,
        "svn_9": svn_9,
        "svn_10": svn_10,
        "svn_11": svn_11,
        "svn_12": svn_12,
        "svn_13": svn_13,
        "svn_14": svn_14,
        "svn_15": svn_15,
    })
}

pub fn serialize_raw_digest(instance: &RawDigest) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let RawDigest {
        psha2,
        #[allow(deprecated)]
        sha1,
        sha2_256,
        sha2_512,
        sha3_512,
        sha3_384,
        sha3_256,
        sha3_224,
        sha2_384,
    } = instance;

    let mut map = serde_json::Map::new();

    if !psha2.is_empty() {
        map.insert("psha2".to_string(), json!(hex::encode(psha2)));
    }
    if !sha1.is_empty() {
        map.insert("sha1".to_string(), json!(hex::encode(sha1)));
    }
    if !sha2_256.is_empty() {
        map.insert("sha2_256".to_string(), json!(hex::encode(sha2_256)));
    }
    if !sha2_512.is_empty() {
        map.insert("sha2_512".to_string(), json!(hex::encode(sha2_512)));
    }
    if !sha3_512.is_empty() {
        map.insert("sha3_512".to_string(), json!(hex::encode(sha3_512)));
    }
    if !sha3_384.is_empty() {
        map.insert("sha3_384".to_string(), json!(hex::encode(sha3_384)));
    }
    if !sha3_256.is_empty() {
        map.insert("sha3_256".to_string(), json!(hex::encode(sha3_256)));
    }
    if !sha3_224.is_empty() {
        map.insert("sha3_224".to_string(), json!(hex::encode(sha3_224)));
    }
    if !sha2_384.is_empty() {
        map.insert("sha2_384".to_string(), json!(hex::encode(sha2_384)));
    }

    serde_json::Value::Object(map)
}

pub fn serialize_skip_verification(instance: &SkipVerification) -> serde_json::Value {
    let SkipVerification {} = instance;
    json!({})
}

fn serialize_verifying_key(instance: &VerifyingKey) -> serde_json::Value {
    let VerifyingKey { r#type, key_id, raw } = instance;
    json!({
        "type": r#type,
        "key_id": key_id,
        "raw": hex::encode(raw),
    })
}

// Function to serialize TimestampReferenceValue
fn serialize_timestamp_reference_value(
    timestamp_ref: &TimestampReferenceValue,
) -> serde_json::Value {
    let TimestampReferenceValue { not_before_absolute, not_before_relative } = timestamp_ref;

    let mut result = json!({});

    if let Some(absolute) = not_before_absolute {
        result["not_before_absolute"] = serialize_timestamp_to_millis(absolute);
    }

    if let Some(relative) = not_before_relative {
        result["not_before_relative"] = serialize_duration_to_millis(relative);
    }
    result
}

// Helper function to serialize google.protobuf.Timestamp to milliseconds
fn serialize_timestamp_to_millis(timestamp: &Timestamp) -> serde_json::Value {
    let seconds = timestamp.seconds;
    let nanos = timestamp.nanos;

    // Convert to milliseconds (i64)
    let millis = seconds * 1000 + (nanos / 1_000_000) as i64;
    json!(millis)
}

// Helper function to serialize google.protobuf.Duration to milliseconds
fn serialize_duration_to_millis(duration: &Duration) -> serde_json::Value {
    let seconds = duration.seconds;
    let nanos = duration.nanos;

    // Convert to milliseconds (i64).  Handle negative durations correctly.
    let millis = seconds * 1000 + (nanos / 1_000_000) as i64;
    json!(millis)
}

fn serialize_verifying_key_set(instance: &VerifyingKeySet) -> serde_json::Value {
    let mut result = json!({});

    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let VerifyingKeySet { keys, signed_timestamp } = instance;

    result["keys"] =
        json!(keys.iter().map(serialize_verifying_key).collect::<Vec<serde_json::Value>>());

    if let Some(timestamp_ref) = signed_timestamp {
        result["signed_timestamp"] = serialize_timestamp_reference_value(timestamp_ref);
    }

    result
}

fn serialize_verifying_key_reference_value(
    instance: &VerifyingKeyReferenceValue,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let VerifyingKeyReferenceValue { r#type } = instance;
    match r#type {
        Some(verifying_key_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(verifying_key_reference_value::Type::Verify(instance)) => {
            json!({ "verify": serialize_verifying_key_set(instance) })
        }
        None => json!(null),
    }
}

fn serialize_c2sp_tlog_proof_reference_value(
    _instance: &C2sptLogProofReferenceValue,
) -> serde_json::Value {
    json!({})
}

fn serialize_pes_reference_value(instance: &PesReferenceValue) -> serde_json::Value {
    let PesReferenceValue { key_set, trust_anchor_set, tsa } = instance;
    json!({
        "key_set": key_set.as_ref().map(serialize_verifying_key_set),
        "trust_anchor_set": trust_anchor_set.as_ref().map(serialize_certificate_trust_anchor_set),
        "tsa": tsa.as_ref().map(serialize_tsa_reference_value),
    })
}

fn serialize_tlog_reference_values(instance: &TLogReferenceValues) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let TLogReferenceValues { strategy, rekor, c2sp, pes } = instance;
    let mut result = json!({});

    match strategy {
        Some(t_log_reference_values::Strategy::Skip(instance)) => {
            result["skip"] = serialize_skip_verification(instance);
        }
        Some(t_log_reference_values::Strategy::All(_)) => {
            result["all"] = json!({});
        }
        Some(t_log_reference_values::Strategy::Any(_)) => {
            result["any"] = json!({});
        }
        None => {}
    }

    if let Some(rekor) = rekor {
        result["rekor"] = serialize_verifying_key_set(rekor);
    }
    if let Some(c2sp) = c2sp {
        result["c2sp"] = serialize_c2sp_tlog_proof_reference_value(c2sp);
    }
    if let Some(pes) = pes {
        result["pes"] = serialize_pes_reference_value(pes);
    }

    result
}

fn serialize_claim(instance: &Claim) -> serde_json::Value {
    let Claim { r#type, annotations } = instance;
    json!({
        "type": r#type,
        "annotations": annotations,
    })
}

fn serialize_claim_reference_value(instance: &ClaimReferenceValue) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    #[allow(deprecated)]
    let ClaimReferenceValue { claim_types, claims } = instance;
    json!({
       "claim_types": claim_types,
       "claims": claims.iter().map(serialize_claim).collect::<Vec<_>>(),
    })
}

pub fn serialize_endorsement_reference_value(
    instance: &EndorsementReferenceValue,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    #[allow(deprecated)]
    let EndorsementReferenceValue { endorser, required_claims, rekor, tlog } = instance;
    json!({
        "endorser": endorser.as_ref().map(serialize_verifying_key_set),
        "required_claims": required_claims.as_ref().map(serialize_claim_reference_value),
        "rekor": rekor.as_ref().map(serialize_verifying_key_reference_value),
        "tlog": tlog.as_ref().map(serialize_tlog_reference_values),
    })
}

fn serialize_time_stamp_token_reference_value(
    instance: &TimeStampTokenReferenceValue,
) -> serde_json::Value {
    let TimeStampTokenReferenceValue { trusted_certificate_der } = instance;
    json!({
        "trusted_certificate_der": hex::encode(trusted_certificate_der),
    })
}

fn serialize_time_stamp_token_reference_value_set(
    instance: &TimeStampTokenReferenceValueSet,
) -> serde_json::Value {
    let TimeStampTokenReferenceValueSet { reference_values } = instance;
    json!({
        "reference_values": reference_values
            .iter()
            .map(serialize_time_stamp_token_reference_value)
            .collect::<Vec<_>>(),
    })
}

fn serialize_tsa_reference_value(instance: &TsaReferenceValue) -> serde_json::Value {
    let TsaReferenceValue { r#type } = instance;
    match r#type {
        Some(tsa_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(tsa_reference_value::Type::TimeStampToken(instance)) => {
            json!({ "time_stamp_token": serialize_time_stamp_token_reference_value_set(instance) })
        }
        None => json!(null),
    }
}

fn serialize_certificate_trust_anchor(instance: &CertificateTrustAnchor) -> serde_json::Value {
    let CertificateTrustAnchor { trusted_certificate_der, signing_leaf_constraints } = instance;
    let mut result = json!({
        "trusted_certificate_der": hex::encode(trusted_certificate_der),
    });
    match signing_leaf_constraints {
        Some(certificate_trust_anchor::SigningLeafConstraints::Skip(instance)) => {
            result["skip"] = serialize_skip_verification(instance);
        }
        Some(certificate_trust_anchor::SigningLeafConstraints::AllowedSpiffeIds(instance)) => {
            result["allowed_spiffe_ids"] = serialize_string_literals(instance);
        }
        None => {}
    }
    result
}

fn serialize_certificate_trust_anchor_set(
    instance: &CertificateTrustAnchorSet,
) -> serde_json::Value {
    let CertificateTrustAnchorSet { trust_anchors } = instance;
    json!({
        "trust_anchors": trust_anchors
            .iter()
            .map(serialize_certificate_trust_anchor)
            .collect::<Vec<_>>(),
    })
}

pub fn serialize_pes_endorsement_reference_value(
    instance: &PesEndorsementReferenceValue,
) -> serde_json::Value {
    let PesEndorsementReferenceValue {
        key_set,
        trust_anchor_set,
        publisher_id,
        additional_required_claims,
        tsa,
    } = instance;
    json!({
        "key_set": key_set.as_ref().map(serialize_verifying_key_set),
        "trust_anchor_set": trust_anchor_set.as_ref().map(serialize_certificate_trust_anchor_set),
        "publisher_id": publisher_id,
        "additional_required_claims": additional_required_claims.as_ref().map(serialize_claim_reference_value),
        "tsa": tsa.as_ref().map(serialize_tsa_reference_value),
    })
}

pub fn serialize_binary_reference_value(instance: &BinaryReferenceValue) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let BinaryReferenceValue { r#type } = instance;
    match r#type {
        Some(binary_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(binary_reference_value::Type::Endorsement(instance)) => {
            json!({ "endorsement": serialize_endorsement_reference_value(instance) })
        }
        Some(binary_reference_value::Type::PesEndorsement(instance)) => {
            json!({ "pes_endorsement": serialize_pes_endorsement_reference_value(instance) })
        }
        Some(binary_reference_value::Type::Digests(instance)) => {
            json!({ "digests": serialize_digests(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_mpm_reference_value(instance: &MpmReferenceValue) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let MpmReferenceValue { r#type } = instance;
    match r#type {
        Some(mpm_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(mpm_reference_value::Type::Endorsement(instance)) => {
            json!({ "endorsement": serialize_endorsement_reference_value(instance) })
        }
        Some(mpm_reference_value::Type::PesEndorsement(instance)) => {
            json!({ "pes_endorsement": serialize_pes_endorsement_reference_value(instance) })
        }
        Some(mpm_reference_value::Type::Versions(instance)) => {
            json!({ "versions": serialize_mpm_version_ids(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_kernel_digests(instance: &KernelDigests) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let KernelDigests { image, setup_data } = instance;
    json!({
        "image":  image.as_ref().map(serialize_digests),
        "setup_data": setup_data.as_ref().map(serialize_digests),
    })
}

pub fn serialize_kernel_binary_reference_value(
    instance: &KernelBinaryReferenceValue,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let KernelBinaryReferenceValue { r#type } = instance;
    match r#type {
        Some(kernel_binary_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(kernel_binary_reference_value::Type::Endorsement(instance)) => {
            json!({ "endorsement": serialize_endorsement_reference_value(instance) })
        }
        Some(kernel_binary_reference_value::Type::PesEndorsement(instance)) => {
            json!({ "pes_endorsement": serialize_pes_endorsement_reference_value(instance) })
        }
        Some(kernel_binary_reference_value::Type::Digests(instance)) => {
            json!({ "digests": serialize_kernel_digests(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_certificate_authority_reference_value(
    instance: &CertificateAuthorityReferenceValue,
) -> serde_json::Value {
    let CertificateAuthorityReferenceValue { tink_proto_keyset } = instance;
    json!({
        "tink_proto_keyset":  hex::encode(tink_proto_keyset),
    })
}

pub fn serialize_regex(instance: &Regex) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let Regex { value } = instance;
    json!(value)
}

pub fn serialize_string_literals(instance: &StringLiterals) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let StringLiterals { value } = instance;
    json!(value)
}

pub fn serialize_text_reference_value(instance: &TextReferenceValue) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let TextReferenceValue { r#type } = instance;
    match r#type {
        Some(text_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(text_reference_value::Type::Endorsement(instance)) => {
            json!({ "endorsement": serialize_endorsement_reference_value(instance) })
        }
        Some(text_reference_value::Type::PesEndorsement(instance)) => {
            json!({ "pes_endorsement": serialize_pes_endorsement_reference_value(instance) })
        }
        Some(text_reference_value::Type::Regex(instance)) => {
            json!({ "regex": serialize_regex(instance) })
        }
        Some(text_reference_value::Type::StringLiterals(instance)) => {
            json!({ "string_literals": serialize_string_literals(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_tcb_version_reference_value(
    instance: &TcbVersionReferenceValue,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let TcbVersionReferenceValue { r#type } = instance;
    match r#type {
        Some(tcb_version_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(tcb_version_reference_value::Type::Minimum(instance)) => {
            json!({ "minimum": serialize_tcb_version(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_tdx_tcb_svn_reference_value(
    instance: &TdxTcbSvnReferenceValue,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let TdxTcbSvnReferenceValue { r#type } = instance;
    match r#type {
        Some(tdx_tcb_svn_reference_value::Type::Skip(instance)) => {
            json!({ "skip": serialize_skip_verification(instance) })
        }
        Some(tdx_tcb_svn_reference_value::Type::Minimum(instance)) => {
            json!({ "minimum": serialize_tdx_tcb_svn(instance) })
        }
        None => json!(null),
    }
}

pub fn serialize_root_layer_reference_values(
    instance: &RootLayerReferenceValues,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let RootLayerReferenceValues { amd_sev, intel_tdx, insecure } = instance;
    json!({
        "amd_sev":  amd_sev.as_ref().map(serialize_amd_sev_reference_values),
        "intel_tdx":  intel_tdx.as_ref().map(serialize_intel_tdx_reference_values),
        "insecure":  insecure.as_ref().map(serialize_insecure_reference_values),
    })
}

pub fn serialize_amd_sev_reference_values(instance: &AmdSevReferenceValues) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    #[allow(deprecated)]
    let AmdSevReferenceValues {
        min_tcb_version,
        milan,
        genoa,
        turin,
        allow_debug,
        stage0,
        check_vcek_cert_expiry,
        require_alias_check_complete,
        launch_mit_vector,
        current_mit_vector,
    } = instance;
    json!({
        "min_tcb_version": min_tcb_version.as_ref().map(serialize_tcb_version),
        "milan": milan.as_ref().map(serialize_tcb_version_reference_value),
        "genoa": genoa.as_ref().map(serialize_tcb_version_reference_value),
        "turin": turin.as_ref().map(serialize_tcb_version_reference_value),
        "allow_debug": allow_debug,
        "check_vcek_cert_expiry": check_vcek_cert_expiry,
        "stage0": stage0.as_ref().map(serialize_binary_reference_value),
        "require_alias_check_complete": require_alias_check_complete,
        "launch_mit_vector": launch_mit_vector,
        "current_mit_vector": current_mit_vector,
    })
}

pub fn serialize_intel_tdx_reference_values(
    instance: &IntelTdxReferenceValues,
) -> serde_json::Value {
    let IntelTdxReferenceValues { tee_tcb_svn, allow_debug, stage0 } = instance;
    json!({
        "tee_tcb_svn": tee_tcb_svn.as_ref().map(serialize_tdx_tcb_svn_reference_value),
        "allow_debug": allow_debug,
        "stage0": stage0.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_insecure_reference_values(
    instance: &InsecureReferenceValues,
) -> serde_json::Value {
    let InsecureReferenceValues {} = instance;
    json!({})
}

pub fn serialize_digests(instance: &Digests) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let Digests { digests } = instance;
    json!(digests.iter().map(serialize_raw_digest).collect::<Vec<serde_json::Value>>())
}

pub fn serialize_mpm_version_ids(instance: &MpmVersionIds) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let MpmVersionIds { versions } = instance;
    json!(versions.iter().map(|v| json!(v)).collect::<Vec<serde_json::Value>>())
}

pub fn serialize_kernel_layer_reference_values(
    instance: &KernelLayerReferenceValues,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let KernelLayerReferenceValues { kernel, kernel_cmd_line_text, init_ram_fs, memory_map, acpi } =
        instance;
    json!({
        "kernel": kernel.as_ref().map(serialize_kernel_binary_reference_value),
        "kernel_cmd_line_text": kernel_cmd_line_text.as_ref().map(serialize_text_reference_value),
        "init_ram_fs": init_ram_fs.as_ref().map(serialize_binary_reference_value),
        "memory_map": memory_map.as_ref().map(serialize_binary_reference_value),
        "acpi": acpi.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_system_layer_reference_values(
    instance: &SystemLayerReferenceValues,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let SystemLayerReferenceValues { system_image } = instance;
    json!({
        "system_image":  system_image.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_application_layer_reference_values(
    instance: &ApplicationLayerReferenceValues,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let ApplicationLayerReferenceValues { binary, configuration } = instance;
    json!({
        "binary": binary.as_ref().map(serialize_binary_reference_value),
        "configuration": configuration.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_container_layer_reference_values(
    instance: &ContainerLayerReferenceValues,
) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let ContainerLayerReferenceValues { binary, configuration } = instance;
    json!({
        "binary":  binary.as_ref().map(serialize_binary_reference_value),
        "configuration":  configuration.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_event_reference_values(instance: &EventReferenceValues) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let EventReferenceValues { event } = instance;
    json!({
        "event":  event.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_oak_restricted_kernel_reference_values(
    instance: &OakRestrictedKernelReferenceValues,
) -> serde_json::Value {
    let OakRestrictedKernelReferenceValues { root_layer, kernel_layer, application_layer } =
        instance;
    json!({
        "root_layer":  root_layer.as_ref().map(serialize_root_layer_reference_values),
        "kernel_layer":  kernel_layer.as_ref().map(serialize_kernel_layer_reference_values),
        "application_layer":  application_layer.as_ref().map(serialize_application_layer_reference_values),
    })
}

pub fn serialize_oak_containers_reference_values(
    instance: &OakContainersReferenceValues,
) -> serde_json::Value {
    let OakContainersReferenceValues { root_layer, kernel_layer, system_layer, container_layer } =
        instance;
    json!({
        "root_layer": root_layer.as_ref().map(serialize_root_layer_reference_values),
        "kernel_layer": kernel_layer.as_ref().map(serialize_kernel_layer_reference_values),
        "system_layer":  system_layer.as_ref().map(serialize_system_layer_reference_values),
        "container_layer":  container_layer.as_ref().map(serialize_container_layer_reference_values),
    })
}

pub fn serialize_cb_reference_values(instance: &CbReferenceValues) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let CbReferenceValues { root_layer, layers } = instance;
    json!({
        "root_layer":  root_layer.as_ref().map(serialize_root_layer_reference_values),
        "layers": layers.iter().map(serialize_event_reference_values).collect::<Vec<_>>(),
    })
}

#[allow(deprecated)]
pub fn serialize_cb_layer1_transparent_reference_values(
    instance: &CbLayer1TransparentReferenceValues,
) -> serde_json::Value {
    let CbLayer1TransparentReferenceValues { runtime_agent, runtime_agent_binary, userspace } =
        instance;
    json!({
        "runtime_agent": runtime_agent.as_ref().map(serialize_binary_reference_value),
        "runtime_agent_binary": runtime_agent_binary.as_ref().map(serialize_binary_reference_value),
        "userspace": userspace.as_ref().map(serialize_binary_reference_value),
    })
}

pub fn serialize_cb_layer2_transparent_reference_values(
    instance: &CbLayer2TransparentReferenceValues,
) -> serde_json::Value {
    #[allow(deprecated)]
    let CbLayer2TransparentReferenceValues { binary_mpm, binary_mpms } = instance;
    json!({
        "binary_mpm": binary_mpm.as_ref().map(serialize_mpm_reference_value),
        "binary_mpms": binary_mpms.iter().map(serialize_mpm_reference_value).collect::<Vec<_>>(),
    })
}

pub fn serialize_cb_transparent_reference_values(
    instance: &CbTransparentReferenceValues,
) -> serde_json::Value {
    let CbTransparentReferenceValues { root_layer, kernel_layer, layer1, layer2 } = instance;
    json!({
        "root_layer": root_layer.as_ref().map(serialize_root_layer_reference_values),
        "kernel_layer": kernel_layer.as_ref().map(serialize_kernel_layer_reference_values),
        "layer1": layer1.as_ref().map(serialize_cb_layer1_transparent_reference_values),
        "layer2": layer2.as_ref().map(serialize_cb_layer2_transparent_reference_values),
    })
}

pub fn serialize_certificate_based_reference_values(
    instance: &CertificateBasedReferenceValues,
) -> serde_json::Value {
    let CertificateBasedReferenceValues { ca } = instance;
    json!({
        "ca": ca.as_ref().map(serialize_certificate_authority_reference_value)
    })
}

pub fn serialize_confidential_space_reference_values(
    instance: &ConfidentialSpaceReferenceValues,
) -> serde_json::Value {
    let ConfidentialSpaceReferenceValues { root_certificate_pem, r#container_image } = instance;
    let mut result = json!({
        "root_certificate_pem": root_certificate_pem,
    });
    if let Some(r#container_image) = r#container_image {
        match r#container_image {
            #[allow(deprecated)]
            confidential_space_reference_values::ContainerImage::CosignReferenceValues(
                cosign_reference_values,
            ) => {
                result["cosign_reference_values"] =
                    serialize_cosign_reference_values(cosign_reference_values);
            }
            confidential_space_reference_values::ContainerImage::ContainerImageReferencePrefix(
                container_image_reference_prefix,
            ) => {
                result["container_image_reference_prefix"] =
                    json!(container_image_reference_prefix);
            }
            confidential_space_reference_values::ContainerImage::ImageReferenceValue(
                image_reference_value,
            ) => {
                result["image_reference_value"] =
                    serialize_binary_reference_value(image_reference_value);
            }
            confidential_space_reference_values::ContainerImage::SkipWorkloadVerification(_) => {
                result["skip_workload_verification"] = json!({});
            }
        }
    }
    result
}

pub fn serialize_cosign_reference_values(instance: &CosignReferenceValues) -> serde_json::Value {
    #[allow(deprecated)]
    let CosignReferenceValues { developer_public_key, rekor_public_key } = instance;
    let mut result = json!({});
    if let Some(developer_public_key) = developer_public_key {
        result["developer_public_key"] = serialize_verifying_key(developer_public_key);
    }
    if let Some(rekor_public_key) = rekor_public_key {
        result["rekor_public_key"] = serialize_verifying_key(rekor_public_key);
    }
    result
}

pub fn serialize_reference_values(instance: &ReferenceValues) -> serde_json::Value {
    // Exhaustive destructuring (e.g., without ", ..") ensures this function
    // handles all fields. If a new field is added to the struct, this code
    // won't compile unless this destructuring operation is updated, thereby
    // reminding us to keep the serialization in sync manually.
    let ReferenceValues { r#type } = instance;
    match r#type {
        Some(reference_values::Type::OakRestrictedKernel(instance)) => {
            json!({
                "oak_restricted_kernel": serialize_oak_restricted_kernel_reference_values(instance)
            })
        }
        Some(reference_values::Type::OakContainers(instance)) => {
            json!({ "oak_containers": serialize_oak_containers_reference_values(instance) })
        }
        #[allow(deprecated)]
        Some(reference_values::Type::Cb(instance)) => {
            json!({ "cb": serialize_cb_reference_values(instance) })
        }
        Some(reference_values::Type::CertificateBased(instance)) => {
            json!({ "certificate_based": serialize_certificate_based_reference_values(instance) })
        }
        Some(reference_values::Type::ConfidentialSpace(instance)) => {
            json!({ "confidential_space": serialize_confidential_space_reference_values(instance) })
        }
        Some(reference_values::Type::Cbt(instance)) => {
            json!({ "cbt": serialize_cb_transparent_reference_values(instance) })
        }
        None => json!(null),
    }
}

#[cfg(test)]
mod tests {
    use oak_proto_rust::oak::attestation::v1::certificate_trust_anchor::SigningLeafConstraints;

    use super::*;

    #[test]
    fn serialize_mpm_reference_value_none() {
        let instance = MpmReferenceValue { r#type: None };
        let result = serialize_mpm_reference_value(&instance);
        assert_eq!(result, serde_json::Value::Null);
    }

    #[test]
    fn serialize_mpm_reference_value_skip() {
        let instance = MpmReferenceValue {
            r#type: Some(mpm_reference_value::Type::Skip(SkipVerification {})),
        };
        let result = serialize_mpm_reference_value(&instance);
        assert!(result.get("skip").is_some(), "expected 'skip' key in {result}");
    }

    #[test]
    fn serialize_mpm_reference_value_endorsement() {
        let instance = MpmReferenceValue {
            r#type: Some(mpm_reference_value::Type::Endorsement(
                EndorsementReferenceValue::default(),
            )),
        };
        let result = serialize_mpm_reference_value(&instance);
        assert!(result.get("endorsement").is_some(), "expected 'endorsement' key in {result}");
    }

    #[test]
    fn serialize_mpm_reference_value_versions() {
        let instance = MpmReferenceValue {
            r#type: Some(mpm_reference_value::Type::Versions(MpmVersionIds {
                versions: vec!["v1.0".to_string(), "v2.0".to_string()],
            })),
        };
        let result = serialize_mpm_reference_value(&instance);
        let versions = result.get("versions").expect("expected 'versions' key");
        let arr = versions.as_array().expect("expected array");
        assert_eq!(arr.len(), 2);
        assert_eq!(arr[0], serde_json::json!("v1.0"));
        assert_eq!(arr[1], serde_json::json!("v2.0"));
    }

    #[test]
    fn serialize_certificate_trust_anchor_set_variants_and_empty() {
        assert_eq!(
            serialize_certificate_trust_anchor_set(&CertificateTrustAnchorSet::default()),
            serde_json::json!({ "trust_anchors": [] })
        );

        let anchor_set = CertificateTrustAnchorSet {
            trust_anchors: vec![
                CertificateTrustAnchor {
                    trusted_certificate_der: vec![0x30, 0x82, 0x0a, 0xff],
                    signing_leaf_constraints: Some(SigningLeafConstraints::AllowedSpiffeIds(
                        StringLiterals {
                            value: vec![
                                "spiffe://example.org/pes-1".to_string(),
                                "spiffe://example.org/pes-2".to_string(),
                            ],
                        },
                    )),
                },
                CertificateTrustAnchor {
                    trusted_certificate_der: vec![0x01, 0x02],
                    signing_leaf_constraints: Some(SigningLeafConstraints::AllowedSpiffeIds(
                        StringLiterals::default(),
                    )),
                },
                CertificateTrustAnchor {
                    trusted_certificate_der: vec![0x03, 0x04],
                    signing_leaf_constraints: Some(SigningLeafConstraints::Skip(
                        SkipVerification {},
                    )),
                },
                CertificateTrustAnchor::default(),
            ],
        };

        assert_eq!(
            serialize_certificate_trust_anchor_set(&anchor_set),
            serde_json::json!({
                "trust_anchors": [
                    {
                        "trusted_certificate_der": "30820aff",
                        "allowed_spiffe_ids": [
                            "spiffe://example.org/pes-1",
                            "spiffe://example.org/pes-2",
                        ],
                    },
                    {
                        "trusted_certificate_der": "0102",
                        "allowed_spiffe_ids": [],
                    },
                    {
                        "trusted_certificate_der": "0304",
                        "skip": {},
                    },
                    {
                        "trusted_certificate_der": "",
                    },
                ],
            })
        );
    }

    #[test]
    fn serialize_pes_endorsement_reference_value_trust_anchor_set() {
        assert_eq!(
            serialize_pes_endorsement_reference_value(&PesEndorsementReferenceValue::default()),
            serde_json::json!({ "publisher_id": "" })
        );

        let with_anchors = PesEndorsementReferenceValue {
            key_set: Some(VerifyingKeySet::default()),
            trust_anchor_set: Some(CertificateTrustAnchorSet::default()),
            publisher_id: "pub-1".to_string(),
            ..Default::default()
        };
        assert_eq!(
            serialize_pes_endorsement_reference_value(&with_anchors),
            serde_json::json!({
                "key_set": { "keys": [] },
                "trust_anchor_set": { "trust_anchors": [] },
                "publisher_id": "pub-1",
            })
        );
    }

    #[test]
    fn serialize_pes_reference_value_fields() {
        assert_eq!(
            serialize_pes_reference_value(&PesReferenceValue::default()),
            serde_json::json!({})
        );

        let populated = PesReferenceValue {
            key_set: Some(VerifyingKeySet::default()),
            trust_anchor_set: Some(CertificateTrustAnchorSet::default()),
            tsa: Some(TsaReferenceValue {
                r#type: Some(tsa_reference_value::Type::Skip(SkipVerification {})),
            }),
        };
        assert_eq!(
            serialize_pes_reference_value(&populated),
            serde_json::json!({
                "key_set": { "keys": [] },
                "trust_anchor_set": { "trust_anchors": [] },
                "tsa": { "skip": {} },
            })
        );
    }
}
