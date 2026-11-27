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

//! Provides verification using evidence, endorsements, and reference values.

use alloc::{format, string::ToString, sync::Arc, vec};

use anyhow::Context;
use coset::{CborSerializable, CoseKey, cwt::ClaimsSet};
use ecdsa::{Signature, signature::Verifier};
use oak_attestation_verification_types::verifier::AttestationVerifier;
use oak_dice::cert::{
    APPLICATION_KEYS_ADDITIONAL_DATA, DICE_LAYER_ADDITIONAL_DATA, LEGACY_ADDITIONAL_DATA,
    USER_DATA_ADDITIONAL_DATA, cose_key_to_verifying_key, get_public_key_from_claims_set,
};
use oak_digest::Sha256;
use oak_proto_rust::oak::attestation::v1::{
    ApplicationKeys, AttestationResults, Endorsements, EventAttestationResults, EventLog, Evidence,
    ExpectedValues, ExtractedEvidence, LayerEvidence, ReferenceValues, attestation_results::Status,
    endorsements, expected_values,
};
use oak_time::{Clock, Instant};
use p256::ecdsa::VerifyingKey;

use crate::{
    compare::compare_expected_values,
    expect::get_expected_values,
    extract::{EventIdType, claims_set_from_serialized_cert, extract_event_data, extract_evidence},
    platform::verify_root_attestation_signature,
    results::set_user_data_payload,
};

/// Verifies a COSE_Sign1 signature against `verifying_key` using
/// `expected_aad`, falling back to `LEGACY_ADDITIONAL_DATA` (`b""`) if needed
/// for backward compatibility.
fn verify_cose_sign1_signature(
    cert: &coset::CoseSign1,
    verifying_key: &VerifyingKey,
    expected_aad: &[u8],
) -> anyhow::Result<()> {
    let sig_verifier = |signature: &[u8], contents: &[u8]| -> Result<(), ecdsa::Error> {
        let sig = Signature::from_slice(signature)?;
        verifying_key.verify(contents, &sig)
    };

    // 1. Try with the expected domain-separated AAD.
    if cert.verify_signature(expected_aad, sig_verifier).is_ok() {
        return Ok(());
    }

    // 2. Fall back to legacy empty AAD for backward compatibility.
    if !expected_aad.is_empty()
        && cert.verify_signature(LEGACY_ADDITIONAL_DATA, sig_verifier).is_ok()
    {
        return Ok(());
    }

    // 3. If both failed, return an error from verifying with expected_aad.
    cert.verify_signature(expected_aad, sig_verifier).map_err(|error| anyhow::anyhow!(error))
}

pub fn to_attestation_results(
    verify_result: &anyhow::Result<ExtractedEvidence>,
) -> AttestationResults {
    match verify_result {
        #[allow(deprecated)]
        Ok(extracted_evidence) => AttestationResults {
            status: Status::Success.into(),
            encryption_public_key: extracted_evidence.encryption_public_key.clone(),
            signing_public_key: extracted_evidence.signing_public_key.clone(),
            extracted_evidence: Some(extracted_evidence.clone()),
            ..Default::default()
        },
        Err(err) => AttestationResults {
            status: Status::GenericFailure.into(),
            reason: format!("{:#?}", err),
            ..Default::default()
        },
    }
}

/// DICE attestation verifier that is rooted in software only.
///
/// WARNING: This verifier is a test-only verifier and must not be considered
/// secure. It is not rooted in any TEE hardware, so the DICE chain cannot be
/// trusted.
// TODO: b/437347371 - To be moved out of the Oak repo.
// NB: All attestation verifiers belong in verifiers.rs, not here, but we
// didn't bother to move it since it goes away anyway.
pub struct SoftwareRootedDiceAttestationVerifier {
    clock: Arc<dyn Clock>,
}

impl SoftwareRootedDiceAttestationVerifier {
    pub fn new(clock: Arc<dyn Clock>) -> Self {
        Self { clock }
    }
}

impl AttestationVerifier for SoftwareRootedDiceAttestationVerifier {
    fn verify(
        &self,
        evidence: &Evidence,
        _endorsements: &Endorsements,
    ) -> anyhow::Result<AttestationResults> {
        // Get current time.
        let _ = self.clock.get_time();

        // Verify DICE chain integrity.
        // The output argument is ommited because last layer's certificate
        // authority key is not used to sign anything.
        let _ = verify_software_rooted_dice_chain(evidence).context("verifying DICE chain")?;

        // TODO: b/366419879 - Combine per-event attestation results.
        #[allow(deprecated)]
        Ok(AttestationResults {
            status: Status::Success.into(),
            reason: "".to_string(),
            encryption_public_key: vec![],
            signing_public_key: vec![],
            extracted_evidence: None,
            event_attestation_results: vec![],
        })
    }
}

/// Verifies signatures of the certificates in the DICE chain and returns last
/// layer's Certificate Authority key if the verification is successful.
pub fn verify_software_rooted_dice_chain(evidence: &Evidence) -> anyhow::Result<VerifyingKey> {
    let root_layer_verifying_key = {
        let first_layer_option = evidence.layers.first();
        let first_layer =
            first_layer_option.ok_or_else(|| anyhow::anyhow!("no first layer evidence"))?;
        let cert = coset::CoseSign1::from_slice(&first_layer.eca_certificate)
            .map_err(|_cose_err| anyhow::anyhow!("couldn't parse certificate"))?;
        let payload = cert.payload.ok_or_else(|| anyhow::anyhow!("no cert payload"))?;
        let claims = ClaimsSet::from_slice(&payload)
            .map_err(|_cose_err| anyhow::anyhow!("couldn't parse claims set"))?;
        let cose_key = get_public_key_from_claims_set(&claims)
            .map_err(|msg| anyhow::anyhow!(msg))
            .context("getting public key from claims")?;
        cose_key_to_verifying_key(&cose_key).map_err(|msg| anyhow::anyhow!(msg))?
    };

    // Sequentially verify the layers, eventually retrieving the verifying key
    // of the last layer.
    let last_layer_verifying_key = evidence
        .layers
        .iter()
        .try_fold(root_layer_verifying_key, |previous_layer_verifying_key, current_layer| {
            let cert = coset::CoseSign1::from_slice(&current_layer.eca_certificate)
                .map_err(|_cose_err| anyhow::anyhow!("couldn't parse certificate"))?;
            verify_cose_sign1_signature(
                &cert,
                &previous_layer_verifying_key,
                DICE_LAYER_ADDITIONAL_DATA,
            )
            .context("verifying layer certificate signature")?;
            let payload = cert.payload.ok_or_else(|| anyhow::anyhow!("no cert payload"))?;
            let claims = ClaimsSet::from_slice(&payload)
                .map_err(|_cose_err| anyhow::anyhow!("couldn't parse claims set"))?;
            let cose_key = get_public_key_from_claims_set(&claims)
                .map_err(|msg| anyhow::anyhow!(msg))
                .context("getting public key from claims")?;
            cose_key_to_verifying_key(&cose_key)
                .map_err(|msg| anyhow::anyhow!(msg))
                .context("converting COSE key")
        })
        .context("verifying DICE chain")?;

    // Verify the event log claim for this layer if it exists. This is done for
    // all layers here, since the event log is tied uniquely closely to the DICE
    // chain.
    if let Some(event_log) = &evidence.event_log {
        let layers_to_check = if evidence.layers.is_empty() {
            &evidence.layers
        } else {
            &evidence.layers[1..] // Slice from the second element (index 1) to
            // the end
        };
        validate_events_and_layers(
            event_log,
            layers_to_check,
            evidence.application_keys.as_ref(),
            EventLogType::OriginalEventLog.into(),
        )
        .context("validating that event log is captured in DICE layers")?
    } else {
        anyhow::bail!("event log is not present in the evidence");
    }

    if !evidence.signed_user_data_certificate.is_empty() {
        verify_user_data_certificate(
            &evidence.signed_user_data_certificate,
            &last_layer_verifying_key,
        )
        .context("verifying signed user data certificate")?;
    }

    Ok(last_layer_verifying_key)
}

/// Verifies entire setup by forwarding to individual setup types.
///
/// This just fetches expected values using [`expect::get_expected_values`],
/// and then call [`verify_with_expected_values`] providing those values.
///
/// If you'd like to cache and reuse the values, call those two methods
/// independently, and cache the results of the first.
pub fn verify(
    now_utc_millis: i64,
    evidence: &Evidence,
    endorsements: &Endorsements,
    reference_values: &ReferenceValues,
) -> anyhow::Result<ExtractedEvidence> {
    let expected_values = get_expected_values(now_utc_millis, endorsements, reference_values)
        .context("getting expected values")?;

    verify_with_expected_values(now_utc_millis, evidence, endorsements, &expected_values)
        .context("verifying expected values")
}

/// Verifies entire setup by forwarding to individual setup types.
pub fn verify_with_expected_values(
    now_utc_millis: i64,
    evidence: &Evidence,
    endorsements: &Endorsements,
    expected_values: &ExpectedValues,
) -> anyhow::Result<ExtractedEvidence> {
    // Ensure the Attestation report is properly signed by the platform and that
    // it includes the root public key used in the DICE chain.
    {
        let tee_certificate: &[u8] =
            match endorsements.r#type.as_ref().context("no endorsements")? {
                endorsements::Type::OakRestrictedKernel(endorsements) => endorsements
                    .root_layer
                    .as_ref()
                    .context("no root layer endorsements")?
                    .tee_certificate
                    .as_ref(),
                endorsements::Type::OakContainers(endorsements) => endorsements
                    .root_layer
                    .as_ref()
                    .context("no root layer endorsements")?
                    .tee_certificate
                    .as_ref(),
                endorsements::Type::Cb(endorsements) => endorsements
                    .root_layer
                    .as_ref()
                    .context("no root layer endorsements")?
                    .tee_certificate
                    .as_ref(),
            };
        let amd_expected_values =
            match expected_values.r#type.as_ref().context("no expected values")? {
                expected_values::Type::OakRestrictedKernel(expected_values) => expected_values
                    .root_layer
                    .as_ref()
                    .context("no root layer expected values")?
                    .amd_sev
                    .as_ref(),
                expected_values::Type::OakContainers(expected_values) => expected_values
                    .root_layer
                    .as_ref()
                    .context("no root layer expected values")?
                    .amd_sev
                    .as_ref(),
                expected_values::Type::Cb(expected_values) => expected_values
                    .root_layer
                    .as_ref()
                    .context("no root layer expected values")?
                    .amd_sev
                    .as_ref(),
            };
        let check_vcek_cert_expiry =
            amd_expected_values.map(|value| value.check_vcek_cert_expiry).unwrap_or(false);
        let root_layer = evidence.root_layer.as_ref().context("no root layer evidence")?;
        verify_root_attestation_signature(
            Instant::from_unix_millis(now_utc_millis),
            check_vcek_cert_expiry,
            root_layer,
            tee_certificate,
        )
        .context("verifying root signature")?;
    };

    // Ensure the DICE chain signatures are valid and extract the measurements,
    // public keys and other attestation-related data from the DICE chain.
    let extracted_evidence =
        verify_dice_chain_and_extract_evidence(evidence).context("verifying DICE chain")?;

    compare_expected_values(&extracted_evidence, expected_values)
        .context("comparing expected values to evidence")?;

    Ok(extracted_evidence)
}

// The type of event log in the attestation evidence to verify.
pub enum EventLogType {
    // The original `event_log` in the attestation evidence.
    OriginalEventLog,
    // The `transparent_event_log`, populated with event entries that do not
    // contain sensitive data.
    TransparentEventLog,
}

/// Verifies that both application key certificates are signed by
/// `verifying_key`, which is the certificate authority key of the last DICE
/// layer.
///
/// The claims inside these certificates are load-bearing: the application-layer
/// event digest for the Restricted Kernel shape is read out of the encryption
/// certificate by [`validate_events_and_layers`], and both application public
/// keys are read out of them by `extract_evidence`. They must therefore be
/// authenticated before any of their claims are used.
fn verify_application_keys(
    application_keys: &ApplicationKeys,
    verifying_key: &VerifyingKey,
) -> anyhow::Result<()> {
    // Verify encryption certificate.
    let encryption_cert =
        coset::CoseSign1::from_slice(&application_keys.encryption_public_key_certificate)
            .map_err(|_cose_err| anyhow::anyhow!("could not parse encryption certificate"))?;
    verify_cose_sign1_signature(&encryption_cert, verifying_key, APPLICATION_KEYS_ADDITIONAL_DATA)
        .context("verifying encryption certificate CWT signature")?;

    // Verify signing certificate.
    let signing_cert =
        coset::CoseSign1::from_slice(&application_keys.signing_public_key_certificate)
            .map_err(|_cose_err| anyhow::anyhow!("could not parse signing certificate"))?;
    verify_cose_sign1_signature(&signing_cert, verifying_key, APPLICATION_KEYS_ADDITIONAL_DATA)
        .context("verifying signing certificate CWT signature")?;

    Ok(())
}

/// Verifies signatures of the certificates in the DICE chain and returns last
/// layer's Certificate Authority key if the verification is successful.
pub fn verify_dice_chain(
    evidence: &Evidence,
    event_log_type: EventLogType,
) -> anyhow::Result<VerifyingKey> {
    let root_layer_verifying_key = {
        let cose_key = {
            let root_layer = evidence
                .root_layer
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("no root layer evidence"))?;
            CoseKey::from_slice(&root_layer.eca_public_key).map_err(|_cose_err| {
                anyhow::anyhow!("couldn't deserialize root layer public key")
            })?
        };
        cose_key_to_verifying_key(&cose_key).map_err(|msg| anyhow::anyhow!(msg))?
    };

    // Sequentially verify the layers, eventually retrieving the verifying key
    // of the last layer.
    let last_layer_verifying_key = evidence
        .layers
        .iter()
        .try_fold(root_layer_verifying_key, |previous_layer_verifying_key, current_layer| {
            let cert = coset::CoseSign1::from_slice(&current_layer.eca_certificate)
                .map_err(|_cose_err| anyhow::anyhow!("couldn't parse certificate"))?;
            verify_cose_sign1_signature(
                &cert,
                &previous_layer_verifying_key,
                DICE_LAYER_ADDITIONAL_DATA,
            )
            .context("verifying layer certificate signature")?;
            let payload = cert.payload.ok_or_else(|| anyhow::anyhow!("no cert payload"))?;
            let claims = ClaimsSet::from_slice(&payload)
                .map_err(|_cose_err| anyhow::anyhow!("couldn't parse claims set"))?;
            let cose_key = get_public_key_from_claims_set(&claims)
                .map_err(|msg| anyhow::anyhow!(msg))
                .context("getting public key from claims")?;
            cose_key_to_verifying_key(&cose_key)
                .map_err(|msg| anyhow::anyhow!(msg))
                .context("converting COSE key")
        })
        .context("verifying DICE chain")?;

    // Verify the application key certificates against the last layer's key
    // before any of their claims are used. `validate_events_and_layers` reads
    // the application-layer event digest out of the encryption certificate for
    // the Restricted Kernel shape, and `extract_evidence` reads both public
    // keys out of these certificates, so an unauthenticated certificate here
    // would let a peer choose the attested application measurement and the
    // application keys.
    if let Some(appl_keys) = evidence.application_keys.as_ref() {
        verify_application_keys(appl_keys, &last_layer_verifying_key)
            .context("verifying application keys")?;
    }

    match event_log_type {
        EventLogType::OriginalEventLog => {
            // Verify the event log claim for this layer if it exists. This is
            // done for all layers here, since the event log is tied uniquely
            // closely to the DICE chain.
            if let Some(event_log) = &evidence.event_log {
                validate_events_and_layers(
                    event_log,
                    &evidence.layers,
                    evidence.application_keys.as_ref(),
                    event_log_type.into(),
                )
                .context("validating that event log is captured in DICE layers")?
            } else {
                anyhow::bail!("event log is not present in the evidence");
            }
        }
        EventLogType::TransparentEventLog => {
            if let Some(transparent_event_log) = &evidence.transparent_event_log {
                validate_events_and_layers(
                    transparent_event_log,
                    &evidence.layers,
                    evidence.application_keys.as_ref(),
                    event_log_type.into(),
                )
                .context("validating that event log is captured in DICE layers")?
            } else {
                anyhow::bail!("transparent event log is not present in the evidence");
            }
        }
    }

    Ok(last_layer_verifying_key)
}

/// Verifies signatures of the certificates in the DICE chain and extracts the
/// evidence values from the certificates if the verification is successful.
// TODO: b/356631464 - Remove this function once all clients use verification
// policies.
pub fn verify_dice_chain_and_extract_evidence(
    evidence: &Evidence,
) -> anyhow::Result<ExtractedEvidence> {
    let root_layer_verifying_key = {
        let cose_key = {
            let root_layer = evidence
                .root_layer
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("no root layer evidence"))?;
            CoseKey::from_slice(&root_layer.eca_public_key).map_err(|_cose_err| {
                anyhow::anyhow!("couldn't deserialize root layer public key")
            })?
        };
        cose_key_to_verifying_key(&cose_key).map_err(|msg| anyhow::anyhow!(msg))?
    };

    // Sequentially verify the layers, eventually retrieving the verifying key
    // of the last layer.
    let last_layer_verifying_key = evidence
        .layers
        .iter()
        .try_fold(root_layer_verifying_key, |previous_layer_verifying_key, current_layer| {
            let cert = coset::CoseSign1::from_slice(&current_layer.eca_certificate)
                .map_err(|_cose_err| anyhow::anyhow!("could not parse certificate"))?;
            verify_cose_sign1_signature(
                &cert,
                &previous_layer_verifying_key,
                DICE_LAYER_ADDITIONAL_DATA,
            )
            .context("verifying layer certificate signature")?;
            let payload = cert.payload.ok_or_else(|| anyhow::anyhow!("no cert payload"))?;
            let claims = ClaimsSet::from_slice(&payload)
                .map_err(|_cose_err| anyhow::anyhow!("could not parse claims set"))?;
            let cose_key = get_public_key_from_claims_set(&claims)
                .map_err(|msg| anyhow::anyhow!(msg))
                .context("getting public key from claims")?;
            cose_key_to_verifying_key(&cose_key)
                .map_err(|msg| anyhow::anyhow!(msg))
                .context("converting COSE key")
        })
        .context("getting last layer key")?;

    // Use the last layer's verification key to verify the application keys.
    {
        let appl_keys = evidence
            .application_keys
            .as_ref()
            .ok_or_else(|| anyhow::anyhow!("no application keys in evidence"))?;
        verify_application_keys(appl_keys, &last_layer_verifying_key)?;
    }

    if !evidence.signed_user_data_certificate.is_empty() {
        verify_user_data_certificate(
            &evidence.signed_user_data_certificate,
            &last_layer_verifying_key,
        )
        .context("verifying signed user data certificate")?;
    }

    // Verify the event log claim for this layer if it exists. This is done for
    // all layers here, since the event log is tied uniquely closely to the DICE
    // chain.
    if let Some(event_log) = &evidence.event_log {
        validate_events_and_layers(
            event_log,
            &evidence.layers,
            evidence.application_keys.as_ref(),
            EventLogType::OriginalEventLog.into(),
        )
        .context("validating that event log is captured in DICE layers")?
    }
    extract_evidence(evidence)
}

/// Verifies the signed user data certificate and returns an
/// [`EventAttestationResults`] containing the payload bytes.
///
/// Parses the provided `signed_user_data_certificate` bytes as a COSE_Sign1
/// structure, verifies its signature using the given `verifying_key`, and
/// returns the payload as an `EventAttestationResults` with the
/// `user-data-payload` artifact key.
pub fn verify_user_data_certificate(
    signed_user_data_certificate: &[u8],
    verifying_key: &VerifyingKey,
) -> anyhow::Result<EventAttestationResults> {
    // Parse the signed user data certificate as a COSE_Sign1 structure.
    let user_data_cert = coset::CoseSign1::from_slice(signed_user_data_certificate)
        .map_err(|_cose_err| anyhow::anyhow!("could not parse signed user data certificate"))?;

    // Verify the signature using the provided verification key.
    verify_cose_sign1_signature(&user_data_cert, verifying_key, USER_DATA_ADDITIONAL_DATA)
        .context("verifying signed user data certificate signature")?;

    // Extract the payload bytes and wrap in an EventAttestationResults.
    let payload = user_data_cert
        .payload
        .ok_or_else(|| anyhow::anyhow!("no payload in signed user data certificate"))?;
    let mut results = EventAttestationResults::default();
    set_user_data_payload(&mut results, &payload);
    Ok(results)
}

/// Special-cases Restricted Kernel attestation evidence, where there is 1 DICE
/// layer but 2 event log entries. The second event (ApplicationLayerData) is
/// bound to the application key certificate rather than a DICE layer
/// certificate.
///
/// For all other stacks (where event count == layer count), this delegates
/// directly to [`validate_that_event_log_is_captured_in_dice_layers`].
///
/// TODO: b/527437181 - Remove this function once Restricted Kernel generates
/// one DICE layer per event log entry.
fn validate_events_and_layers(
    event_log: &EventLog,
    dice_layers: &[LayerEvidence],
    application_keys: Option<&ApplicationKeys>,
    event_id_type: EventIdType,
) -> anyhow::Result<()> {
    let num_layers = dice_layers.len();
    let num_events = event_log.encoded_events.len();

    // Restricted Kernel: 1 DICE layer, 2 events. The second event is bound to
    // the application key certificate instead of a DICE layer.
    if num_layers == 1 && num_events == 2 {
        // Validate the last event against the application key certificate.
        let appl_keys = application_keys.context("no application keys for RK event validation")?;
        let claims = claims_set_from_serialized_cert(&appl_keys.encryption_public_key_certificate)
            .map_err(|_cose_err| {
                anyhow::anyhow!("could not parse application key certificate claims")
            })?;
        let event_digest = extract_event_data(&claims, &event_id_type)
            .context("extracting event data from application key certificate")?
            .event
            .context("missing event digest in application key certificate")?;
        let actual_event_hash = Sha256::from_contents(&event_log.encoded_events[1]);
        let expected_event_hash = Sha256::try_from(event_digest.sha2_256)?;
        if actual_event_hash != expected_event_hash {
            return Err(anyhow::anyhow!(
                "application event hash mismatch between event log and application key certificate"
            ));
        }

        // Validate the first event against the single DICE layer.
        let first_event_only =
            EventLog { encoded_events: alloc::vec![event_log.encoded_events[0].clone()] };
        validate_that_event_log_is_captured_in_dice_layers(
            &first_event_only,
            dice_layers,
            event_id_type,
        )
    } else {
        validate_that_event_log_is_captured_in_dice_layers(event_log, dice_layers, event_id_type)
    }
}

/// Validates that the digest of the events captured in the event log are
/// correctly described in the claims of the associated dice layers.
// Claim entries are under different keys for standard events and transparent
// events, so the caller must also pass the EventIdType to find the appropriate
// claims for the events.
fn validate_that_event_log_is_captured_in_dice_layers(
    event_log: &EventLog,
    dice_layers: &[LayerEvidence],
    event_id_type: EventIdType,
) -> anyhow::Result<()> {
    // `zip` below stops at the shorter of the two sequences, so without this
    // check a log carrying more events than there are layers (or a chain with
    // more layers than logged events) would pass with the surplus left
    // unverified. Each layer commits to exactly one event, so the counts must
    // match.
    anyhow::ensure!(
        dice_layers.len() == event_log.encoded_events.len(),
        "event log has {} events but the DICE chain has {} layers",
        event_log.encoded_events.len(),
        dice_layers.len()
    );
    dice_layers.iter().zip(event_log.encoded_events.iter()).try_for_each(
        |(current_layer, encoded_event)| {
            let event_digest = {
                let claims = claims_set_from_serialized_cert(&current_layer.eca_certificate)
                    .map_err(|_cose_err| anyhow::anyhow!("could not parse claims set"))?;
                extract_event_data(&claims, &event_id_type)
                    .context("extracting event data")?
                    .event
                    .context("missing event")?
            };
            let actual_event_hash = Sha256::from_contents(encoded_event);
            let expected_event_hash = Sha256::try_from(event_digest.sha2_256)?;
            if actual_event_hash != expected_event_hash {
                Err(anyhow::anyhow!("event log hash mismatch"))
            } else {
                Ok(())
            }
        },
    )
}

#[cfg(test)]
mod tests;
