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

#![no_std]

extern crate alloc;

mod json;
mod pae;
mod time_stamp_token;
mod x509;

#[cfg(test)]
mod parsing_tests;
#[cfg(test)]
mod tests;

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

use anyhow::Context;
use intoto::statement::{DefaultStatement, parse_statement};
use oak_digest::{Sha256, raw_digest_from_contents, raw_to_hex_digest};
use oak_proto_rust::{
    google::pes::v1::{
        PublicEndorsement, Signature as PesSignature,
        VerificationMaterial as ProtoVerificationMaterial,
        verification_material::VerificationMaterial,
    },
    oak::attestation::v1::{
        Claim, Endorsement, KeyType, PesEndorsementReferenceValue, TsaReferenceValue, VerifyingKey,
        VerifyingKeySet, tsa_reference_value,
    },
};
use oak_time::Instant;
use x509_cert::der::{Decode, Encode};

/// Claim type URI for PES publisher identity claim.
///
/// Authoritative source:
/// <https://github.com/private-compute-infra-toolkit/public-endorsement-service/blob/main/docs/claims/publisher.md>
const PUBLISHER_CLAIM_TYPE: &str = "https://github.com/private-compute-infra-toolkit/public-endorsement-service/blob/main/docs/claims/publisher.md";

#[derive(Debug, PartialEq)]
enum TsaRoots {
    Disabled,
    Roots(Vec<x509_cert::Certificate>),
}

/// Extracts and parses the trusted TSA root certificates from an optional
/// [`TsaReferenceValue`].
///
/// Returns [`TsaRoots::Disabled`] when `tsa_ref_value` is `None` or
/// [`tsa_reference_value::Type::Skip`], indicating that timestamp token
/// verification is disabled.
fn extract_tsa_root_certs(tsa_ref_value: Option<&TsaReferenceValue>) -> anyhow::Result<TsaRoots> {
    match tsa_ref_value {
        // TODO: b/571449442 - Require an explicit TsaReferenceValue once all
        // clients are migrated.
        None | Some(TsaReferenceValue { r#type: Some(tsa_reference_value::Type::Skip(_)) }) => {
            Ok(TsaRoots::Disabled)
        }
        Some(TsaReferenceValue { r#type: None }) => {
            anyhow::bail!("empty TSA reference value");
        }
        Some(TsaReferenceValue {
            r#type: Some(tsa_reference_value::Type::TimeStampToken(chain_set)),
        }) => {
            if chain_set.reference_values.is_empty() {
                return Err(time_stamp_token::TimeStampTokenError::X509(
                    x509::X509Error::EmptyTrustedRoots,
                ))
                .context("parsing trusted TSA root certificates");
            }
            let mut certs = Vec::with_capacity(chain_set.reference_values.len());
            for chain_ref_value in &chain_set.reference_values {
                if chain_ref_value.trusted_certificate_der.is_empty() {
                    return Err(time_stamp_token::TimeStampTokenError::X509(
                        x509::X509Error::EmptyTrustedRoots,
                    ))
                    .context("parsing trusted TSA root certificates");
                }
                let root =
                    x509_cert::Certificate::from_der(&chain_ref_value.trusted_certificate_der)
                        .map_err(time_stamp_token::TimeStampTokenError::from)
                        .context("parsing trusted TSA root certificates")?;
                certs.push(root);
            }
            Ok(TsaRoots::Roots(certs))
        }
    }
}

/// Verifies a PES confirmation (serialized `PublicEndorsement`) against a PES
/// public key set and an optional Time-Stamp Authority (TSA) reference value.
///
/// Verification succeeds if at least one signature in
/// `PublicEndorsement.endorsement_signatures` matches a trusted key in
/// `pes_key_set`, verifies cryptographically, and — when `tsa_ref_value`
/// selects [`tsa_reference_value::Type::TimeStampToken`] — carries at least one
/// RFC 3161 `TimeStampToken` (<https://www.rfc-editor.org/rfc/rfc3161>) whose
/// CMS signature, message imprint, TSA certificate chain against a trusted root
/// CA in `tsa_ref_value`, and issuance time within the PES X.509 certificate
/// validity window are all valid.
///
/// If `tsa_ref_value` is `None` or `Some` with
/// [`tsa_reference_value::Type::Skip`] selected, TSA timestamp verification is
/// skipped and only the PES confirmation signature is verified. If
/// `tsa_ref_value` is `Some` with `type` unset (`None`), verification fails.
///
/// # Arguments
///
/// * `pes_confirmation_bytes`: The serialized `PublicEndorsement` from PES.
/// * `pes_key_set`: The trusted public keys for verifying the PES signature.
/// * `expected_endorsement_bytes`: The expected serialized endorsement that
///   should match the one in the confirmation.
/// * `trusted_endorser_key`: An optional trusted endorser key. When `Some`, the
///   endorser key in the PES confirmation is verified to match this key. When
///   `None`, endorser key matching is skipped (trust is established via PES
///   signature and publisher ID).
/// * `tsa_ref_value`: Optional TSA reference value (see
///   `oak.attestation.v1.TsaReferenceValue` in
///   `proto/attestation/reference_value.proto`) controlling validation of RFC
///   3161 timestamp tokens attached to PES signatures.
///
/// # Returns
///
/// `Ok(())` if verification succeeds, or an error otherwise.
pub fn verify_pes_confirmation(
    pes_confirmation_bytes: &[u8],
    pes_key_set: &VerifyingKeySet,
    expected_endorsement_bytes: &[u8],
    trusted_endorser_key: Option<&VerifyingKey>,
    tsa_ref_value: Option<&TsaReferenceValue>,
) -> anyhow::Result<()> {
    let tsa_roots = extract_tsa_root_certs(tsa_ref_value)?;

    let public_endorsement = parse_pes_confirmation(pes_confirmation_bytes)?;

    let endorsement = public_endorsement
        .statement
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing endorsement in PublicEndorsement"))?;

    let endorser_signature = public_endorsement
        .statement_signature
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing endorser_signature in PublicEndorsement"))?;

    let tlog_receipt = public_endorsement
        .tlog_receipt
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing tlog_receipt in PublicEndorsement"))?;

    // Extract raw DER bytes from endorser's verification material for PAE.
    // Note: The Java service signs the raw bytes (DER) of the certificate/key,
    // not the proto.
    let endorser_vm = endorser_signature
        .verification_material
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing verification_material"))?;

    let endorser_raw_vm_bytes = extract_raw_vm_bytes(endorser_vm)?;

    // Verify that the endorser key in the confirmation matches the trusted
    // endorser key, if one is provided.
    if let Some(key) = trusted_endorser_key {
        let endorser_public_key_der =
            extract_public_key_der(endorser_vm).context("extracting endorser public key DER")?;
        anyhow::ensure!(
            key_util::equal_keys(&endorser_public_key_der, &key.raw)
                .context("comparing endorser keys")?,
            "endorser public key in PES confirmation does not match trusted endorser key"
        );
    }

    // Construct the Pre-Authentication Encoding (PAE) canonical byte string.
    let pae_bytes = pae::calculate(
        &endorsement.serialized,
        endorser_raw_vm_bytes,
        &endorser_signature.signature,
        &tlog_receipt.entry_id,
    );

    // During PES key rotation, PES dual-signs confirmations with both the old
    // and new keys. Once an older key is retired from `pes_key_set`,
    // verification must still succeed as long as at least one signature matches
    // a trusted key in `pes_key_set` (see b/556647889).
    anyhow::ensure!(
        !public_endorsement.endorsement_signatures.is_empty(),
        "no endorsement signatures found"
    );

    let mut errors = Vec::new();
    let mut verified = false;
    for (idx, pes_signature) in public_endorsement.endorsement_signatures.iter().enumerate() {
        match verify_single_pes_signature(pes_signature, pes_key_set, &pae_bytes, &tsa_roots) {
            Ok(()) => {
                verified = true;
                break;
            }
            Err(err) => {
                errors.push((idx, err));
            }
        }
    }

    if !verified {
        return Err(join_indexed_errors(
            "verifying PES endorsement signatures",
            "signature",
            errors,
        ));
    }

    let actual_digest = Sha256::from_contents(&endorsement.serialized);
    let expected_digest = Sha256::from_contents(expected_endorsement_bytes);

    anyhow::ensure!(
        actual_digest == expected_digest,
        "endorsement digest mismatch: expected {}, actual {}",
        expected_digest.to_hex(),
        actual_digest.to_hex()
    );

    Ok(())
}

fn join_indexed_errors(
    action: &str,
    item_label: &str,
    mut errors: Vec<(usize, anyhow::Error)>,
) -> anyhow::Error {
    let total = errors.len();
    let (last_idx, last_err) = errors.pop().expect("errors must not be empty");
    let mut details: Vec<String> =
        errors.iter().map(|(idx, err)| format!("{item_label}[{idx}]: {err:#}")).collect();
    details.push(format!("{item_label}[{last_idx}]"));
    last_err.context(format!("{action} ({total} tried): {}", details.join("; ")))
}

fn verify_single_pes_signature(
    pes_signature: &PesSignature,
    pes_key_set: &VerifyingKeySet,
    pae_bytes: &[u8],
    tsa_roots: &TsaRoots,
) -> anyhow::Result<()> {
    let pes_vm = pes_signature
        .verification_material
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing PES verification_material"))?;

    let (pes_public_key_der, pes_cert) = extract_public_key_and_cert(pes_vm)?;

    let trusted_key =
        pes_key_set.keys.iter().find(|k| k.raw == pes_public_key_der).ok_or_else(|| {
            let trusted_lengths: Vec<usize> =
                pes_key_set.keys.iter().map(|k| k.raw.len()).collect();
            anyhow::anyhow!(
                "PES public key not found in trusted key set.\n\
                 Expected key (from signature): {} bytes (hex: {})\n\
                 Trusted keys lengths: {:?}",
                pes_public_key_der.len(),
                hex::encode(&pes_public_key_der),
                trusted_lengths
            )
        })?;

    match trusted_key.r#type() {
        KeyType::Undefined => anyhow::bail!("Undefined key type"),
        KeyType::EcdsaP256Sha256 => {
            key_util::verify_signature_ecdsa(
                &pes_signature.signature,
                pae_bytes,
                &pes_public_key_der,
            )
            .context("failed to verify ECDSA signature")?;
        }
        KeyType::RsaSha2256 => {
            key_util::verify_signature_rsa(
                &pes_signature.signature,
                pae_bytes,
                &pes_public_key_der,
            )
            .context("failed to verify RSA signature")?;
        }
    }

    if let TsaRoots::Roots(tsa_root_certs) = tsa_roots {
        anyhow::ensure!(
            !pes_signature.time_stamp_token.is_empty(),
            time_stamp_token::TimeStampTokenError::MissingTimeStampToken
        );
        let pes_cert = pes_cert.as_ref().ok_or_else(|| {
            anyhow::anyhow!(
                "verification material for PES signature must be an X.509 certificate when timestamp token is present"
            )
        })?;
        let mut token_errors = Vec::new();
        let mut token_verified = false;
        for (idx, token) in pes_signature.time_stamp_token.iter().enumerate() {
            match time_stamp_token::verify_time_stamp_token(
                &token.der_bytes,
                &pes_signature.signature,
                tsa_root_certs,
            ) {
                Ok(gen_time) => match x509::verify_cert_validity_contains(pes_cert, gen_time)
                    .context("checking PES certificate validity")
                {
                    Ok(()) => {
                        token_verified = true;
                        break;
                    }
                    Err(err) => {
                        token_errors.push((idx, err));
                    }
                },
                Err(err) => {
                    token_errors.push((idx, anyhow::Error::new(err)));
                }
            }
        }
        if !token_verified {
            return Err(join_indexed_errors(
                "verifying RFC 3161 timestamp tokens",
                "time_stamp_token",
                token_errors,
            ));
        }
    }

    Ok(())
}

/// Verifies a PES signed endorsement against a reference value.
///
/// Validates the PES confirmation signature, optional RFC 3161 TSA timestamp
/// tokens, publisher ID, required claims, validity period, and subject digest.
///
/// # Arguments
///
/// * `current_time`: Current UTC time as an [`Instant`].
/// * `endorsement`: Endorsement containing the serialized in-toto statement.
/// * `pes_confirmation`: Serialized `PublicEndorsement` from PES.
/// * `ref_value`: Trusted PES key set, optional TSA reference value, publisher
///   ID, and additional required claims.
pub fn verify_pes_endorsement(
    current_time: Instant,
    endorsement: &Endorsement,
    pes_confirmation: &[u8],
    ref_value: &PesEndorsementReferenceValue,
) -> anyhow::Result<DefaultStatement> {
    // 1. Validate inputs on ref_value first to fail fast before doing
    //    cryptographic operations.
    let key_set = ref_value.key_set.as_ref().context("missing PES key set")?;

    anyhow::ensure!(
        !ref_value.publisher_id.is_empty(),
        "publisher_id in reference value must not be empty"
    );

    if let Some(ref add_claims) = ref_value.additional_required_claims
        && add_claims.claims.iter().any(|c| c.r#type == PUBLISHER_CLAIM_TYPE)
    {
        anyhow::bail!(
            "invalid argument: additional_required_claims must not contain the publisher_id claim"
        );
    }

    // 2. Verify PES signature and optional RFC 3161 TSA timestamp tokens.
    verify_pes_confirmation(
        pes_confirmation,
        key_set,
        &endorsement.serialized,
        None,
        ref_value.tsa.as_ref(),
    )
    .context("verifying PES confirmation")?;

    // 3. Build the required claims for validation, including the Publisher ID
    //    claim.
    let mut combined_required_claims =
        ref_value.additional_required_claims.clone().unwrap_or_default();
    // `validate` only falls back to the deprecated `claim_types` when `claims`
    // is empty, which is never the case once the publisher claim is added, so
    // fold them into `claims` first.
    #[allow(deprecated)]
    if combined_required_claims.claims.is_empty() {
        combined_required_claims.claims =
            core::mem::take(&mut combined_required_claims.claim_types)
                .into_iter()
                .map(|r#type| Claim { r#type, annotations: Default::default() })
                .collect();
    }
    let mut publisher_annotations = alloc::collections::BTreeMap::new();
    publisher_annotations.insert("publisher_id".to_string(), ref_value.publisher_id.clone());
    combined_required_claims.claims.push(Claim {
        r#type: PUBLISHER_CLAIM_TYPE.to_string(),
        annotations: publisher_annotations,
    });

    // 4. Parse and validate the statement using Statement::validate from
    //    statement.rs.
    let statement =
        parse_statement(&endorsement.serialized).context("parsing endorsement statement")?;

    let subject_digest = if endorsement.subject.is_empty() {
        None
    } else {
        Some(raw_to_hex_digest(&raw_digest_from_contents(&endorsement.subject)))
    };
    statement
        .validate(subject_digest, current_time, &combined_required_claims)
        .context("validating endorsement statement")?;

    Ok(statement)
}

fn extract_raw_vm_bytes(vm: &ProtoVerificationMaterial) -> anyhow::Result<&[u8]> {
    let vm_oneof = vm
        .verification_material
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing verification_material oneof"))?;

    match vm_oneof {
        VerificationMaterial::X509Certificate(cert) => Ok(&cert.der_bytes),
        VerificationMaterial::EcdsaP256Sha256(pubkey) => Ok(&pubkey.der_bytes),
    }
}

fn extract_public_key_der(vm: &ProtoVerificationMaterial) -> anyhow::Result<Vec<u8>> {
    extract_public_key_and_cert(vm).map(|(spki_der, _)| spki_der)
}

fn extract_public_key_and_cert(
    vm: &ProtoVerificationMaterial,
) -> anyhow::Result<(Vec<u8>, Option<x509_cert::Certificate>)> {
    let vm_oneof = vm
        .verification_material
        .as_ref()
        .ok_or_else(|| anyhow::anyhow!("missing verification_material oneof"))?;

    match vm_oneof {
        VerificationMaterial::X509Certificate(cert) => {
            let parsed_cert = x509_cert::Certificate::from_der(&cert.der_bytes)
                .map_err(|e| anyhow::anyhow!("failed to parse PES X.509 cert: {e}"))?;
            let spki_der = parsed_cert
                .tbs_certificate
                .subject_public_key_info
                .to_der()
                .map_err(|e| anyhow::anyhow!("failed to serialize SPKI: {e}"))?;
            Ok((spki_der, Some(parsed_cert)))
        }
        VerificationMaterial::EcdsaP256Sha256(pubkey) => Ok((pubkey.der_bytes.to_vec(), None)),
    }
}

/// Decodes a PES confirmation from JSON format.
fn parse_pes_confirmation(pes_confirmation_bytes: &[u8]) -> anyhow::Result<PublicEndorsement> {
    let json_val = json::PublicEndorsement::try_from(pes_confirmation_bytes)
        .context("failed to parse PES confirmation JSON")?;

    // Only attempt to parse as a PES JSON confirmation if it looks like an
    // object that belongs to us, avoiding false positives on random valid JSON
    // strings/numbers.
    if json_val.statement.is_none() && json_val.name.is_none() {
        anyhow::bail!("JSON does not look like a PES confirmation");
    }

    Ok(PublicEndorsement::from(json_val))
}
