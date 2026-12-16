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
#[cfg(test)]
mod trust_anchor_tests;

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

use anyhow::Context;
use const_oid::db::rfc5912::{ID_EC_PUBLIC_KEY, RSA_ENCRYPTION};
use intoto::statement::{DefaultStatement, parse_statement};
use oak_digest::{Sha256, raw_digest_from_contents, raw_to_hex_digest};
use oak_proto_rust::{
    google::pes::v1::{
        PublicEndorsement, Signature as PesSignature,
        VerificationMaterial as ProtoVerificationMaterial,
        verification_material::VerificationMaterial,
    },
    oak::attestation::v1::{
        CertificateTrustAnchorSet, Claim, Endorsement, KeyType, PesEndorsementReferenceValue,
        TsaReferenceValue, VerifyingKey, VerifyingKeySet,
        certificate_trust_anchor::SigningLeafConstraints, tsa_reference_value,
    },
};
use oak_time::Instant;
use x509_cert::{
    der::{Decode, Encode},
    ext::pkix::{KeyUsages, SubjectAltName, name::GeneralName},
};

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

/// One independently trusted way to verify a PES signature, parsed from a PES
/// reference value.
#[allow(clippy::large_enum_variant)]
enum PesSignatureVerifier<'a> {
    /// An entry of `trust_anchor_set`: the PES certificate must be `cert`
    /// itself or be issued directly by it, and satisfy `leaf_constraints`.
    TrustAnchor { cert: x509_cert::Certificate, leaf_constraints: &'a SigningLeafConstraints },
    /// The legacy `key_set`: the PES public key must be one of its keys.
    KeySet(&'a VerifyingKeySet),
}

/// Parses and validates the PES signature verifiers of a PES reference value
/// upfront: each anchor of `trust_anchor_set` first, then `key_set`. A PES
/// signature is accepted if it verifies with any one of them, so there must be
/// at least one.
fn parse_pes_signature_verifiers<'a>(
    key_set: Option<&'a VerifyingKeySet>,
    trust_anchor_set: Option<&'a CertificateTrustAnchorSet>,
) -> anyhow::Result<Vec<PesSignatureVerifier<'a>>> {
    let mut verifiers = Vec::new();
    if let Some(trust_anchor_set) = trust_anchor_set {
        anyhow::ensure!(
            !trust_anchor_set.trust_anchors.is_empty(),
            "trust_anchor_set.trust_anchors must not be empty"
        );
        for (idx, anchor) in trust_anchor_set.trust_anchors.iter().enumerate() {
            let cert = x509_cert::Certificate::from_der(&anchor.trusted_certificate_der)
                .map_err(x509::X509Error::from)
                .with_context(|| format!("parsing trust_anchors[{idx}]"))?;
            let leaf_constraints = anchor.signing_leaf_constraints.as_ref().with_context(|| {
                format!("trust_anchors[{idx}]: signing_leaf_constraints must be set")
            })?;
            if let SigningLeafConstraints::AllowedSpiffeIds(allowed) = leaf_constraints {
                anyhow::ensure!(
                    !allowed.value.is_empty(),
                    "trust_anchors[{idx}]: allowed_spiffe_ids must not be empty"
                );
            }
            verifiers.push(PesSignatureVerifier::TrustAnchor { cert, leaf_constraints });
        }
    }
    verifiers.extend(key_set.map(PesSignatureVerifier::KeySet));
    anyhow::ensure!(
        !verifiers.is_empty(),
        "missing PES verification configuration: expected key_set or trust_anchor_set"
    );
    Ok(verifiers)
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
    verify_pes_confirmation_with_verifiers(
        pes_confirmation_bytes,
        &[PesSignatureVerifier::KeySet(pes_key_set)],
        expected_endorsement_bytes,
        trusted_endorser_key,
        tsa_ref_value,
        Instant::UNIX_EPOCH,
    )
}

/// Verifies a PES confirmation with already parsed `verifiers`.
fn verify_pes_confirmation_with_verifiers(
    pes_confirmation_bytes: &[u8],
    verifiers: &[PesSignatureVerifier<'_>],
    expected_endorsement_bytes: &[u8],
    trusted_endorser_key: Option<&VerifyingKey>,
    tsa_ref_value: Option<&TsaReferenceValue>,
    current_time: Instant,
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
    // and new keys. Once an older key or trust anchor is retired, verification
    // must still succeed as long as at least one signature verifies (see
    // b/556647889).
    anyhow::ensure!(
        !public_endorsement.endorsement_signatures.is_empty(),
        "no endorsement signatures found"
    );

    let mut errors = Vec::new();
    let mut verified = false;
    for (idx, pes_signature) in public_endorsement.endorsement_signatures.iter().enumerate() {
        match verify_single_pes_signature(
            pes_signature,
            verifiers,
            &pae_bytes,
            &tsa_roots,
            current_time,
        ) {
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

/// Verifies one PES signature with each verifier in turn, succeeding on the
/// first one that accepts it.
fn verify_single_pes_signature(
    pes_signature: &PesSignature,
    verifiers: &[PesSignatureVerifier<'_>],
    pae_bytes: &[u8],
    tsa_roots: &TsaRoots,
    current_time: Instant,
) -> anyhow::Result<()> {
    let signature_timestamps = get_signature_timestamps_if_required(pes_signature, tsa_roots);
    let signature_timestamps = signature_timestamps.as_deref();

    let mut errors = Vec::new();
    for (idx, verifier) in verifiers.iter().enumerate() {
        let result = match verifier {
            PesSignatureVerifier::TrustAnchor { cert, leaf_constraints } => {
                verify_with_trust_anchor(
                    pes_signature,
                    pae_bytes,
                    cert,
                    leaf_constraints,
                    signature_timestamps,
                    current_time,
                )
            }
            PesSignatureVerifier::KeySet(key_set) => {
                verify_with_key_set(pes_signature, key_set, pae_bytes, signature_timestamps)
            }
        };
        match result {
            Ok(()) => return Ok(()),
            Err(err) => errors.push((idx, err)),
        }
    }
    // With a single verifier, report its error as is.
    if errors.len() == 1 {
        return Err(errors.remove(0).1);
    }
    Err(join_indexed_errors("verifying PES signature", "verifier", errors))
}

/// Verifies a PES signature against the key set. Succeeds if the PES public
/// key of the signature:
/// - is one of the keys in `pes_key_set`,
/// - is the key that signed `pae_bytes`,
/// - comes in an X.509 certificate that is valid at some timestamp in
///   `signature_timestamps`, unless `signature_timestamps` is `None`.
fn verify_with_key_set(
    pes_signature: &PesSignature,
    pes_key_set: &VerifyingKeySet,
    pae_bytes: &[u8],
    signature_timestamps: Option<&[Instant]>,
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

    if let Some(signature_timestamps) = signature_timestamps {
        let pes_cert = pes_cert.as_ref().ok_or_else(|| {
            anyhow::anyhow!(
                "verification material for PES signature must be an X.509 certificate when TSA verification is enabled"
            )
        })?;
        anyhow::ensure!(
            signature_timestamps
                .iter()
                .any(|&timestamp| x509::verify_cert_validity_contains(pes_cert, timestamp).is_ok()),
            no_valid_signature_timestamp(pes_signature)
        );
    }

    Ok(())
}

/// Returns the verified timestamps of `pes_signature` if `tsa_roots` requires
/// a timestamp, and `None` otherwise.
fn get_signature_timestamps_if_required(
    pes_signature: &PesSignature,
    tsa_roots: &TsaRoots,
) -> Option<Vec<Instant>> {
    match tsa_roots {
        TsaRoots::Disabled => None,
        TsaRoots::Roots(tsa_root_certs) => {
            Some(get_verified_signature_timestamps(pes_signature, tsa_root_certs))
        }
    }
}

/// Returns the timestamps of the RFC 3161 tokens of `pes_signature` that
/// verify under `tsa_root_certs`. Tokens that do not verify are skipped.
fn get_verified_signature_timestamps(
    pes_signature: &PesSignature,
    tsa_root_certs: &[x509_cert::Certificate],
) -> Vec<Instant> {
    pes_signature
        .time_stamp_token
        .iter()
        .filter_map(|token| {
            time_stamp_token::verify_time_stamp_token(
                &token.der_bytes,
                &pes_signature.signature,
                tsa_root_certs,
            )
            .ok()
        })
        .collect()
}

/// The error for a PES signature that has no verified timestamp at which its
/// certificate is valid: either it carries no RFC 3161 token, or none of its
/// tokens gives such a timestamp.
fn no_valid_signature_timestamp(pes_signature: &PesSignature) -> anyhow::Error {
    let error = if pes_signature.time_stamp_token.is_empty() {
        time_stamp_token::TimeStampTokenError::MissingTimeStampToken
    } else {
        time_stamp_token::TimeStampTokenError::NoValidSignatureTimestamp
    };
    anyhow::Error::new(error).context("verifying RFC 3161 timestamp tokens")
}

/// Verifies a PES signature against a single trust anchor. Succeeds if the
/// PES leaf certificate of the signature:
/// - satisfies `leaf_constraints`,
/// - is `anchor` itself or is issued directly by it,
/// - is valid, together with `anchor`, at `current_time` if
///   `signature_timestamps` is `None`, and otherwise at some timestamp in
///   `signature_timestamps`,
/// - holds the key that signed `pae_bytes`.
fn verify_with_trust_anchor(
    pes_signature: &PesSignature,
    pae_bytes: &[u8],
    anchor: &x509_cert::Certificate,
    leaf_constraints: &SigningLeafConstraints,
    signature_timestamps: Option<&[Instant]>,
    current_time: Instant,
) -> anyhow::Result<()> {
    let Some(VerificationMaterial::X509Certificate(pes_cert)) = pes_signature
        .verification_material
        .as_ref()
        .and_then(|vm| vm.verification_material.as_ref())
    else {
        anyhow::bail!(
            "trust_anchor_set verification requires X.509 certificate verification material"
        );
    };
    let leaf = &x509_cert::Certificate::from_der(&pes_cert.der_bytes)
        .map_err(x509::X509Error::from)
        .context("parsing PES X.509 cert")?;

    match leaf_constraints {
        SigningLeafConstraints::Skip(_) => {}
        SigningLeafConstraints::AllowedSpiffeIds(allowed) => {
            let uri = single_uri_san(leaf);
            anyhow::ensure!(
                uri.as_ref().is_some_and(|uri| allowed.value.contains(uri)),
                "PES leaf URI SAN {uri:?} is not in allowed_spiffe_ids"
            );
        }
    }

    let verify_chain = |validation_time| {
        x509::verify_certificate_chain(
            leaf,
            &[],
            core::slice::from_ref(anchor),
            validation_time,
            KeyUsages::DigitalSignature.into(),
            None,
        )
        .context("verifying PES certificate chain")
    };
    match signature_timestamps {
        None => verify_chain(current_time)?,
        Some(signature_timestamps) => anyhow::ensure!(
            signature_timestamps.iter().any(|&timestamp| verify_chain(timestamp).is_ok()),
            no_valid_signature_timestamp(pes_signature)
        ),
    }

    let spki = &leaf.tbs_certificate.subject_public_key_info;
    let sig_alg = match spki.algorithm.oid {
        RSA_ENCRYPTION => x509::SignatureAlgorithm::RsaPkcs1v15(x509::DigestAlgorithm::Sha256),
        ID_EC_PUBLIC_KEY => x509::SignatureAlgorithm::Ecdsa(x509::DigestAlgorithm::Sha256),
        oid => {
            return Err(x509::X509Error::UnsupportedSignatureAlgorithm(oid))
                .context("resolving PES leaf signature algorithm");
        }
    };
    x509::verify_spki_signature(spki, sig_alg, pae_bytes, &pes_signature.signature)
        .context("verifying PES PAE signature")
}

/// Returns the URI in `leaf`'s `SubjectAltName` extension if it holds exactly
/// one URI, as SPIFFE X.509-SVID §2
/// (<https://github.com/spiffe/spiffe/blob/main/standards/X509-SVID.md#2-spiffe-id>)
/// requires, and `None` otherwise.
fn single_uri_san(leaf: &x509_cert::Certificate) -> Option<String> {
    let (_critical, san) = leaf.tbs_certificate.get::<SubjectAltName>().ok().flatten()?;
    let mut uris = san.0.iter().filter_map(|gn| match gn {
        GeneralName::UniformResourceIdentifier(uri) => Some(uri.as_str()),
        _ => None,
    });
    let uri = uris.next()?;
    uris.next().is_none().then(|| uri.to_string())
}

/// Verifies a PES signed endorsement against a reference value.
///
/// Validates the PES confirmation signature (against `trust_anchor_set` or
/// `key_set`), optional RFC 3161 TSA timestamp tokens, publisher ID, required
/// claims, validity period, and subject digest.
///
/// # Arguments
///
/// * `current_time`: Current UTC time as an [`Instant`].
/// * `endorsement`: Endorsement containing the serialized in-toto statement.
/// * `pes_confirmation`: Serialized `PublicEndorsement` from PES.
/// * `ref_value`: Trusted PES key set and/or certificate trust anchor set,
///   optional TSA reference value, publisher ID, and additional required
///   claims.
pub fn verify_pes_endorsement(
    current_time: Instant,
    endorsement: &Endorsement,
    pes_confirmation: &[u8],
    ref_value: &PesEndorsementReferenceValue,
) -> anyhow::Result<DefaultStatement> {
    // 1. Validate inputs on ref_value first to fail fast before doing
    //    cryptographic operations.
    let verifiers = parse_pes_signature_verifiers(
        ref_value.key_set.as_ref(),
        ref_value.trust_anchor_set.as_ref(),
    )?;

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
    verify_pes_confirmation_with_verifiers(
        pes_confirmation,
        &verifiers,
        &endorsement.serialized,
        None,
        ref_value.tsa.as_ref(),
        current_time,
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
