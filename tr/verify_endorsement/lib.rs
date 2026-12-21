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

//! Contains endorsement verification. The actual exported function
//! is oak_attestation_verification::verify_endorsement() which differs
//! from the one here just in the return type.

#![no_std]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};

use anyhow::Context;
use c2sp::{Policy, TLogProof};
use intoto::statement::{DefaultStatement, parse_statement};
use key_util::{convert_pem_to_raw, verify_signature};
use oak_digest::{raw_digest_from_contents, raw_to_hex_digest};
use oak_proto_rust::oak::attestation::v1::{
    C2sptLogProofReferenceValue, Claim, ClaimReferenceValue, Endorsement,
    EndorsementReferenceValue, KeyType, Signature, SignedEndorsement, SkipVerification,
    TLogReferenceValues, TLogVerificationResults, VerifyingKey, VerifyingKeyReferenceValue,
    VerifyingKeySet, endorsement::Format, t_log_reference_values,
    t_log_verification_results::Status, verifying_key_reference_value,
};
use oak_time::Instant;
use rekor::log_entry::{Body, LogEntry, verify_rekor_log_entry};

/// No attempt will be made to decode the attachment of a firmware-type
/// binary unless this claim is present in the endorsement.
pub const FIRMWARE_CLAIM_TYPE: &str =
    "https://github.com/project-oak/oak/blob/main/docs/tr/claim/10271.md";

/// No attempt will be made to decode the attachment of a kernel-type
/// binary unless this claim is present in the endorsement.
pub const KERNEL_CLAIM_TYPE: &str =
    "https://github.com/project-oak/oak/blob/main/docs/tr/claim/98982.md";

/// Creates a `SignedEndorsement` from ingredients.
///
/// Arguments:
/// - serialized_endorsement: The actual endorsement as JSON.
/// - signature: The raw signature over the endorsement.
/// - key_id: The key ID for identifying the verifying key among several.
/// - subject: The endorsed subject, if needed for the verification. Optional
///   and empty in most cases.
/// - rekor_log_entry: The serialized Rekor log entry as JSON. Leave empty if
///   unavailable.
/// - pes_confirmation: The serialized PES confirmation. Leave empty if
///   unavailable.
pub fn create_signed_endorsement(
    serialized_endorsement: &[u8],
    signature: &[u8],
    key_id: u32,
    subject: &[u8],
    log_entry: &[u8],
    pes_confirmation: &[u8],
) -> SignedEndorsement {
    let endorsement = Endorsement {
        format: Format::EndorsementFormatJsonIntoto.into(),
        serialized: serialized_endorsement.to_vec(),
        subject: subject.to_vec(),
    };
    SignedEndorsement {
        endorsement: Some(endorsement),
        signature: Some(Signature { key_id, raw: signature.to_vec() }),
        rekor_log_entry: log_entry.to_vec(),
        pes_confirmation: pes_confirmation.to_vec(),
        ..Default::default()
    }
}

/// Creates a `ClaimReferenceValue` from a collection of claim type strings.
pub fn create_claim_reference_value<T: AsRef<str>>(
    claim_types: impl IntoIterator<Item = T>,
) -> ClaimReferenceValue {
    let claims = claim_types
        .into_iter()
        .map(|claim_type| Claim {
            r#type: claim_type.as_ref().into(),
            annotations: Default::default(),
        })
        .collect();
    ClaimReferenceValue { claims, ..Default::default() }
}

/// Creates an `EndorsementReferenceValue` from ingredients.
pub fn create_endorsement_reference_value(
    endorser_key: VerifyingKey,
    claim_types: Vec<String>,
    tlog: TLogReferenceValues,
) -> EndorsementReferenceValue {
    EndorsementReferenceValue {
        endorser: Some(VerifyingKeySet { keys: [endorser_key].to_vec(), ..Default::default() }),
        required_claims: Some(create_claim_reference_value(claim_types)),
        tlog: Some(tlog),
        ..Default::default()
    }
}

/// Creates a `VerifyingKey` instance from a PEM key.
pub fn create_verifying_key_from_pem(public_key_pem: &str, key_id: u32) -> VerifyingKey {
    let public_key_raw = convert_pem_to_raw(public_key_pem).expect("failed to convert key");
    VerifyingKey { r#type: KeyType::EcdsaP256Sha256.into(), key_id, raw: public_key_raw }
}

/// Creates a `VerifyingKey` instance from a raw key.
pub fn create_verifying_key_from_raw(public_key_raw: &[u8], key_id: u32) -> VerifyingKey {
    VerifyingKey { r#type: KeyType::EcdsaP256Sha256.into(), key_id, raw: public_key_raw.to_vec() }
}

/// Creates a `VerifyingKeyReferenceValue` instance from a key set.
pub fn create_verifying_key_reference_value(
    key_set: Option<VerifyingKeySet>,
) -> VerifyingKeyReferenceValue {
    VerifyingKeyReferenceValue {
        r#type: {
            match key_set {
                Some(ks) => Some(verifying_key_reference_value::Type::Verify(ks)),
                None => Some(verifying_key_reference_value::Type::Skip(SkipVerification {})),
            }
        },
    }
}

/// Creates a `TLogReferenceValues` instance from ingredients.
fn create_tlog_reference_values(
    strategy: t_log_reference_values::Strategy,
    rekor_key: Option<VerifyingKey>,
    c2sp_policy: Option<String>,
) -> TLogReferenceValues {
    let rekor = rekor_key.map(|k| VerifyingKeySet { keys: [k].to_vec(), ..Default::default() });
    let c2sp = c2sp_policy.map(|p| C2sptLogProofReferenceValue { policy: p });
    TLogReferenceValues { strategy: Some(strategy), rekor, c2sp, ..Default::default() }
}

/// Creates an empty `TLogReferenceValues` instance which skips verification.
pub fn create_tlog_reference_values_skip() -> TLogReferenceValues {
    create_tlog_reference_values(
        t_log_reference_values::Strategy::Skip(SkipVerification {}),
        None,
        None,
    )
}

/// Creates a `TLogReferenceValues` instance which verifies all populated
/// fields.
pub fn create_tlog_reference_values_all(
    rekor_key: Option<VerifyingKey>,
    c2sp_policy: Option<String>,
) -> TLogReferenceValues {
    create_tlog_reference_values(t_log_reference_values::Strategy::All(()), rekor_key, c2sp_policy)
}

/// Verifies a signed endorsement against a reference value.
///
/// Returns the parsed statement and, for reference values that use
/// `ref_value.tlog`, the per-log t-log verification results. The deprecated
/// `ref_value.rekor` path returns `None`. The `TLogVerificationResults` record
/// is not authoritative and should not be used for any security-critical
/// decisions.
///
/// `now_utc_millis`: The current time in milliseconds UTC since Unix Epoch.
/// `signed_endorsement`: The endorsement along with signature and (optional)
///     any receipts from t-log like entities.
/// `ref_value`: A reference value containing e.g. the public keys needed
///     for the verification. The deprecated fields `endorser_public_key` and
///     `rekor_public_key` will be ignored.
pub fn verify_endorsement(
    now_utc_millis: i64,
    signed_endorsement: &SignedEndorsement,
    ref_value: &EndorsementReferenceValue,
) -> anyhow::Result<(DefaultStatement, Option<TLogVerificationResults>)> {
    let endorsement =
        signed_endorsement.endorsement.as_ref().context("no endorsement in signed endorsement")?;
    let signature =
        signed_endorsement.signature.as_ref().context("no signature in signed endorsement")?;
    let endorser_key_set =
        ref_value.endorser.as_ref().context("no endorser key set in signed endorsement")?;
    let required_claims = ref_value.required_claims.as_ref().context("required claims missing")?;

    let trusted_endorser_key =
        endorser_key_set.keys.iter().find(|k| k.key_id == signature.key_id).ok_or_else(|| {
            anyhow::anyhow!("could not find endorser key id {} in key set", signature.key_id)
        })?;

    // The signature verification is also part of log entry verification,
    // so in some cases this check will be dispensable. We verify the
    // signature nonetheless before parsing the endorsement.
    verify_signature(signature, &endorsement.serialized, endorser_key_set)
        .context("verifying signature")?;

    let statement =
        parse_statement(&endorsement.serialized).context("parsing endorsement statement")?;
    let current_time = Instant::from_unix_millis(now_utc_millis);
    let subject_digest = if endorsement.subject.is_empty() {
        None
    } else {
        Some(raw_to_hex_digest(&raw_digest_from_contents(&endorsement.subject)))
    };
    statement
        .validate(subject_digest, current_time, required_claims)
        .context("validating endorsement statement")?;

    let record = if let Some(tlog) = ref_value.tlog.as_ref() {
        let mut record =
            verify_tlog(tlog, signed_endorsement, trusted_endorser_key, now_utc_millis)
                .context("verifying t-log")?;
        record.subject = describe_subject(&statement);
        record.subject_digest = describe_subject_digest(&statement).unwrap_or_default();
        Some(record)
    } else {
        #[allow(deprecated)]
        let rekor_ref_value =
            ref_value.rekor.as_ref().context("no rekor key set in signed endorsement")?;
        match rekor_ref_value.r#type.as_ref() {
            Some(verifying_key_reference_value::Type::Skip(_)) => {}
            Some(verifying_key_reference_value::Type::Verify(key_set)) => {
                let log_entry = &signed_endorsement.rekor_log_entry;
                if log_entry.is_empty() {
                    anyhow::bail!("log entry unavailable but verification was requested");
                }
                let log_entry = verify_rekor_log_entry(
                    log_entry,
                    key_set,
                    &endorsement.serialized,
                    now_utc_millis,
                )
                .context("verifying Rekor log entry")?;
                compare_endorser_public_key(&log_entry, trusted_endorser_key)?;
            }
            None => anyhow::bail!("empty Rekor verifying key set reference value"),
        }
        None
    };

    Ok((statement, record))
}

/// Returns the first subject's name, or its `algorithm:digest` if unnamed.
fn describe_subject(statement: &DefaultStatement) -> String {
    statement
        .subject
        .first()
        .and_then(|subject| {
            if subject.name.is_empty() {
                describe_subject_digest(statement)
            } else {
                Some(subject.name.clone())
            }
        })
        .unwrap_or_else(|| String::from("unknown_subject"))
}

/// Returns the first subject's first digest as `algorithm:digest`.
fn describe_subject_digest(statement: &DefaultStatement) -> Option<String> {
    statement.subject.first().and_then(|subject| {
        subject.digest.iter().next().map(|(algorithm, value)| format!("{algorithm}:{value}"))
    })
}

/// Verifies t-log entries according to the aggregation strategy.
///
/// The strategy determines how individual t-log verification results are
/// combined:
/// - `Skip`: bypasses all t-log verification regardless of what is populated.
/// - `All`: requires every populated t-log verification to pass. If none are
///   populated this is equivalent to `Skip`.
/// - `Any`: requires at least one populated t-log verification to pass. If none
///   are populated, verification always fails.
///
/// All configured verifications are run without short-circuiting so that
/// `TLogVerificationResults` records the status of each log.
fn verify_tlog(
    tlog: &TLogReferenceValues,
    signed_endorsement: &SignedEndorsement,
    trusted_endorser_key: &VerifyingKey,
    now_utc_millis: i64,
) -> anyhow::Result<TLogVerificationResults> {
    let endorsement =
        signed_endorsement.endorsement.as_ref().context("no endorsement in signed endorsement")?;
    let strategy = tlog.strategy.as_ref().context("missing t-log verification strategy")?;

    if matches!(strategy, t_log_reference_values::Strategy::Skip(_)) {
        return Ok(TLogVerificationResults {
            rekor: Status::NotConfigured.into(),
            c2sp: Status::NotConfigured.into(),
            pes: Status::NotConfigured.into(),
            ..Default::default()
        });
    }

    let rekor_outcome = tlog.rekor.as_ref().map(|rekor| {
        verify_rekor_log_entry(
            &signed_endorsement.rekor_log_entry,
            rekor,
            &endorsement.serialized,
            now_utc_millis,
        )
        .context("verifying Rekor log entry")
        .and_then(|log_entry| compare_endorser_public_key(&log_entry, trusted_endorser_key))
    });
    let c2sp_outcome = tlog.c2sp.as_ref().map(|c2sp| {
        verify_c2sp_tlog_proof(
            &signed_endorsement.c2sp_tlog_proof,
            endorsement,
            c2sp,
            trusted_endorser_key,
        )
        .context("verifying C2SP tlog proof")
    });
    let pes_outcome = tlog.pes.as_ref().map(|pes| {
        pes::verify_pes_confirmation(
            &signed_endorsement.pes_confirmation,
            pes,
            &endorsement.serialized,
            Some(trusted_endorser_key),
            Instant::from_unix_millis(now_utc_millis),
        )
        .context("verifying PES confirmation")
    });

    let rekor = Leg::new("Rekor", rekor_outcome, signed_endorsement.rekor_log_entry.is_empty());
    let c2sp = Leg::new("C2SP", c2sp_outcome, signed_endorsement.c2sp_tlog_proof.is_empty());
    let pes = Leg::new("PES", pes_outcome, signed_endorsement.pes_confirmation.is_empty());
    let legs = [&pes, &rekor, &c2sp];

    let record = TLogVerificationResults {
        rekor: rekor.status.into(),
        c2sp: c2sp.status.into(),
        pes: pes.status.into(),
        detail: legs
            .iter()
            .filter_map(|leg| leg.error.as_ref().map(|error| format!("{}: {error}", leg.name)))
            .collect::<Vec<String>>()
            .join("; "),
        ..Default::default()
    };

    let satisfied = match strategy {
        t_log_reference_values::Strategy::Skip(_) => true,
        t_log_reference_values::Strategy::All(_) => legs.iter().all(|leg| leg.satisfies_all()),
        t_log_reference_values::Strategy::Any(_) => legs.iter().any(|leg| leg.satisfies_any()),
    };
    if satisfied {
        return Ok(record);
    }

    anyhow::bail!("t-log verifications failed: {}", record.detail)
}

/// Verification result for a single transparency log (Rekor, C2SP, or PES).
struct Leg {
    name: &'static str,
    status: Status,
    error: Option<String>,
}

impl Leg {
    /// `outcome` is `None` if this log was not configured in the reference
    /// values. If `evidence_absent` is true, status is `Absent` even though
    /// `outcome` is `Err`, so callers can distinguish a missing proof from an
    /// invalid one.
    fn new(name: &'static str, outcome: Option<anyhow::Result<()>>, evidence_absent: bool) -> Self {
        let status = match &outcome {
            None => Status::NotConfigured,
            Some(_) if evidence_absent => Status::Absent,
            Some(Ok(())) => Status::Passed,
            Some(Err(_)) => Status::Failed,
        };
        let error = match outcome {
            Some(Err(error)) => Some(format!("{error:#}")),
            _ => None,
        };
        Leg { name, status, error }
    }

    fn satisfies_all(&self) -> bool {
        matches!(self.status, Status::NotConfigured | Status::Passed)
    }

    fn satisfies_any(&self) -> bool {
        self.status == Status::Passed
    }
}

/// Verifies a C2SP tlog-proof bundle against the given endorsement and
/// reference value.
///
/// The proof must carry `extra_data`: the HashedRekord entry submitted to the
/// tessera log. Verifies Merkle inclusion of that entry, checks that its
/// endorsement hash matches `endorsement.serialized`, and compares the public
/// key embedded in the entry against `trusted_endorser_key`.
fn verify_c2sp_tlog_proof(
    c2sp_tlog_proof: &Vec<u8>,
    endorsement: &Endorsement,
    c2sp_ref: &C2sptLogProofReferenceValue,
    trusted_endorser_key: &VerifyingKey,
) -> anyhow::Result<()> {
    let proof = TLogProof::try_from(c2sp_tlog_proof)?;
    let policy = Policy::try_from(c2sp_ref)?;

    // The entry is a HashedRekord JSON containing the endorsement hash,
    // signature, and endorser public key.
    let entry = proof.extra_data.as_ref().context("proof carries no entry")?;
    proof.verify(&policy, entry).map_err(anyhow::Error::from)?;

    // Parse HashedRekord entry body and verify the endorsement hash matches.
    let body = Body::parse(entry).context("parsing C2SP entry")?;
    body.verify(&endorsement.serialized).context("verifying C2SP entry")?;

    // Compare the endorser key in the entry to the trusted key.
    let entry_public_key =
        body.get_public_key().context("extracting public key from C2SP entry")?;
    if !key_util::equal_keys(&entry_public_key, &trusted_endorser_key.raw)? {
        anyhow::bail!("endorser public key mismatch in C2SP entry");
    }

    Ok(())
}

/// Compares `public_key` against a particular verifying key in the set.
fn compare_endorser_public_key(log_entry: &LogEntry, key: &VerifyingKey) -> anyhow::Result<()> {
    match key.r#type() {
        KeyType::Undefined => anyhow::bail!("Undefined key type"),
        KeyType::EcdsaP256Sha256 => log_entry.compare_public_key(&key.raw),
        // TODO: b/485485449 - Support RSA keys when implementing PES
        // verification.
        KeyType::RsaSha2256 => anyhow::bail!("RSA keys are not supported yet"),
    }
}

pub fn is_firmware_type(statement: &DefaultStatement) -> bool {
    statement.predicate.claims.iter().any(|x| x.r#type == FIRMWARE_CLAIM_TYPE)
}

pub fn is_kernel_type(statement: &DefaultStatement) -> bool {
    statement.predicate.claims.iter().any(|x| x.r#type == KERNEL_CLAIM_TYPE)
}

/// No attempt will be made to decode the attachment of an MPM-type
/// binary unless this claim is present in the endorsement.
pub const MPM_CLAIM_TYPE: &str =
    "https://github.com/project-oak/oak/blob/main/docs/tr/claim/31543.md";

pub fn is_mpm_type(statement: &DefaultStatement) -> bool {
    statement.predicate.claims.iter().any(|x| x.r#type == MPM_CLAIM_TYPE)
}

#[cfg(test)]
mod tests {
    use alloc::{string::ToString, vec};

    use base64::{Engine, engine::general_purpose::STANDARD as B64};
    use c2sp::{Checkpoint, NoteSigningKey, SigningKey};
    use ml_dsa::{MlDsa44, Seed, SigningKey as MlDsaSigningKey};
    use oak_proto_rust::oak::attestation::v1::{
        C2sptLogProofReferenceValue, Endorsement, PesReferenceValue, SignedEndorsement,
    };
    use oak_time::Instant;
    use test_util::EndorsementData;

    use super::*;

    /// Builds a complete proof over `entry`, without witness cosignatures.
    ///
    /// Returns `(proof_text, log_vkey_string)`.
    fn make_test_tlog_proof(
        entry: &[u8],
        origin: &str,
        log_key: &NoteSigningKey,
    ) -> (String, String) {
        use oak_digest::{Sha2Digest as Digest, Sha256Hasher as Sha256};
        let root_hash: [u8; 32] =
            Sha256::new().chain_update([0x00]).chain_update(entry).finalize().into();
        let root_hash = oak_digest::Sha256::from(root_hash);
        let root_b64 = B64.encode(root_hash);
        let signed_payload = alloc::format!("{origin}\n1\n{root_b64}\n");
        let log_sig = log_key.sign(&signed_payload, Instant::UNIX_EPOCH).unwrap();
        let checkpoint = Checkpoint {
            origin: origin.into(),
            tree_size: 1,
            root_hash,
            signed_payload,
            signatures: vec![log_sig],
        };
        let proof = TLogProof {
            index: 0,
            proof_hashes: vec![],
            checkpoint,
            extra_data: Some(entry.into()),
        };
        let vkey = log_key.verifying_key().to_vkey_string();
        (proof.serialize(), vkey)
    }

    /// An endorsement together with the log entry that commits to it.
    struct TestEndorsement {
        /// The bytes the endorser signed, as in `Endorsement::serialized`.
        serialized: Vec<u8>,
        /// The HashedRekord entry Transparent Release appends to the log.
        entry: Vec<u8>,
        /// The endorser key the entry carries.
        key: VerifyingKey,
    }

    impl TestEndorsement {
        fn endorsement(&self) -> Endorsement {
            Endorsement { serialized: self.serialized.clone(), ..Default::default() }
        }
    }

    /// Builds an endorsement and the HashedRekord entry committing to it.
    fn make_test_endorsement(serialized: &[u8]) -> TestEndorsement {
        use oak_digest::{Sha2Digest as Digest, Sha256Hasher as Sha256};
        use p256::ecdsa::signature::Signer;

        let (signing_key, pub_key_der) = create_key_pair(1);
        let signature: p256::ecdsa::Signature = signing_key.sign(serialized);
        let body = serde_json::json!({
            "apiVersion": "0.0.1",
            "kind": "hashedrekord",
            "spec": {
                "data": {
                    "hash": {
                        "algorithm": "sha256",
                        "value": hex::encode(Sha256::digest(serialized))
                    }
                },
                "signature": {
                    "content": B64.encode(signature.to_der().to_bytes()),
                    "publicKey": {
                        "content":
                            B64.encode(::key_util::convert_raw_to_pem(&pub_key_der).as_bytes())
                    }
                }
            }
        });
        TestEndorsement {
            serialized: serialized.to_vec(),
            entry: serde_json::to_vec(&body).unwrap(),
            key: VerifyingKey {
                r#type: KeyType::EcdsaP256Sha256.into(),
                raw: pub_key_der,
                ..Default::default()
            },
        }
    }

    /// Builds a policy string with a log key and `quorum none`.
    fn make_log_policy(vkey: &str) -> String {
        alloc::format!("log {vkey}\nquorum none\n")
    }

    /// Returns an endorser key for tests that fail before the key is examined.
    fn dummy_endorser_key() -> VerifyingKey {
        VerifyingKey { r#type: KeyType::EcdsaP256Sha256.into(), ..Default::default() }
    }

    #[test]
    fn verify_c2sp_tlog_proof_succeeds() {
        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );

        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let c2sp_tlog_proof = proof_text.into_bytes();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &e.endorsement(), &c2sp_ref, &e.key);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_when_proof_missing() {
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let vkey = log_key.verifying_key().to_vkey_string();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };
        let c2sp_tlog_proof = Vec::new();
        let endorsement = Endorsement::default();

        let result = verify_c2sp_tlog_proof(
            &c2sp_tlog_proof,
            &endorsement,
            &c2sp_ref,
            &dummy_endorser_key(),
        );
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("invalid proof header"), "unexpected error: {err}");
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_with_invalid_proof() {
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let vkey = log_key.verifying_key().to_vkey_string();

        let c2sp_tlog_proof = b"not a valid proof".to_vec();
        let endorsement = Endorsement::default();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };

        let result = verify_c2sp_tlog_proof(
            &c2sp_tlog_proof,
            &endorsement,
            &c2sp_ref,
            &dummy_endorser_key(),
        );
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("invalid proof header"), "unexpected error: {err}");
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_when_endorsement_does_not_match_entry() {
        let e = make_test_endorsement(b"correct endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );

        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let c2sp_tlog_proof = proof_text.into_bytes();
        // The entry commits to a different endorsement than the one supplied.
        let endorsement =
            Endorsement { serialized: b"wrong endorsement data".to_vec(), ..Default::default() };
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &endorsement, &c2sp_ref, &e.key);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("verifying C2SP entry"), "unexpected error: {err}");
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_when_entry_is_not_the_logged_leaf() {
        let e = make_test_endorsement(b"test endorsement data");
        let other = make_test_endorsement(b"some other endorsement");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );

        // Build a proof over `other`, then swap in `e`'s entry as the extra
        // data.
        let (proof_text, vkey) = make_test_tlog_proof(&other.entry, origin, &log_key);
        let mut proof = TLogProof::parse(&proof_text).unwrap();
        proof.extra_data = Some(e.entry.clone());

        let c2sp_tlog_proof = proof.serialize().into_bytes();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &e.endorsement(), &c2sp_ref, &e.key);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("root hash mismatch"), "unexpected error: {err}");
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_with_wrong_key() {
        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let other_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[99u8; 32])),
        );

        // Build a proof signed with log_key.
        let (proof_text, _vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        // But use other_key's vkey for verification.
        let wrong_vkey = other_key.verifying_key().to_vkey_string();

        let c2sp_tlog_proof = proof_text.into_bytes();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&wrong_vkey) };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &e.endorsement(), &c2sp_ref, &e.key);
        assert!(result.is_err());
    }

    #[test]
    fn verify_c2sp_tlog_proof_succeeds_with_witness_policy() {
        let e = make_test_endorsement(b"test endorsement data");
        let log_origin = "test.log.example.com/log";
        let witness_origin = "test-witness.example.com";
        let log_key = NoteSigningKey::new(
            log_origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let witness_key = NoteSigningKey::new(
            witness_origin,
            SigningKey::Ed25519CosignatureV1(ed25519_dalek::SigningKey::from_bytes(&[43u8; 32])),
        );

        // Build the checkpoint, then sign it with both the log and a witness.
        use oak_digest::{Sha2Digest as Digest, Sha256Hasher as Sha256};
        let root_hash: [u8; 32] =
            Sha256::new().chain_update([0x00]).chain_update(&e.entry).finalize().into();
        let root_hash = oak_digest::Sha256::from(root_hash);
        let root_b64 = B64.encode(root_hash);
        let signed_payload = alloc::format!("{log_origin}\n1\n{root_b64}\n");
        let log_sig = log_key.sign(&signed_payload, Instant::UNIX_EPOCH).unwrap();
        let cosig = witness_key.sign(&signed_payload, Instant::from_unix_seconds(1000)).unwrap();
        let checkpoint = Checkpoint {
            origin: log_origin.into(),
            tree_size: 1,
            root_hash,
            signed_payload,
            signatures: vec![log_sig, cosig],
        };
        let proof = TLogProof {
            index: 0,
            proof_hashes: vec![],
            checkpoint,
            extra_data: Some(e.entry.clone()),
        };
        let proof_text = proof.serialize();

        // Build a policy requiring this witness, including the log key.
        let log_vkey = log_key.verifying_key().to_vkey_string();
        let witness_vkey = witness_key.verifying_key().to_vkey_string();
        let policy_text = alloc::format!("log {log_vkey}\nwitness w1 {witness_vkey}\nquorum w1\n");

        let c2sp_tlog_proof = proof_text.into_bytes();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: policy_text };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &e.endorsement(), &c2sp_ref, &e.key);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_when_witness_policy_unsatisfied() {
        let e = make_test_endorsement(b"test endorsement data");
        let log_origin = "test.log.example.com/log";
        let witness_origin = "test-witness.example.com";
        let log_key = NoteSigningKey::new(
            log_origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let witness_key = NoteSigningKey::new(
            witness_origin,
            SigningKey::Ed25519CosignatureV1(ed25519_dalek::SigningKey::from_bytes(&[43u8; 32])),
        );

        // Build a proof without any witness cosignatures.
        let (proof_text, log_vkey) = make_test_tlog_proof(&e.entry, log_origin, &log_key);

        // But the policy requires a witness.
        let witness_vkey = witness_key.verifying_key().to_vkey_string();
        let policy_text = alloc::format!("log {log_vkey}\nwitness w1 {witness_vkey}\nquorum w1\n");

        let c2sp_tlog_proof = proof_text.into_bytes();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: policy_text };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &e.endorsement(), &c2sp_ref, &e.key);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("witness quorum not satisfied"), "unexpected error: {err}");
    }

    /// Creates a dummy Rekor `VerifyingKey` for tests.
    fn make_dummy_rekor_key() -> VerifyingKey {
        VerifyingKey { r#type: KeyType::EcdsaP256Sha256.into(), key_id: 1, raw: vec![0u8; 32] }
    }

    /// Builds a Rekor `VerifyingKey` from a raw public key, matching
    /// the pattern used by `EndorsementData`.
    fn make_rekor_key(rekor_public_key: &[u8]) -> VerifyingKey {
        VerifyingKey {
            r#type: KeyType::EcdsaP256Sha256.into(),
            key_id: 1,
            raw: rekor_public_key.to_vec(),
        }
    }

    #[test]
    fn verify_tlog_fails_when_strategy_missing() {
        let tlog = TLogReferenceValues::default();
        let signed_endorsement =
            SignedEndorsement { endorsement: Some(Endorsement::default()), ..Default::default() };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("missing t-log verification strategy"), "unexpected error: {err}");
    }

    #[test]
    fn verify_tlog_skip_succeeds_even_with_invalid_data() {
        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Skip(SkipVerification {}),
            // Populate invalid Rekor + C2SP refs to prove they are truly
            // skipped.
            Some(make_dummy_rekor_key()),
            Some("bogus policy".into()),
        );
        let signed_endorsement =
            SignedEndorsement { endorsement: Some(Endorsement::default()), ..Default::default() };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_ok(), "expected skip to succeed, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_all_succeeds_with_nothing_populated() {
        // All with no verifications populated is equivalent to skip.
        let tlog =
            create_tlog_reference_values(t_log_reference_values::Strategy::All(()), None, None);
        let signed_endorsement =
            SignedEndorsement { endorsement: Some(Endorsement::default()), ..Default::default() };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_all_succeeds_with_valid_rekor() {
        let d = EndorsementData::load_for_rekor_verification();
        let rekor_key = make_rekor_key(&d.rekor_public_key);
        let tlog = create_tlog_reference_values_all(Some(rekor_key), None);
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement {
                serialized: d.endorsement.clone(),
                ..Default::default()
            }),
            rekor_log_entry: d.log_entry.clone(),
            ..Default::default()
        };

        let signature = d.signed_endorsement.signature.as_ref().unwrap();
        let endorser_key_set = d.ref_value.endorser.as_ref().unwrap();
        let trusted_endorser_key =
            endorser_key_set.keys.iter().find(|k| k.key_id == signature.key_id).unwrap();
        let result = verify_tlog(&tlog, &signed_endorsement, trusted_endorser_key, 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_all_succeeds_with_valid_c2sp() {
        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let tlog = create_tlog_reference_values_all(None, Some(make_log_policy(&vkey)));
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(e.endorsement()),
            c2sp_tlog_proof: proof_text.into_bytes(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &e.key, 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_all_fails_when_rekor_log_entry_empty() {
        // Rekor is populated but the signed endorsement has no log entry.
        let tlog = create_tlog_reference_values_all(Some(make_dummy_rekor_key()), None);
        let signed_endorsement =
            SignedEndorsement { endorsement: Some(Endorsement::default()), ..Default::default() };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("verifying Rekor log entry"), "unexpected error: {err}");
    }

    #[test]
    fn verify_tlog_all_fails_when_rekor_log_entry_invalid() {
        let tlog = create_tlog_reference_values_all(Some(make_dummy_rekor_key()), None);
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement::default()),
            rekor_log_entry: b"not valid json".to_vec(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("verifying Rekor log entry"), "unexpected error: {err}");
    }

    #[test]
    fn verify_tlog_all_fails_when_c2sp_invalid() {
        let entry = b"test endorsement data";
        let tlog = create_tlog_reference_values_all(None, Some(make_log_policy("bad+vkey+here")));
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement { serialized: entry.to_vec(), ..Default::default() }),
            c2sp_tlog_proof: b"not a valid proof".to_vec(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
    }

    #[test]
    fn verify_tlog_all_fails_when_rekor_passes_but_c2sp_fails() {
        // Both Rekor and C2SP are populated. Rekor is valid but C2SP will
        // fail because the endorsement data doesn't match the C2SP entry.
        let d = EndorsementData::load_for_rekor_verification();
        let rekor_key = make_rekor_key(&d.rekor_public_key);

        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let tlog = create_tlog_reference_values_all(Some(rekor_key), Some(make_log_policy(&vkey)));
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement {
                serialized: d.endorsement.clone(),
                ..Default::default()
            }),
            rekor_log_entry: d.log_entry.clone(),
            c2sp_tlog_proof: proof_text.into_bytes(),
            ..Default::default()
        };

        // Rekor passes, then C2SP fails (endorsement.serialized != entry).
        let signature = d.signed_endorsement.signature.as_ref().unwrap();
        let endorser_key_set = d.ref_value.endorser.as_ref().unwrap();
        let trusted_endorser_key =
            endorser_key_set.keys.iter().find(|k| k.key_id == signature.key_id).unwrap();
        let result = verify_tlog(&tlog, &signed_endorsement, trusted_endorser_key, 0);
        assert!(result.is_err(), "expected C2SP to fail");
        let err = result.unwrap_err().to_string();
        assert!(err.contains("C2SP"), "expected C2SP error, got: {err}");
    }

    #[test]
    fn verify_tlog_any_succeeds_with_valid_rekor() {
        let d = EndorsementData::load_for_rekor_verification();
        let rekor_key = make_rekor_key(&d.rekor_public_key);
        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            Some(rekor_key),
            None,
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement {
                serialized: d.endorsement.clone(),
                ..Default::default()
            }),
            rekor_log_entry: d.log_entry.clone(),
            ..Default::default()
        };

        let signature = d.signed_endorsement.signature.as_ref().unwrap();
        let endorser_key_set = d.ref_value.endorser.as_ref().unwrap();
        let trusted_endorser_key =
            endorser_key_set.keys.iter().find(|k| k.key_id == signature.key_id).unwrap();
        let result = verify_tlog(&tlog, &signed_endorsement, trusted_endorser_key, 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_any_succeeds_when_c2sp_valid() {
        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            None,
            Some(make_log_policy(&vkey)),
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(e.endorsement()),
            c2sp_tlog_proof: proof_text.into_bytes(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &e.key, 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_any_succeeds_when_rekor_fails_but_c2sp_valid() {
        // Rekor is populated but will fail; C2SP is valid and should make
        // the overall `Any` strategy succeed.
        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            Some(make_dummy_rekor_key()),
            Some(make_log_policy(&vkey)),
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(e.endorsement()),
            // Rekor log entry is empty so Rekor verification will fail.
            c2sp_tlog_proof: proof_text.into_bytes(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &e.key, 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_any_fails_when_nothing_populated() {
        let tlog =
            create_tlog_reference_values(t_log_reference_values::Strategy::Any(()), None, None);
        let signed_endorsement =
            SignedEndorsement { endorsement: Some(Endorsement::default()), ..Default::default() };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("t-log verifications failed"), "unexpected error: {err}");
    }

    #[test]
    fn verify_tlog_any_fails_when_only_rekor_populated_and_fails() {
        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            Some(make_dummy_rekor_key()),
            None,
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement::default()),
            rekor_log_entry: b"not valid json".to_vec(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("Rekor"), "expected Rekor error in: {err}");
    }

    #[test]
    fn verify_tlog_any_fails_when_all_populated_fail() {
        let entry = b"test endorsement data";
        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            None,
            Some(make_log_policy("bad+vkey+here")),
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement { serialized: entry.to_vec(), ..Default::default() }),
            c2sp_tlog_proof: b"not a valid proof".to_vec(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(err.contains("t-log verifications failed"), "unexpected error: {err}");
    }

    #[test]
    fn verify_tlog_any_fails_when_both_rekor_and_c2sp_fail() {
        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            Some(make_dummy_rekor_key()),
            Some(make_log_policy("bad+vkey+here")),
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement::default()),
            rekor_log_entry: b"not valid json".to_vec(),
            c2sp_tlog_proof: b"not a valid proof".to_vec(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &VerifyingKey::default(), 0);
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        // Both errors should appear in the message.
        assert!(err.contains("Rekor"), "expected Rekor error in: {err}");
        assert!(err.contains("C2SP"), "expected C2SP error in: {err}");
    }

    /// Builds `any` reference values with both C2SP and PES populated. PES has
    /// neither a key set nor trust anchors, so PES verification always fails.
    fn tlog_any_with_c2sp_and_failing_pes(c2sp_policy: String) -> TLogReferenceValues {
        TLogReferenceValues {
            strategy: Some(t_log_reference_values::Strategy::Any(())),
            c2sp: Some(C2sptLogProofReferenceValue { policy: c2sp_policy }),
            pes: Some(PesReferenceValue::default()),
            ..Default::default()
        }
    }

    fn endorsement_with_c2sp_proof() -> (TestEndorsement, SignedEndorsement, String) {
        let endorsement = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let (proof_text, vkey) = make_test_tlog_proof(&endorsement.entry, origin, &log_key);
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(endorsement.endorsement()),
            c2sp_tlog_proof: proof_text.into_bytes(),
            ..Default::default()
        };
        (endorsement, signed_endorsement, make_log_policy(&vkey))
    }

    #[test]
    fn verify_tlog_records_each_leg_separately() {
        let (endorsement, signed_endorsement, policy) = endorsement_with_c2sp_proof();
        let tlog = tlog_any_with_c2sp_and_failing_pes(policy);

        let record = verify_tlog(&tlog, &signed_endorsement, &endorsement.key, 0).unwrap();
        assert_eq!(record.rekor, i32::from(Status::NotConfigured));
        assert_eq!(record.c2sp, i32::from(Status::Passed));
        assert_eq!(record.pes, i32::from(Status::Absent));
        assert!(record.detail.contains("PES"), "unexpected detail: {}", record.detail);
    }

    #[test]
    fn verify_tlog_tells_a_failed_leg_apart_from_an_absent_one() {
        let (endorsement, mut signed_endorsement, policy) = endorsement_with_c2sp_proof();
        signed_endorsement.c2sp_tlog_proof = b"not a valid proof".to_vec();
        let tlog = tlog_any_with_c2sp_and_failing_pes(policy);

        let err = verify_tlog(&tlog, &signed_endorsement, &endorsement.key, 0).unwrap_err();
        assert!(err.to_string().contains("C2SP"), "unexpected error: {err}");
    }

    #[test]
    fn verify_tlog_detail_includes_the_cause_of_a_failed_leg() {
        let (endorsement, mut signed_endorsement, policy) = endorsement_with_c2sp_proof();
        signed_endorsement.c2sp_tlog_proof = b"not a valid proof".to_vec();
        let tlog = tlog_any_with_c2sp_and_failing_pes(policy);

        let err = verify_tlog(&tlog, &signed_endorsement, &endorsement.key, 0).unwrap_err();
        assert!(
            err.to_string().contains("C2SP: verifying C2SP tlog proof: "),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn verify_tlog_records_absent_when_no_c2sp_proof_supplied() {
        // Rekor passes under `any`; C2SP is configured in the reference values
        // but omitted from the endorsement.
        let endorsement_data = EndorsementData::load_for_rekor_verification();
        let tlog = create_tlog_reference_values(
            t_log_reference_values::Strategy::Any(()),
            Some(make_rekor_key(&endorsement_data.rekor_public_key)),
            Some(make_log_policy("any+vkey+here")),
        );
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement {
                serialized: endorsement_data.endorsement.clone(),
                ..Default::default()
            }),
            rekor_log_entry: endorsement_data.log_entry.clone(),
            c2sp_tlog_proof: Vec::new(),
            ..Default::default()
        };
        let signature = endorsement_data.signed_endorsement.signature.as_ref().unwrap();
        let endorser_key_set = endorsement_data.ref_value.endorser.as_ref().unwrap();
        let trusted_endorser_key =
            endorser_key_set.keys.iter().find(|k| k.key_id == signature.key_id).unwrap();

        let record = verify_tlog(&tlog, &signed_endorsement, trusted_endorser_key, 0).unwrap();
        assert_eq!(record.rekor, i32::from(Status::Passed));
        assert_eq!(record.c2sp, i32::from(Status::Absent));
        assert_eq!(record.pes, i32::from(Status::NotConfigured));
        assert!(record.detail.contains("C2SP"), "unexpected detail: {}", record.detail);
    }

    #[test]
    fn verify_tlog_records_nothing_configured_when_skipping() {
        let (endorsement, signed_endorsement, _) = endorsement_with_c2sp_proof();
        let tlog = TLogReferenceValues {
            strategy: Some(t_log_reference_values::Strategy::Skip(SkipVerification {})),
            ..Default::default()
        };

        let record = verify_tlog(&tlog, &signed_endorsement, &endorsement.key, 0).unwrap();
        assert_eq!(record.rekor, i32::from(Status::NotConfigured));
        assert_eq!(record.c2sp, i32::from(Status::NotConfigured));
        assert_eq!(record.pes, i32::from(Status::NotConfigured));
    }

    #[test]
    fn verify_tlog_records_under_all_strategy_too() {
        let (endorsement, signed_endorsement, policy) = endorsement_with_c2sp_proof();
        let tlog = create_tlog_reference_values_all(None, Some(policy));

        let record = verify_tlog(&tlog, &signed_endorsement, &endorsement.key, 0).unwrap();
        assert_eq!(record.c2sp, i32::from(Status::Passed));
        assert_eq!(record.rekor, i32::from(Status::NotConfigured));
        assert_eq!(record.pes, i32::from(Status::NotConfigured));
    }

    #[test]
    fn verify_endorsement_names_the_endorsed_subject() {
        let endorsement_data = EndorsementData::load_for_rekor_verification();

        let (statement, record) = verify_endorsement(
            endorsement_data.make_valid_time().into_unix_millis(),
            &endorsement_data.signed_endorsement,
            &endorsement_data.ref_value,
        )
        .unwrap();

        let record = record.expect("tlog reference value should produce a record");
        assert_eq!(record.subject, statement.subject[0].name);
        assert!(!record.subject.is_empty());
        let (algorithm, value) = statement.subject[0].digest.iter().next().unwrap();
        assert_eq!(record.subject_digest, format!("{algorithm}:{value}"));
    }

    #[test]
    fn verify_c2sp_tlog_proof_succeeds_with_ml_dsa_log() {
        let e = make_test_endorsement(b"ml-dsa log endorsement");
        let origin = "test.ml-dsa.example.com/log";
        let sk = MlDsaSigningKey::<MlDsa44>::from_seed(&Seed::from([44u8; 32]));
        let log_key = NoteSigningKey::new(origin, SigningKey::MlDsa44SubtreeV1(sk));

        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let c2sp_tlog_proof = proof_text.into_bytes();
        let endorsement = e.endorsement();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &endorsement, &c2sp_ref, &e.key);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_c2sp_tlog_proof_succeeds_with_ml_dsa_log_and_ed25519_witness() {
        let e = make_test_endorsement(b"ml-dsa log + ed25519 witness");
        let log_origin = "test.ml-dsa.example.com/log";
        let witness_origin = "test-witness.example.com";
        let sk = MlDsaSigningKey::<MlDsa44>::from_seed(&Seed::from([44u8; 32]));
        let log_key = NoteSigningKey::new(log_origin, SigningKey::MlDsa44SubtreeV1(sk));
        let witness_key = NoteSigningKey::new(
            witness_origin,
            SigningKey::Ed25519CosignatureV1(ed25519_dalek::SigningKey::from_bytes(&[43u8; 32])),
        );

        use oak_digest::{Sha2Digest as Digest, Sha256Hasher as Sha256};
        let root_hash: [u8; 32] =
            Sha256::new().chain_update([0x00]).chain_update(&e.entry).finalize().into();
        let root_hash = oak_digest::Sha256::from(root_hash);
        let root_b64 = B64.encode(root_hash);
        let signed_payload = alloc::format!("{log_origin}\n1\n{root_b64}\n");
        let log_sig = log_key.sign(&signed_payload, Instant::UNIX_EPOCH).unwrap();
        let cosig = witness_key.sign(&signed_payload, Instant::from_unix_seconds(1000)).unwrap();
        let checkpoint = Checkpoint {
            origin: log_origin.into(),
            tree_size: 1,
            root_hash,
            signed_payload,
            signatures: vec![log_sig, cosig],
        };
        let proof = TLogProof {
            index: 0,
            proof_hashes: vec![],
            checkpoint,
            extra_data: Some(e.entry.clone()),
        };

        let log_vkey = log_key.verifying_key().to_vkey_string();
        let witness_vkey = witness_key.verifying_key().to_vkey_string();
        let policy_text = alloc::format!("log {log_vkey}\nwitness w1 {witness_vkey}\nquorum w1\n");

        let c2sp_tlog_proof = proof.serialize().into_bytes();
        let endorsement = e.endorsement();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: policy_text };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &endorsement, &c2sp_ref, &e.key);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_c2sp_tlog_proof_succeeds_with_ed25519_log_and_ml_dsa_witness() {
        let e = make_test_endorsement(b"ed25519 log + ml-dsa witness");
        let log_origin = "test.log.example.com/log";
        let witness_origin = "ml-dsa-witness.example.com";
        let log_key = NoteSigningKey::new(
            log_origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );
        let sk = MlDsaSigningKey::<MlDsa44>::from_seed(&Seed::from([45u8; 32]));
        let witness_key = NoteSigningKey::new(witness_origin, SigningKey::MlDsa44SubtreeV1(sk));

        use oak_digest::{Sha2Digest as Digest, Sha256Hasher as Sha256};
        let root_hash: [u8; 32] =
            Sha256::new().chain_update([0x00]).chain_update(&e.entry).finalize().into();
        let root_hash = oak_digest::Sha256::from(root_hash);
        let root_b64 = B64.encode(root_hash);
        let signed_payload = alloc::format!("{log_origin}\n1\n{root_b64}\n");
        let log_sig = log_key.sign(&signed_payload, Instant::UNIX_EPOCH).unwrap();
        let cosig = witness_key.sign(&signed_payload, Instant::from_unix_seconds(2000)).unwrap();
        let checkpoint = Checkpoint {
            origin: log_origin.into(),
            tree_size: 1,
            root_hash,
            signed_payload,
            signatures: vec![log_sig, cosig],
        };
        let proof = TLogProof {
            index: 0,
            proof_hashes: vec![],
            checkpoint,
            extra_data: Some(e.entry.clone()),
        };

        let log_vkey = log_key.verifying_key().to_vkey_string();
        let witness_vkey = witness_key.verifying_key().to_vkey_string();
        let policy_text = alloc::format!("log {log_vkey}\nwitness w1 {witness_vkey}\nquorum w1\n");

        let c2sp_tlog_proof = proof.serialize().into_bytes();
        let endorsement = e.endorsement();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: policy_text };

        let result = verify_c2sp_tlog_proof(&c2sp_tlog_proof, &endorsement, &c2sp_ref, &e.key);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_tlog_all_succeeds_with_ml_dsa_c2sp() {
        let e = make_test_endorsement(b"ml-dsa all-strategy endorsement");
        let origin = "test.ml-dsa.example.com/log";
        let sk = MlDsaSigningKey::<MlDsa44>::from_seed(&Seed::from([44u8; 32]));
        let log_key = NoteSigningKey::new(origin, SigningKey::MlDsa44SubtreeV1(sk));
        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let tlog = create_tlog_reference_values_all(None, Some(make_log_policy(&vkey)));
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(e.endorsement()),
            c2sp_tlog_proof: proof_text.into_bytes(),
            ..Default::default()
        };

        let result = verify_tlog(&tlog, &signed_endorsement, &e.key, 0);
        assert!(result.is_ok(), "expected success, got: {:?}", result.err());
    }

    #[test]
    fn verify_pes_integration_routes_correctly() {
        use test_util::endorsement_data::EndorsementData;

        // Load real PES data using the production data-loading path.
        let pes_verification_data = EndorsementData::load_for_pes_verification();

        let signature = pes_verification_data.signed_endorsement.signature.as_ref().unwrap();
        let endorser_key_set = pes_verification_data.ref_value.endorser.as_ref().unwrap();
        let trusted_endorser_key =
            endorser_key_set.keys.iter().find(|k| k.key_id == signature.key_id).unwrap();
        let result = verify_tlog(
            pes_verification_data.ref_value.tlog.as_ref().unwrap(),
            &pes_verification_data.signed_endorsement,
            trusted_endorser_key,
            0, // timestamp doesn't matter for this check
        );

        assert!(result.is_ok(), "expected PES verification success, got: {:?}", result.err());
    }

    #[test]
    fn test_create_signed_endorsement_populates_pes() {
        let pes_bytes = b"test pes confirmation".to_vec();
        let signed_endorsement = create_signed_endorsement(
            b"endorsement",
            b"signature",
            1,
            b"subject",
            b"log_entry",
            &pes_bytes,
        );
        assert_eq!(signed_endorsement.pes_confirmation, pes_bytes);
    }

    #[test]
    fn test_verify_tlog_bypass_endorser_key() {
        use ::hex;
        use ::serde_json;
        use base64::{Engine, prelude::BASE64_STANDARD};
        use ecdsa::signature::Signer;
        use oak_digest::{Sha2Digest as Digest, Sha256Hasher as Sha256};
        use oak_time::make_instant;

        // 1. Generate keys
        let (signing_key_a, pub_key_a_der) = create_key_pair(1);
        let (signing_key_b, pub_key_b_der) = create_key_pair(2);
        let (signing_key_rekor, pub_key_rekor_der) = create_key_pair(3);

        // 2. Create endorsement (valid in-toto statement)
        let endorsement_bytes = r###"{
          "_type": "https://in-toto.io/Statement/v1",
          "predicateType": "https://project-oak.github.io/oak/tr/endorsement/v1",
          "subject": [],
          "predicate": {
            "issuedOn": "2025-10-24T19:34:34.676Z",
            "validity": {
              "notBefore": "2025-10-24T19:34:34.676Z",
              "notAfter": "2025-11-23T19:34:34.676Z"
            }
          }
        }"###
            .as_bytes()
            .to_vec();

        let signature_a: p256::ecdsa::Signature = signing_key_a.sign(&endorsement_bytes);
        let signature_a_bytes = signature_a.to_der().to_bytes().to_vec();

        let signature_b: p256::ecdsa::Signature = signing_key_b.sign(&endorsement_bytes);
        let signature_b_bytes = signature_b.to_der().to_bytes().to_vec();

        // 3. Construct Rekor log entry body
        let pub_key_b_pem = ::key_util::convert_raw_to_pem(&pub_key_b_der);

        let body_json = serde_json::json!({
            "apiVersion": "0.0.1",
            "kind": "hashedrekord",
            "spec": {
                "data": {
                    "hash": {
                        "algorithm": "sha256",
                        "value": hex::encode(Sha256::digest(&endorsement_bytes))
                    }
                },
                "signature": {
                    "content": BASE64_STANDARD.encode(&signature_b_bytes),
                    "publicKey": {
                        "content": BASE64_STANDARD.encode(pub_key_b_pem.as_bytes())
                    }
                }
            }
        });
        let body_str = serde_json::to_string(&body_json).unwrap();
        let body_base64 = BASE64_STANDARD.encode(body_str.as_bytes());

        // 4. Construct Rekor log entry and sign it with Rekor key
        let integrated_time = 1761334477;
        let log_id = hex::encode(Sha256::digest(&pub_key_rekor_der));
        let log_index = 12345;

        let canonical_json = alloc::format!(
            r#"{{"body":"{body}","integratedTime":{time},"logID":"{id}","logIndex":{index}}}"#,
            body = body_base64,
            time = integrated_time,
            id = log_id,
            index = log_index
        );

        let rekor_signature: p256::ecdsa::Signature =
            signing_key_rekor.sign(canonical_json.as_bytes());
        let rekor_signature_bytes = rekor_signature.to_der().to_bytes().to_vec();

        let log_entry_json = serde_json::json!({
            "unknown_uuid": {
                "body": body_base64,
                "integratedTime": integrated_time,
                "logID": log_id,
                "logIndex": log_index,
                "verification": {
                    "signedEntryTimestamp": BASE64_STANDARD.encode(&rekor_signature_bytes)
                }
            }
        });
        let log_entry_bytes = serde_json::to_vec(&log_entry_json).unwrap();

        // 5. Construct SignedEndorsement
        let signed_endorsement = SignedEndorsement {
            endorsement: Some(Endorsement {
                format: Format::EndorsementFormatJsonIntoto.into(),
                serialized: endorsement_bytes.clone(),
                ..Default::default()
            }),
            signature: Some(Signature { key_id: 1, raw: signature_a_bytes }),
            rekor_log_entry: log_entry_bytes,
            ..Default::default()
        };

        // 6. Construct EndorsementReferenceValue
        let endorser_key =
            VerifyingKey { r#type: KeyType::EcdsaP256Sha256.into(), key_id: 1, raw: pub_key_a_der };
        let rekor_key = VerifyingKey {
            r#type: KeyType::EcdsaP256Sha256.into(),
            key_id: 2,
            raw: pub_key_rekor_der,
        };

        let ref_value = EndorsementReferenceValue {
            endorser: Some(VerifyingKeySet { keys: vec![endorser_key], ..Default::default() }),
            required_claims: Some(create_claim_reference_value(Vec::<String>::new())),
            tlog: Some(TLogReferenceValues {
                strategy: Some(t_log_reference_values::Strategy::All(())),
                rekor: Some(VerifyingKeySet { keys: vec![rekor_key], ..Default::default() }),
                ..Default::default()
            }),
            ..Default::default()
        };

        // 7. Verify with a time that is within the validity window (2025-10-31)
        let verification_time = make_instant!("2025-10-31T00:00:00Z");
        let result = verify_endorsement(
            verification_time.into_unix_millis(),
            &signed_endorsement,
            &ref_value,
        );

        // This should fail because the Rekor log entry is signed by Key B,
        // but the trusted endorser key is Key A.
        assert!(
            result.is_err(),
            "Expected verification to fail because Rekor entry key does not match endorser key"
        );
    }

    #[test]
    fn verify_c2sp_tlog_proof_fails_on_endorser_key_mismatch() {
        let e = make_test_endorsement(b"test endorsement data");
        let origin = "test.log.example.com/log";
        let log_key = NoteSigningKey::new(
            origin,
            SigningKey::Ed25519(ed25519_dalek::SigningKey::from_bytes(&[42u8; 32])),
        );

        let (proof_text, vkey) = make_test_tlog_proof(&e.entry, origin, &log_key);

        let c2sp_tlog_proof = proof_text.into_bytes();
        let c2sp_ref = C2sptLogProofReferenceValue { policy: make_log_policy(&vkey) };

        // The entry is signed by a different key than the one we trust.
        let (_, other_key_der) = create_key_pair(2);
        let trusted_endorser_key = VerifyingKey {
            r#type: KeyType::EcdsaP256Sha256.into(),
            raw: other_key_der,
            ..Default::default()
        };

        let result = verify_c2sp_tlog_proof(
            &c2sp_tlog_proof,
            &e.endorsement(),
            &c2sp_ref,
            &trusted_endorser_key,
        );
        assert!(result.is_err());
        let err = result.unwrap_err().to_string();
        assert!(
            err.contains("endorser public key mismatch in C2SP entry"),
            "unexpected error: {err}"
        );
    }

    fn create_key_pair(seed: u8) -> (p256::ecdsa::SigningKey, Vec<u8>) {
        use p256::pkcs8::EncodePublicKey;
        let mut bytes = [0u8; 32];
        bytes[0] = seed;
        let secret_key = p256::SecretKey::from_slice(&bytes).unwrap();
        let signing_key = p256::ecdsa::SigningKey::from(secret_key);
        let verifying_key = p256::ecdsa::VerifyingKey::from(&signing_key);
        let public_key_der = verifying_key.to_public_key_der().unwrap().to_vec();
        (signing_key, public_key_der)
    }

    #[test]
    fn test_create_claim_reference_value() {
        let claim_types = vec!["claim_type_1".to_string(), "claim_type_2".to_string()];
        let ref_value = create_claim_reference_value(&claim_types);
        assert_eq!(ref_value.claims.len(), 2);
        assert_eq!(ref_value.claims[0].r#type, "claim_type_1");
        assert!(ref_value.claims[0].annotations.is_empty());
        assert_eq!(ref_value.claims[1].r#type, "claim_type_2");
        assert!(ref_value.claims[1].annotations.is_empty());
    }

    /// With a PES trust anchor, the PES certificate must be valid at the time
    /// given to `verify_endorsement`.
    #[test]
    fn verify_endorsement_checks_pes_trust_anchor_at_given_time() {
        use oak_proto_rust::oak::attestation::v1::{
            CertificateTrustAnchor, CertificateTrustAnchorSet,
            certificate_trust_anchor::SigningLeafConstraints,
        };
        use oak_time::make_instant;

        let mut d = EndorsementData::load_for_pes_verification();
        // Trust the PES certificate of the confirmation itself. It is valid
        // from 2026-06-09 to 2026-10-08; the endorsement statement is valid
        // from 2026-03-05 to 2026-09-01.
        let pes_confirmation: serde_json::Value =
            serde_json::from_slice(&d.signed_endorsement.pes_confirmation).unwrap();
        let pes_cert_der = B64
            .decode(
                pes_confirmation["endorsementSignatures"][0]["verificationMaterial"]
                    ["x509Certificate"]["derBytes"]
                    .as_str()
                    .unwrap(),
            )
            .unwrap();
        d.ref_value.tlog.as_mut().unwrap().pes = Some(PesReferenceValue {
            trust_anchor_set: Some(CertificateTrustAnchorSet {
                trust_anchors: vec![CertificateTrustAnchor {
                    trusted_certificate_der: pes_cert_der,
                    signing_leaf_constraints: Some(SigningLeafConstraints::Skip(
                        SkipVerification {},
                    )),
                }],
            }),
            ..Default::default()
        });
        let verify_at = |time: Instant| {
            verify_endorsement(time.into_unix_millis(), &d.signed_endorsement, &d.ref_value)
        };

        let result = verify_at(make_instant!("2026-07-01T00:00:00Z"));
        assert!(result.is_ok(), "{:?}", result.err());

        // The endorsement statement is valid; the PES certificate is not yet.
        assert!(verify_at(make_instant!("2026-04-01T00:00:00Z")).is_err());
    }

    #[test]
    fn verify_endorsement_enforces_pes_tsa_reference_values() {
        use oak_proto_rust::oak::attestation::v1::{
            TimeStampTokenReferenceValue, TimeStampTokenReferenceValueSet, TsaReferenceValue,
            tsa_reference_value,
        };

        let mut d = EndorsementData::load_for_pes_verification();

        // With omitted `tsa` (`None`), TSA verification is skipped and PES
        // verification succeeds.
        let res_without_tsa = verify_endorsement(
            d.make_valid_time().into_unix_millis(),
            &d.signed_endorsement,
            &d.ref_value,
        );
        assert!(res_without_tsa.is_ok(), "unexpected error: {:?}", res_without_tsa.err());

        // With `tsa { skip {} }`, TSA verification is explicitly skipped.
        d.ref_value.tlog.as_mut().unwrap().pes.as_mut().unwrap().tsa = Some(TsaReferenceValue {
            r#type: Some(tsa_reference_value::Type::Skip(SkipVerification {})),
        });
        let res_with_skip = verify_endorsement(
            d.make_valid_time().into_unix_millis(),
            &d.signed_endorsement,
            &d.ref_value,
        );
        assert!(res_with_skip.is_ok(), "unexpected error: {:?}", res_with_skip.err());

        // With `tsa {}` (`type: None`), verification fails.
        d.ref_value.tlog.as_mut().unwrap().pes.as_mut().unwrap().tsa =
            Some(TsaReferenceValue { r#type: None });
        let err = verify_endorsement(
            d.make_valid_time().into_unix_millis(),
            &d.signed_endorsement,
            &d.ref_value,
        )
        .expect_err("expected failure when tsa.type is None");
        assert!(
            format!("{err:#}").contains("empty TSA reference value"),
            "unexpected error: {err:#}"
        );

        // With `tsa { time_stamp_token { ... } }` carrying a valid X.509 DER
        // root certificate, TSA verification is enforced end-to-end: a PES
        // confirmation without a timestamp token is rejected with
        // MissingTimeStampToken, and one with an invalid timestamp token is
        // rejected during RFC 3161 token verification.
        let mut pes_confirmation_json: serde_json::Value =
            serde_json::from_slice(&d.signed_endorsement.pes_confirmation).unwrap();
        let valid_cert_der = B64
            .decode(
                pes_confirmation_json["endorsementSignatures"][0]["verificationMaterial"]
                    ["x509Certificate"]["derBytes"]
                    .as_str()
                    .unwrap(),
            )
            .unwrap();
        d.ref_value.tlog.as_mut().unwrap().pes.as_mut().unwrap().tsa = Some(TsaReferenceValue {
            r#type: Some(tsa_reference_value::Type::TimeStampToken(
                TimeStampTokenReferenceValueSet {
                    reference_values: vec![TimeStampTokenReferenceValue {
                        trusted_certificate_der: valid_cert_der,
                    }],
                },
            )),
        });
        let missing_token_err = verify_endorsement(
            d.make_valid_time().into_unix_millis(),
            &d.signed_endorsement,
            &d.ref_value,
        )
        .expect_err("expected failure when TimeStampToken is missing");
        assert!(
            format!("{missing_token_err:#}").contains("missing TimeStampToken in PES signature"),
            "unexpected error: {missing_token_err:#}"
        );

        pes_confirmation_json["endorsementSignatures"][0]["timeStampToken"] =
            serde_json::json!([{ "derBytes": B64.encode(b"not valid tst der") }]);
        let mut signed_with_invalid_token = d.signed_endorsement.clone();
        signed_with_invalid_token.pes_confirmation =
            serde_json::to_vec(&pes_confirmation_json).unwrap();
        let invalid_token_err = verify_endorsement(
            d.make_valid_time().into_unix_millis(),
            &signed_with_invalid_token,
            &d.ref_value,
        )
        .expect_err("expected failure when TimeStampToken is invalid");
        assert!(
            format!("{invalid_token_err:#}").contains("verifying RFC 3161 timestamp tokens"),
            "unexpected error: {invalid_token_err:#}"
        );

        // With malformed TSA root cert DER, root certificate parsing fails.
        d.ref_value.tlog.as_mut().unwrap().pes.as_mut().unwrap().tsa = Some(TsaReferenceValue {
            r#type: Some(tsa_reference_value::Type::TimeStampToken(
                TimeStampTokenReferenceValueSet {
                    reference_values: vec![TimeStampTokenReferenceValue {
                        trusted_certificate_der: b"not valid der".to_vec(),
                    }],
                },
            )),
        });
        let malformed_tsa_err = verify_endorsement(
            d.make_valid_time().into_unix_millis(),
            &d.signed_endorsement,
            &d.ref_value,
        )
        .expect_err("expected failure when TSA root cert DER is malformed");
        assert!(
            format!("{malformed_tsa_err:#}").contains("parsing trusted TSA root certificates"),
            "unexpected error: {malformed_tsa_err:#}"
        );
    }
}
