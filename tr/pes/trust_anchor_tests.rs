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

use alloc::{collections::BTreeMap, vec};

use base64::{Engine as _, engine::general_purpose::STANDARD};
use const_oid::ObjectIdentifier;
use oak_proto_rust::oak::{
    HexDigest,
    attestation::v1::{
        CertificateTrustAnchor, CertificateTrustAnchorSet, SkipVerification, StringLiterals,
        endorsement::Format as EndorsementFormat,
    },
};
use oak_time::make_instant;
use p256::{ecdsa::signature::Signer as _, pkcs8::EncodePublicKey as _};
use rsa::{Pkcs1v15Sign, RsaPrivateKey, pkcs8::DecodePrivateKey as _};
use x509_cert::{
    Certificate, Version,
    der::asn1::{BitString, Ia5String},
    ext::{
        Extension,
        pkix::{BasicConstraints, KeyUsage},
    },
    spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned},
};

use super::*;
use crate::{
    tests::{
        TEST_RSA_2048_PKCS8_DER_B64, TestPki, attach_time_stamp_tokens, build_test_tsa_pki,
        make_tsa_ref_value,
    },
    x509::chain_tests::{CertSpec, build_cert, default_ca_extensions, make_ext, p256_key},
};

const PUBLISHER_ID: &str = "test-publisher@google.com";
const ID: &str = "spiffe://pes.test/pes";
const OTHER_ID: &str = "spiffe://other.test/pes";

fn valid_time() -> Instant {
    make_instant!("2026-06-15T12:00:00Z")
}

fn uri_san_ext(uris: &[&str]) -> Extension {
    make_ext(
        false,
        &SubjectAltName(
            uris.iter()
                .map(|u| GeneralName::UniformResourceIdentifier(Ia5String::new(u).unwrap()))
                .collect(),
        ),
    )
}

/// Extensions of a PES signing certificate with `uris` as its URI SANs.
fn leaf_exts(uris: &[&str]) -> Vec<Extension> {
    let mut exts = vec![
        make_ext(true, &BasicConstraints { ca: false, path_len_constraint: None }),
        make_ext(true, &KeyUsage(KeyUsages::DigitalSignature.into())),
    ];
    if !uris.is_empty() {
        exts.push(uri_san_ext(uris));
    }
    exts
}

/// Self-signed CA certificate, DER-encoded, valid `not_before` to `not_after`.
fn ca_der_valid(
    cn: &str,
    key: &p256::ecdsa::SigningKey,
    not_before: Instant,
    not_after: Instant,
) -> Vec<u8> {
    build_cert(&CertSpec {
        version: Version::V3,
        serial: 1,
        issuer_cn: cn,
        subject_cn: cn,
        not_before,
        not_after,
        subject_key: key,
        issuer_key: key,
        extensions: default_ca_extensions(None),
    })
    .to_der()
    .unwrap()
}

/// Self-signed CA certificate, DER-encoded, valid 2025-01-01 to 2030-01-01.
fn ca_der(cn: &str, key: &p256::ecdsa::SigningKey) -> Vec<u8> {
    ca_der_valid(
        cn,
        key,
        make_instant!("2025-01-01T00:00:00Z"),
        make_instant!("2030-01-01T00:00:00Z"),
    )
}

/// PES signing certificate for `leaf_key`, valid `not_before` to `not_after`.
fn leaf_cert_valid(
    issuer_cn: &str,
    issuer_key: &p256::ecdsa::SigningKey,
    leaf_key: &p256::ecdsa::SigningKey,
    extensions: Vec<Extension>,
    not_before: Instant,
    not_after: Instant,
) -> Certificate {
    build_cert(&CertSpec {
        version: Version::V3,
        serial: 2,
        issuer_cn,
        subject_cn: "PES Leaf",
        not_before,
        not_after,
        subject_key: leaf_key,
        issuer_key,
        extensions,
    })
}

/// PES signing certificate for `leaf_key`, valid 2026-01-01 to 2028-01-01.
fn leaf_cert(
    issuer_cn: &str,
    issuer_key: &p256::ecdsa::SigningKey,
    leaf_key: &p256::ecdsa::SigningKey,
    extensions: Vec<Extension>,
) -> Certificate {
    leaf_cert_valid(
        issuer_cn,
        issuer_key,
        leaf_key,
        extensions,
        make_instant!("2026-01-01T00:00:00Z"),
        make_instant!("2028-01-01T00:00:00Z"),
    )
}

fn sign_p256(key: &p256::ecdsa::SigningKey, msg: &[u8]) -> Vec<u8> {
    let sig: p256::ecdsa::Signature = key.sign(msg);
    sig.to_der().as_bytes().to_vec()
}

fn anchor(der: &[u8], constraints: Option<SigningLeafConstraints>) -> CertificateTrustAnchor {
    CertificateTrustAnchor {
        trusted_certificate_der: der.to_vec(),
        signing_leaf_constraints: constraints,
    }
}

fn ids(allowed: &[&str]) -> Option<SigningLeafConstraints> {
    Some(SigningLeafConstraints::AllowedSpiffeIds(StringLiterals {
        value: allowed.iter().map(|id| (*id).to_string()).collect(),
    }))
}

fn skip() -> Option<SigningLeafConstraints> {
    Some(SigningLeafConstraints::Skip(SkipVerification {}))
}

fn key_set(key: &p256::ecdsa::SigningKey) -> VerifyingKeySet {
    VerifyingKeySet {
        keys: vec![VerifyingKey {
            r#type: KeyType::EcdsaP256Sha256.into(),
            key_id: 1,
            raw: key.verifying_key().to_public_key_der().unwrap().as_bytes().to_vec(),
        }],
        ..Default::default()
    }
}

fn ref_value(
    key_set: Option<VerifyingKeySet>,
    anchors: Option<Vec<CertificateTrustAnchor>>,
) -> PesEndorsementReferenceValue {
    PesEndorsementReferenceValue {
        key_set,
        trust_anchor_set: anchors.map(|trust_anchors| CertificateTrustAnchorSet { trust_anchors }),
        publisher_id: PUBLISHER_ID.to_string(),
        ..Default::default()
    }
}

fn cert_vm(cert: &Certificate) -> serde_json::Value {
    serde_json::json!({ "x509Certificate": { "derBytes": STANDARD.encode(cert.to_der().unwrap()) } })
}

/// An endorsement plus two CAs and a PES signing key to build confirmations
/// for it.
struct Fixture {
    endorsement: Endorsement,
    pae: Vec<u8>,
    root_key: p256::ecdsa::SigningKey,
    other_key: p256::ecdsa::SigningKey,
    leaf_key: p256::ecdsa::SigningKey,
    root: Vec<u8>,
    other_root: Vec<u8>,
}

impl Fixture {
    fn new() -> Self {
        let mut statement = intoto::statement::make_statement(
            "test-subject",
            &HexDigest { sha2_256: "0".repeat(64), ..Default::default() },
            make_instant!("2026-01-01T00:00:00Z"),
            make_instant!("2026-01-01T00:00:00Z"),
            make_instant!("2029-01-01T00:00:00Z"),
            vec![],
        );
        statement.predicate.claims.push(intoto::statement::Claim {
            r#type: PUBLISHER_CLAIM_TYPE.to_string(),
            annotations: BTreeMap::from([("publisher_id".to_string(), PUBLISHER_ID.to_string())]),
        });
        let serialized = serde_json::to_vec(&statement).unwrap();
        let pae = crate::pae::calculate(&serialized, &[0u8; 32], &[0u8; 64], "test-log-entry");
        let endorsement = Endorsement {
            format: EndorsementFormat::EndorsementFormatJsonIntoto.into(),
            serialized,
            subject: vec![],
        };
        let (root_key, other_key, leaf_key) = (p256_key(0x61), p256_key(0x62), p256_key(0x63));
        let root = ca_der("Root", &root_key);
        let other_root = ca_der("Other Root", &other_key);
        Self { endorsement, pae, root_key, other_key, leaf_key, root, other_root }
    }

    /// Certificate for `leaf_key` issued by `root`.
    fn leaf(&self, extensions: Vec<Extension>) -> Certificate {
        leaf_cert("Root", &self.root_key, &self.leaf_key, extensions)
    }

    /// Confirmation with one PES signature `sig` carrying verification
    /// material `vm`.
    fn conf(&self, vm: serde_json::Value, sig: &[u8]) -> Vec<u8> {
        self.conf_with_signatures(&[(vm, sig)])
    }

    /// Confirmation carrying multiple PES signatures.
    fn conf_with_signatures(&self, signatures: &[(serde_json::Value, &[u8])]) -> Vec<u8> {
        let sigs: Vec<_> = signatures
            .iter()
            .map(|(vm, sig)| {
                serde_json::json!({
                    "signature": STANDARD.encode(sig),
                    "verificationMaterial": vm,
                })
            })
            .collect();
        serde_json::to_vec(&serde_json::json!({
            "name": "endorsements/test",
            "statement": {
                "serialized": STANDARD.encode(&self.endorsement.serialized),
                "format": "JSON_INTOTO",
            },
            "statementSignature": {
                "signature": STANDARD.encode([0u8; 64]),
                "verificationMaterial": {
                    "ecdsaP256Sha256": { "derBytes": STANDARD.encode([0u8; 32]) }
                }
            },
            "endorsementSignatures": sigs,
            "tlogReceipt": { "entryId": "test-log-entry" },
        }))
        .unwrap()
    }

    /// Confirmation signed by `leaf_key` and carrying `cert`.
    fn cert_conf(&self, cert: &Certificate) -> Vec<u8> {
        self.conf(cert_vm(cert), &sign_p256(&self.leaf_key, &self.pae))
    }

    fn verify_at(
        &self,
        time: Instant,
        conf: &[u8],
        ref_value: &PesEndorsementReferenceValue,
    ) -> anyhow::Result<DefaultStatement> {
        verify_pes_endorsement(time, &self.endorsement, conf, ref_value)
    }

    fn verify(
        &self,
        conf: &[u8],
        ref_value: &PesEndorsementReferenceValue,
    ) -> anyhow::Result<DefaultStatement> {
        self.verify_at(valid_time(), conf, ref_value)
    }
}

#[test]
fn test_rejected_reference_values() {
    let f = Fixture::new();
    let conf = f.cert_conf(&f.leaf(leaf_exts(&[ID])));
    let good = || anchor(&f.root, ids(&[ID]));
    assert!(f.verify(&conf, &ref_value(None, Some(vec![good()]))).is_ok());

    // Each row changes one thing from the accepted reference value above.
    for (label, key_set, anchors) in [
        ("nothing configured", None, None),
        ("empty anchor set", None, Some(vec![])),
        ("good key set with empty anchor set", Some(key_set(&f.leaf_key)), Some(vec![])),
        ("undecodable anchor", None, Some(vec![anchor(b"junk", ids(&[ID]))])),
        ("constraints unset", None, Some(vec![anchor(&f.root, None)])),
        ("empty allowed list", None, Some(vec![anchor(&f.root, ids(&[]))])),
        ("ID not in allowed list", None, Some(vec![anchor(&f.root, ids(&[OTHER_ID]))])),
        ("other CA", None, Some(vec![anchor(&f.other_root, ids(&[ID]))])),
        (
            "other CA and other key",
            Some(key_set(&f.other_key)),
            Some(vec![anchor(&f.other_root, ids(&[ID]))]),
        ),
        (
            "good anchor next to one with constraints unset",
            None,
            Some(vec![good(), anchor(&f.root, None)]),
        ),
        (
            "good anchor next to one with empty allowed list",
            None,
            Some(vec![good(), anchor(&f.root, ids(&[]))]),
        ),
    ] {
        assert!(f.verify(&conf, &ref_value(key_set, anchors)).is_err(), "{label}");
    }
}

#[test]
fn test_accepted_reference_values() {
    let f = Fixture::new();
    let leaf = f.leaf(leaf_exts(&[ID]));
    let conf = f.cert_conf(&leaf);
    let good = || anchor(&f.root, ids(&[ID]));
    let other = || anchor(&f.other_root, ids(&[ID]));

    for (label, key_set, anchors) in [
        ("anchor with allowed ID", None, Some(vec![good()])),
        (
            "anchor with several allowed IDs",
            None,
            Some(vec![anchor(&f.root, ids(&[OTHER_ID, ID]))]),
        ),
        ("leaf itself as anchor", None, Some(vec![anchor(&leaf.to_der().unwrap(), ids(&[ID]))])),
        ("good anchor before a non-matching one", None, Some(vec![good(), other()])),
        ("good anchor after a non-matching one", None, Some(vec![other(), good()])),
        ("non-matching anchor with good key set", Some(key_set(&f.leaf_key)), Some(vec![other()])),
        ("good anchor with non-matching key set", Some(key_set(&f.other_key)), Some(vec![good()])),
    ] {
        let result = f.verify(&conf, &ref_value(key_set, anchors));
        assert!(result.is_ok(), "{label}: {:?}", result.err());
    }
}

#[test]
fn test_two_signatures_two_anchors() {
    let f = Fixture::new();
    let leaf = f.leaf(leaf_exts(&[ID]));
    let other_leaf_key = p256_key(0x64);
    let other_leaf = leaf_cert("Other Root", &f.other_key, &other_leaf_key, leaf_exts(&[ID]));
    let sig = sign_p256(&f.leaf_key, &f.pae);
    let other_sig = sign_p256(&other_leaf_key, &f.pae);
    let conf =
        f.conf_with_signatures(&[(cert_vm(&leaf), &sig), (cert_vm(&other_leaf), &other_sig)]);
    let old = || anchor(&f.root, ids(&[ID]));
    let new = || anchor(&f.other_root, ids(&[ID]));

    for (label, anchors) in [
        ("both anchors", vec![old(), new()]),
        ("old anchor only", vec![old()]),
        ("new anchor only", vec![new()]),
    ] {
        let result = f.verify(&conf, &ref_value(None, Some(anchors)));
        assert!(result.is_ok(), "{label}: {:?}", result.err());
    }
}

#[test]
fn test_rejected_confirmations() {
    let f = Fixture::new();
    let allowed = ref_value(None, Some(vec![anchor(&f.root, ids(&[ID]))]));
    let leaf = f.leaf(leaf_exts(&[ID]));
    assert!(f.verify(&f.cert_conf(&leaf), &allowed).is_ok());

    let sig = sign_p256(&f.leaf_key, &f.pae);
    let mut tampered_sig = sig.clone();
    *tampered_sig.last_mut().unwrap() ^= 0xff;
    let leaf_spki = leaf.tbs_certificate.subject_public_key_info.to_der().unwrap();
    let no_digital_signature = vec![
        make_ext(true, &BasicConstraints { ca: false, path_len_constraint: None }),
        make_ext(true, &KeyUsage(KeyUsages::NonRepudiation.into())),
        uri_san_ext(&[ID]),
    ];

    // Each row changes one thing from the accepted confirmation above.
    for (label, conf) in [
        ("no URI SAN", f.cert_conf(&f.leaf(leaf_exts(&[])))),
        ("two URI SANs", f.cert_conf(&f.leaf(leaf_exts(&[ID, OTHER_ID])))),
        ("ID not in allowed list", f.cert_conf(&f.leaf(leaf_exts(&[OTHER_ID])))),
        ("no digital-signature key usage", f.cert_conf(&f.leaf(no_digital_signature))),
        ("tampered signature", f.conf(cert_vm(&leaf), &tampered_sig)),
        (
            "raw key instead of certificate",
            f.conf(
                serde_json::json!({ "ecdsaP256Sha256": { "derBytes": STANDARD.encode(&leaf_spki) } }),
                &sig,
            ),
        ),
    ] {
        assert!(f.verify(&conf, &allowed).is_err(), "{label}");
    }
}

#[test]
fn test_skipped_constraints_accept_leaf_without_uri_san() {
    let f = Fixture::new();
    let skipped = ref_value(None, Some(vec![anchor(&f.root, skip())]));
    assert!(f.verify(&f.cert_conf(&f.leaf(leaf_exts(&[]))), &skipped).is_ok());
}

/// A leaf cannot use the ID allowed for another anchor, nor another anchor's
/// skipped constraints.
#[test]
fn test_constraints_apply_per_anchor() {
    let f = Fixture::new();
    let other_leaf =
        |uris: &[&str]| leaf_cert("Other Root", &f.other_key, &f.leaf_key, leaf_exts(uris));
    let two_lists = ref_value(
        None,
        Some(vec![anchor(&f.root, ids(&[ID])), anchor(&f.other_root, ids(&[OTHER_ID]))]),
    );
    assert!(f.verify(&f.cert_conf(&other_leaf(&[OTHER_ID])), &two_lists).is_ok());
    assert!(f.verify(&f.cert_conf(&other_leaf(&[ID])), &two_lists).is_err());
    let list_and_skip =
        ref_value(None, Some(vec![anchor(&f.root, ids(&[ID])), anchor(&f.other_root, skip())]));
    assert!(f.verify(&f.cert_conf(&f.leaf(leaf_exts(&[OTHER_ID]))), &list_and_skip).is_err());
}

#[test]
fn test_leaf_key_types() {
    let f = Fixture::new();
    let allowed = ref_value(None, Some(vec![anchor(&f.root, ids(&[ID]))]));
    let leaf = f.leaf(leaf_exts(&[ID]));
    // `leaf` with another subject public key, issued by `root`.
    let with_spki = |spki: SubjectPublicKeyInfoOwned| {
        let mut cert = leaf.clone();
        cert.tbs_certificate.subject_public_key_info = spki;
        let sig = sign_p256(&f.root_key, &cert.tbs_certificate.to_der().unwrap());
        cert.signature = BitString::from_bytes(&sig).unwrap();
        cert
    };

    let rsa_key =
        RsaPrivateKey::from_pkcs8_der(&STANDARD.decode(TEST_RSA_2048_PKCS8_DER_B64).unwrap())
            .unwrap();
    let rsa_spki = SubjectPublicKeyInfoOwned::from_der(
        rsa_key.to_public_key().to_public_key_der().unwrap().as_bytes(),
    )
    .unwrap();
    let rsa_sig = rsa_key
        .sign(Pkcs1v15Sign::new::<sha2::Sha256>(), Sha256::from_contents(&f.pae).as_ref())
        .unwrap();
    let result = f.verify(&f.conf(cert_vm(&with_spki(rsa_spki)), &rsa_sig), &allowed);
    assert!(result.is_ok(), "{:?}", result.err());

    let ed25519_oid = ObjectIdentifier::new_unwrap("1.3.101.112");
    let ed25519_spki = SubjectPublicKeyInfoOwned {
        algorithm: AlgorithmIdentifierOwned { oid: ed25519_oid, parameters: None },
        subject_public_key: BitString::from_bytes(&[0u8; 32]).unwrap(),
    };
    let err = f
        .verify(&f.conf(cert_vm(&with_spki(ed25519_spki)), &[0u8; 64]), &allowed)
        .expect_err("unsupported leaf key type");
    assert_eq!(
        err.downcast_ref::<x509::X509Error>(),
        Some(&x509::X509Error::UnsupportedSignatureAlgorithm(ed25519_oid))
    );
}

#[test]
fn test_certificate_validity_at_current_time() {
    let f = Fixture::new();
    let conf = f.cert_conf(&f.leaf(leaf_exts(&[ID])));
    let anchors = ref_value(None, Some(vec![anchor(&f.root, ids(&[ID]))]));
    assert!(f.verify(&conf, &anchors).is_ok());

    // The certificate has expired; the endorsement statement is still valid.
    let after_expiry = make_instant!("2028-06-01T00:00:00Z");
    assert!(f.verify_at(after_expiry, &conf, &anchors).is_err());

    // `verify_pes_confirmation` checks the certificate at the given time too.
    let pes_ref_value =
        PesReferenceValue { trust_anchor_set: anchors.trust_anchor_set, ..Default::default() };
    let verify_confirmation = |time| {
        verify_pes_confirmation(&conf, &pes_ref_value, &f.endorsement.serialized, None, time)
    };
    assert!(verify_confirmation(valid_time()).is_ok());
    assert!(verify_confirmation(after_expiry).is_err());
}

/// A [`Fixture`] plus a TSA to timestamp the PES signature made by `leaf_key`.
struct TsaFixture {
    f: Fixture,
    tsa: TestPki,
    /// TSA root certificate (DER) that the reference value trusts.
    trusted_tsa_root: Vec<u8>,
    sig: Vec<u8>,
}

impl TsaFixture {
    fn new() -> Self {
        let f = Fixture::new();
        let tsa = build_test_tsa_pki();
        let trusted_tsa_root = tsa.root_cert.to_der().unwrap();
        let sig = sign_p256(&f.leaf_key, &f.pae);
        Self { f, tsa, trusted_tsa_root, sig }
    }

    /// Certificate for `leaf_key` issued by `root`, valid `not_before` to
    /// `not_after`.
    fn leaf_valid(&self, not_before: Instant, not_after: Instant) -> Certificate {
        let (f, exts) = (&self.f, leaf_exts(&[ID]));
        leaf_cert_valid("Root", &f.root_key, &f.leaf_key, exts, not_before, not_after)
    }

    /// `root` valid `not_before` to `not_after` instead.
    fn anchor_valid(&self, not_before: Instant, not_after: Instant) -> Vec<u8> {
        ca_der_valid("Root", &self.f.root_key, not_before, not_after)
    }

    /// Token of the TSA for the PES signature, timestamped at `time`.
    fn token_at(&self, time: Instant) -> Vec<u8> {
        self.tsa.issue_token(&self.sig, time)
    }

    /// Verifies, on 2027-06-15, a confirmation carrying `leaf` and `tokens`
    /// against a reference value that trusts `anchor_der` and requires a
    /// timestamp from a TSA under `trusted_tsa_root`.
    fn verify(
        &self,
        leaf: &Certificate,
        anchor_der: &[u8],
        tokens: &[&[u8]],
    ) -> anyhow::Result<DefaultStatement> {
        let conf = attach_time_stamp_tokens(&self.f.conf(cert_vm(leaf), &self.sig), tokens);
        let ref_value = PesEndorsementReferenceValue {
            tsa: Some(make_tsa_ref_value(self.trusted_tsa_root.clone())),
            ..ref_value(None, Some(vec![anchor(anchor_der, ids(&[ID]))]))
        };
        self.f.verify_at(make_instant!("2027-06-15T00:00:00Z"), &conf, &ref_value)
    }
}

/// The leaf and the anchor must be valid at the timestamp, not at the time of
/// verification (2027-06-15).
#[test]
fn test_accepted_with_required_timestamp() {
    let t = TsaFixture::new();
    let (leaf, anchor) = (&t.f.leaf(leaf_exts(&[ID])), &t.f.root);
    let leaf_until_2027 =
        &t.leaf_valid(make_instant!("2026-01-01T00:00:00Z"), make_instant!("2027-01-01T00:00:00Z"));
    let anchor_until_2027 = &t
        .anchor_valid(make_instant!("2025-01-01T00:00:00Z"), make_instant!("2027-01-01T00:00:00Z"));
    let token_jun_2026: &[u8] = &t.token_at(make_instant!("2026-06-15T00:00:00Z"));
    let token_jun_2027: &[u8] = &t.token_at(make_instant!("2027-06-15T00:00:00Z"));

    for (label, leaf, anchor, tokens) in [
        ("timestamped within leaf and anchor validity", leaf, anchor, vec![token_jun_2026]),
        ("leaf expired since it was timestamped", leaf_until_2027, anchor, vec![token_jun_2026]),
        ("anchor expired since it was timestamped", leaf, anchor_until_2027, vec![token_jun_2026]),
        (
            "three tokens, only the last one usable",
            leaf_until_2027,
            anchor,
            vec![b"junk".as_slice(), token_jun_2027, token_jun_2026],
        ),
    ] {
        let result = t.verify(leaf, anchor, &tokens);
        assert!(result.is_ok(), "{label}: {:?}", result.err());
    }
}

#[test]
fn test_rejected_with_required_timestamp() {
    let t = TsaFixture::new();
    let (leaf, anchor) = (&t.f.leaf(leaf_exts(&[ID])), &t.f.root);
    let token_jun_2026: &[u8] = &t.token_at(make_instant!("2026-06-15T00:00:00Z"));
    assert!(t.verify(leaf, anchor, &[token_jun_2026]).is_ok());

    let token_jun_2027: &[u8] = &t.token_at(make_instant!("2027-06-15T00:00:00Z"));
    let token_for_other_signature: &[u8] =
        &t.tsa.issue_token(b"other signature", make_instant!("2026-06-15T00:00:00Z"));
    let leaf_from_sep_2026 =
        &t.leaf_valid(make_instant!("2026-09-01T00:00:00Z"), make_instant!("2028-01-01T00:00:00Z"));
    let leaf_until_2027 =
        &t.leaf_valid(make_instant!("2026-01-01T00:00:00Z"), make_instant!("2027-01-01T00:00:00Z"));
    let anchor_from_sep_2026 = &t
        .anchor_valid(make_instant!("2026-09-01T00:00:00Z"), make_instant!("2030-01-01T00:00:00Z"));
    let anchor_until_2027 = &t
        .anchor_valid(make_instant!("2025-01-01T00:00:00Z"), make_instant!("2027-01-01T00:00:00Z"));

    // Each row changes one thing from the accepted call above.
    for (label, leaf, anchor, tokens) in [
        ("signature has no token", leaf, anchor, vec![]),
        ("token for a different signature", leaf, anchor, vec![token_for_other_signature]),
        ("timestamped before leaf validity", leaf_from_sep_2026, anchor, vec![token_jun_2026]),
        ("timestamped after leaf validity", leaf_until_2027, anchor, vec![token_jun_2027]),
        ("timestamped before anchor validity", leaf, anchor_from_sep_2026, vec![token_jun_2026]),
        ("timestamped after anchor validity", leaf, anchor_until_2027, vec![token_jun_2027]),
    ] {
        assert!(t.verify(leaf, anchor, &tokens).is_err(), "{label}");
    }
}

#[test]
fn test_rejected_with_timestamp_from_untrusted_tsa() {
    let mut t = TsaFixture::new();
    let (leaf, anchor) = (t.f.leaf(leaf_exts(&[ID])), t.f.root.clone());
    let token = t.token_at(make_instant!("2026-06-15T00:00:00Z"));
    assert!(t.verify(&leaf, &anchor, &[&token]).is_ok());

    t.trusted_tsa_root = t.f.other_root.clone();
    assert!(t.verify(&leaf, &anchor, &[&token]).is_err());
}
