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

use alloc::{format, vec, vec::Vec};

use const_oid::{
    AssociatedOid, ObjectIdentifier,
    db::{
        rfc5280::{
            ANY_EXTENDED_KEY_USAGE, ID_CE_BASIC_CONSTRAINTS, ID_CE_EXT_KEY_USAGE,
            ID_CE_INHIBIT_ANY_POLICY, ID_CE_NAME_CONSTRAINTS, ID_CE_SUBJECT_ALT_NAME,
            ID_KP_CODE_SIGNING, ID_KP_SERVER_AUTH, ID_KP_TIME_STAMPING,
        },
        rfc5912::ECDSA_WITH_SHA_256,
    },
};
use oak_time::{Duration, Instant, make_instant};
use p256::{ecdsa::signature::Signer as _, pkcs8::EncodePublicKey as _};
use x509_cert::{
    Certificate, TbsCertificate, Version,
    der::{
        DateTime as DerDateTime, Decode, Encode,
        asn1::{BitString, GeneralizedTime, Ia5String, OctetString},
        flagset::FlagSet,
    },
    ext::{
        Extension,
        pkix::{
            BasicConstraints, ExtendedKeyUsage, KeyUsage, KeyUsages, SubjectAltName,
            SubjectKeyIdentifier, name::GeneralName,
        },
    },
    serial_number::SerialNumber,
    spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned},
    time::{Time, Validity},
};

use super::{
    MAX_CHAIN_DEPTH, X509Error, verify_ca_constraints, verify_cert_validity_contains,
    verify_certificate_chain, verify_leaf_constraints,
};

pub(crate) struct CertSpec<'a> {
    pub(crate) version: Version,
    pub(crate) serial: u32,
    pub(crate) issuer_cn: &'a str,
    pub(crate) subject_cn: &'a str,
    pub(crate) not_before: Instant,
    pub(crate) not_after: Instant,
    pub(crate) subject_key: &'a p256::ecdsa::SigningKey,
    pub(crate) issuer_key: &'a p256::ecdsa::SigningKey,
    pub(crate) extensions: Vec<Extension>,
}

pub(crate) fn p256_key(seed: u8) -> p256::ecdsa::SigningKey {
    p256::ecdsa::SigningKey::from_slice(&[seed; 32]).expect("valid P-256 secret scalar")
}

fn instant_to_x509_time(instant: Instant) -> Time {
    let secs = u64::try_from(instant.into_unix_seconds()).expect("non-negative timestamp");
    let dt = DerDateTime::from_unix_duration(core::time::Duration::from_secs(secs)).unwrap();
    Time::GeneralTime(GeneralizedTime::from_date_time(dt))
}

pub(crate) fn make_ext<T: AssociatedOid + Encode>(critical: bool, value: &T) -> Extension {
    Extension {
        extn_id: T::OID,
        critical,
        extn_value: OctetString::new(value.to_der().unwrap()).unwrap(),
    }
}

pub(crate) fn raw_ext(extn_id: ObjectIdentifier, critical: bool, raw_der: &[u8]) -> Extension {
    Extension { extn_id, critical, extn_value: OctetString::new(raw_der).unwrap() }
}

pub(crate) fn build_cert(spec: &CertSpec<'_>) -> Certificate {
    let sig_alg = AlgorithmIdentifierOwned { oid: ECDSA_WITH_SHA_256, parameters: None };
    let spki_der = spec.subject_key.verifying_key().to_public_key_der().unwrap();
    let tbs_certificate = TbsCertificate {
        version: spec.version,
        serial_number: SerialNumber::from(spec.serial),
        signature: sig_alg.clone(),
        issuer: format!("CN={}", spec.issuer_cn).parse().unwrap(),
        validity: Validity {
            not_before: instant_to_x509_time(spec.not_before),
            not_after: instant_to_x509_time(spec.not_after),
        },
        subject: format!("CN={}", spec.subject_cn).parse().unwrap(),
        subject_public_key_info: SubjectPublicKeyInfoOwned::from_der(spki_der.as_bytes()).unwrap(),
        issuer_unique_id: None,
        subject_unique_id: None,
        extensions: (!spec.extensions.is_empty()).then(|| spec.extensions.clone()),
    };

    let tbs_der = tbs_certificate.to_der().unwrap();
    let sig: p256::ecdsa::Signature = spec.issuer_key.sign(&tbs_der);
    let sig_der = sig.to_der();

    Certificate {
        tbs_certificate,
        signature_algorithm: sig_alg,
        signature: BitString::from_bytes(sig_der.as_bytes()).unwrap(),
    }
}

pub(crate) fn default_ca_extensions(path_len_constraint: Option<u8>) -> Vec<Extension> {
    vec![
        make_ext(true, &BasicConstraints { ca: true, path_len_constraint }),
        make_ext(true, &KeyUsage(KeyUsages::KeyCertSign.into())),
    ]
}

pub(crate) fn default_signer_extensions() -> Vec<Extension> {
    vec![
        make_ext(true, &BasicConstraints { ca: false, path_len_constraint: None }),
        make_ext(true, &KeyUsage(KeyUsages::DigitalSignature.into())),
        make_ext(true, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING])),
    ]
}

#[test]
fn test_verify_leaf_constraints() {
    let root_key = p256_key(0x11);
    let leaf_key = p256_key(0x22);
    let sig_or_nr = KeyUsages::DigitalSignature | KeyUsages::NonRepudiation;
    let dig_sig_only = FlagSet::<KeyUsages>::from(KeyUsages::DigitalSignature);
    let make_leaf = |version: Version, extensions: Vec<Extension>| {
        build_cert(&CertSpec {
            version,
            serial: 3,
            issuer_cn: "Test CA",
            subject_cn: "Test Leaf",
            not_before: make_instant!("2026-01-01T00:00:00Z"),
            not_after: make_instant!("2028-01-01T00:00:00Z"),
            subject_key: &leaf_key,
            issuer_key: &root_key,
            extensions,
        })
    };

    // Valid with digitalSignature, with nonRepudiation, or without optional
    // KeyUsage / BasicConstraints, and with non-critical informational
    // extensions.
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(Version::V3, default_signer_extensions()),
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(
                Version::V3,
                vec![
                    make_ext(false, &KeyUsage(KeyUsages::NonRepudiation.into())),
                    make_ext(true, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING])),
                    raw_ext(ID_CE_INHIBIT_ANY_POLICY, false, &[0x02, 0x01, 0x00]),
                ],
            ),
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(
                Version::V3,
                vec![make_ext(true, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING]))]
            ),
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(
                Version::V3,
                vec![
                    make_ext(true, &BasicConstraints { ca: true, path_len_constraint: None }),
                    make_ext(true, &KeyUsage(KeyUsages::DigitalSignature | KeyUsages::KeyCertSign)),
                ],
            ),
            dig_sig_only,
            None,
        ),
        Ok(())
    );

    // RFC 5280 Section 4.2.1.12 accepts non-critical and multi-OID
    // leaf ExtendedKeyUsage containing the required OID.
    for exts in [
        vec![make_ext(false, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING]))],
        vec![make_ext(true, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING, ID_KP_CODE_SIGNING]))],
    ] {
        assert_eq!(
            verify_leaf_constraints(
                &make_leaf(Version::V3, exts),
                sig_or_nr,
                Some(ID_KP_TIME_STAMPING),
            ),
            Ok(())
        );
    }

    // Missing, mismatched, or anyExtendedKeyUsage-only leaf EKU fails with
    // MissingExtendedKeyUsage(required_oid).
    for bad_exts in [
        vec![],
        vec![make_ext(true, &ExtendedKeyUsage(vec![ID_KP_CODE_SIGNING]))],
        vec![make_ext(false, &ExtendedKeyUsage(vec![ANY_EXTENDED_KEY_USAGE]))],
    ] {
        assert_eq!(
            verify_leaf_constraints(
                &make_leaf(Version::V3, bad_exts),
                sig_or_nr,
                Some(ID_KP_TIME_STAMPING),
            ),
            Err(X509Error::MissingExtendedKeyUsage(ID_KP_TIME_STAMPING))
        );
    }

    // With required_eku: None, absent EKU or EKU containing anyExtendedKeyUsage
    // (critical or non-critical) is accepted, while purpose-restricted EKU
    // (critical or non-critical) fails per RFC 5280 Section 4.2.1.12.
    for exts in [
        vec![],
        vec![make_ext(false, &ExtendedKeyUsage(vec![ANY_EXTENDED_KEY_USAGE]))],
        vec![make_ext(true, &ExtendedKeyUsage(vec![ANY_EXTENDED_KEY_USAGE]))],
        vec![make_ext(false, &ExtendedKeyUsage(vec![ID_KP_SERVER_AUTH, ANY_EXTENDED_KEY_USAGE]))],
    ] {
        assert_eq!(
            verify_leaf_constraints(&make_leaf(Version::V3, exts), dig_sig_only, None),
            Ok(())
        );
    }
    for critical in [false, true] {
        assert_eq!(
            verify_leaf_constraints(
                &make_leaf(
                    Version::V3,
                    vec![make_ext(critical, &ExtendedKeyUsage(vec![ID_KP_SERVER_AUTH]))],
                ),
                dig_sig_only,
                None,
            ),
            Err(X509Error::MissingExtendedKeyUsage(ANY_EXTENDED_KEY_USAGE))
        );
    }

    // Non-v3 certificates are rejected.
    for bad_version in [Version::V1, Version::V2] {
        assert_eq!(
            verify_leaf_constraints(
                &make_leaf(bad_version, default_signer_extensions()),
                sig_or_nr,
                Some(ID_KP_TIME_STAMPING),
            ),
            Err(X509Error::UnsupportedCertificateVersion)
        );
    }

    // Corrupt or empty EKU (critical or non-critical) and corrupt
    // BasicConstraints DER propagate X509Error::Der regardless of required_eku.
    for (required_eku, critical, raw) in [
        (Some(ID_KP_TIME_STAMPING), true, &[0x30u8, 0x80][..]),
        (Some(ID_KP_TIME_STAMPING), true, &[0x30u8, 0x00][..]),
        (None, false, &[0x30u8, 0x80][..]),
        (None, false, &[0x30u8, 0x00][..]),
    ] {
        assert!(matches!(
            verify_leaf_constraints(
                &make_leaf(Version::V3, vec![raw_ext(ID_CE_EXT_KEY_USAGE, critical, raw)]),
                sig_or_nr,
                required_eku,
            ),
            Err(X509Error::Der(_))
        ));
    }
    assert!(matches!(
        verify_leaf_constraints(
            &make_leaf(Version::V3, vec![raw_ext(ID_CE_BASIC_CONSTRAINTS, false, &[0x30, 0x80])]),
            dig_sig_only,
            None,
        ),
        Err(X509Error::Der(_))
    ));

    // Duplicate extension OIDs are rejected per RFC 5280 Section 4.2.
    assert!(matches!(
        verify_leaf_constraints(
            &make_leaf(
                Version::V3,
                vec![
                    make_ext(false, &SubjectKeyIdentifier(OctetString::new([1, 2]).unwrap())),
                    make_ext(false, &SubjectKeyIdentifier(OctetString::new([3, 4]).unwrap())),
                ],
            ),
            dig_sig_only,
            None,
        ),
        Err(X509Error::Der(_))
    ));

    // Unrecognized critical extensions on the leaf certificate are rejected.
    let mut unhandled_crit_exts = default_signer_extensions();
    unhandled_crit_exts.push(raw_ext(ID_CE_INHIBIT_ANY_POLICY, true, &[0x02, 0x01, 0x00]));
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(Version::V3, unhandled_crit_exts),
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::UnhandledCriticalExtension(ID_CE_INHIBIT_ANY_POLICY))
    );

    // KeyUsage intersection: KeyEncipherment fails
    // DigitalSignature|NonRepudiation, and NonRepudiation-only fails
    // DigitalSignature-only.
    let no_sig_ku = FlagSet::<KeyUsages>::from(KeyUsages::KeyEncipherment);
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(
                Version::V3,
                vec![
                    make_ext(true, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING])),
                    make_ext(true, &KeyUsage(no_sig_ku)),
                ],
            ),
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::MissingKeyUsage(sig_or_nr))
    );
    assert_eq!(
        verify_leaf_constraints(
            &make_leaf(
                Version::V3,
                vec![make_ext(true, &KeyUsage(KeyUsages::NonRepudiation.into()))]
            ),
            dig_sig_only,
            None,
        ),
        Err(X509Error::MissingKeyUsage(dig_sig_only))
    );

    // Unconditional SubjectAltName validation (RFC 5280 Section 4.2.1.6): valid
    // non-empty SAN succeeds (critical or non-critical), while empty or corrupt
    // SAN DER is rejected regardless of required_eku.
    let valid_san =
        SubjectAltName(vec![GeneralName::DnsName(Ia5String::new("leaf.example.com").unwrap())]);
    for (eku_req, base_exts) in [
        (None, vec![]),
        (
            Some(ID_KP_TIME_STAMPING),
            vec![make_ext(true, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING]))],
        ),
    ] {
        for critical in [false, true] {
            let mut ok_exts = base_exts.clone();
            ok_exts.push(make_ext(critical, &valid_san));
            assert_eq!(
                verify_leaf_constraints(&make_leaf(Version::V3, ok_exts), dig_sig_only, eku_req),
                Ok(())
            );

            let mut empty_san_exts = base_exts.clone();
            empty_san_exts.push(raw_ext(ID_CE_SUBJECT_ALT_NAME, critical, &[0x30, 0x00]));
            assert!(matches!(
                verify_leaf_constraints(
                    &make_leaf(Version::V3, empty_san_exts),
                    dig_sig_only,
                    eku_req,
                ),
                Err(X509Error::Der(_))
            ));
        }

        let mut corrupt_san_exts = base_exts;
        corrupt_san_exts.push(raw_ext(ID_CE_SUBJECT_ALT_NAME, false, &[0x30, 0x80]));
        assert!(matches!(
            verify_leaf_constraints(
                &make_leaf(Version::V3, corrupt_san_exts),
                dig_sig_only,
                eku_req,
            ),
            Err(X509Error::Der(_))
        ));
    }
}

#[test]
fn test_verify_ca_constraints() {
    let ca_key = p256_key(0x11);
    let make_ca = |version: Version, extensions: Vec<Extension>| {
        build_cert(&CertSpec {
            version,
            serial: 1,
            issuer_cn: "Test TSA Root CA",
            subject_cn: "Test TSA Root CA",
            not_before: make_instant!("2020-01-01T00:00:00Z"),
            not_after: make_instant!("2035-01-01T00:00:00Z"),
            subject_key: &ca_key,
            issuer_key: &ca_key,
            extensions,
        })
    };

    // Valid CA with pathLenConstraint = 1 allows 0 or 1 intermediates below and
    // rejects 2.
    let ca_pathlen_1 = make_ca(Version::V3, default_ca_extensions(Some(1)));
    assert_eq!(verify_ca_constraints(&ca_pathlen_1, 0, Some(ID_KP_TIME_STAMPING)), Ok(()));
    assert_eq!(verify_ca_constraints(&ca_pathlen_1, 1, Some(ID_KP_TIME_STAMPING)), Ok(()));
    assert_eq!(
        verify_ca_constraints(&ca_pathlen_1, 2, Some(ID_KP_TIME_STAMPING)),
        Err(X509Error::PathLenConstraintExceeded)
    );

    // Non-v3 CA certificate is rejected.
    assert_eq!(
        verify_ca_constraints(
            &make_ca(Version::V1, default_ca_extensions(None)),
            0,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::UnsupportedCertificateVersion)
    );

    // Missing or cA=false BasicConstraints is rejected; corrupt DER (or u8
    // overflow on pathLenConstraint = 256) propagates X509Error::Der.
    assert_eq!(
        verify_ca_constraints(&make_ca(Version::V3, vec![]), 0, Some(ID_KP_TIME_STAMPING)),
        Err(X509Error::MissingCaBasicConstraints)
    );
    assert_eq!(
        verify_ca_constraints(
            &make_ca(
                Version::V3,
                vec![make_ext(true, &BasicConstraints { ca: false, path_len_constraint: None })]
            ),
            0,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::MissingCaBasicConstraints)
    );
    // SEQUENCE { BOOLEAN TRUE, INTEGER 256 } -> 30 07 01 01 ff 02 02 01 00
    assert!(matches!(
        verify_ca_constraints(
            &make_ca(
                Version::V3,
                vec![raw_ext(
                    ID_CE_BASIC_CONSTRAINTS,
                    true,
                    &[0x30, 0x07, 0x01, 0x01, 0xFF, 0x02, 0x02, 0x01, 0x00]
                )]
            ),
            0,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::Der(_))
    ));

    // KeyUsage without keyCertSign is rejected.
    assert_eq!(
        verify_ca_constraints(
            &make_ca(
                Version::V3,
                vec![
                    make_ext(true, &BasicConstraints { ca: true, path_len_constraint: None }),
                    make_ext(true, &KeyUsage(KeyUsages::DigitalSignature.into())),
                ]
            ),
            0,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::MissingKeyUsage(KeyUsages::KeyCertSign.into()))
    );

    // CA ExtendedKeyUsage with required_eku: Some(oid) permits `oid` or
    // anyExtendedKeyUsage (critical or non-critical) and rejects unrelated
    // purposes such as id-kp-serverAuth.
    for (critical, allowed_oid) in
        [(false, ID_KP_TIME_STAMPING), (true, ID_KP_TIME_STAMPING), (false, ANY_EXTENDED_KEY_USAGE)]
    {
        let mut exts = default_ca_extensions(None);
        exts.push(make_ext(critical, &ExtendedKeyUsage(vec![allowed_oid])));
        assert_eq!(
            verify_ca_constraints(&make_ca(Version::V3, exts), 0, Some(ID_KP_TIME_STAMPING)),
            Ok(())
        );
    }

    for critical in [false, true] {
        let mut tls_only_ca_exts = default_ca_extensions(None);
        tls_only_ca_exts.push(make_ext(critical, &ExtendedKeyUsage(vec![ID_KP_SERVER_AUTH])));
        assert_eq!(
            verify_ca_constraints(
                &make_ca(Version::V3, tls_only_ca_exts),
                0,
                Some(ID_KP_TIME_STAMPING),
            ),
            Err(X509Error::MissingExtendedKeyUsage(ID_KP_TIME_STAMPING))
        );
    }

    // With required_eku: None, CA EKU must permit anyExtendedKeyUsage
    // (critical or non-critical); unrelated EKUs fail per RFC 5280 Section
    // 4.2.1.12, and empty EKU (`SEQUENCE {}`) fails DER validation.
    for critical in [false, true] {
        let mut any_eku_ca_exts = default_ca_extensions(None);
        any_eku_ca_exts.push(make_ext(critical, &ExtendedKeyUsage(vec![ANY_EXTENDED_KEY_USAGE])));
        assert_eq!(verify_ca_constraints(&make_ca(Version::V3, any_eku_ca_exts), 0, None), Ok(()));

        let mut tls_ca_exts = default_ca_extensions(None);
        tls_ca_exts.push(make_ext(critical, &ExtendedKeyUsage(vec![ID_KP_SERVER_AUTH])));
        assert_eq!(
            verify_ca_constraints(&make_ca(Version::V3, tls_ca_exts), 0, None),
            Err(X509Error::MissingExtendedKeyUsage(ANY_EXTENDED_KEY_USAGE))
        );
    }
    let mut empty_eku_ca_exts = default_ca_extensions(None);
    empty_eku_ca_exts.push(raw_ext(ID_CE_EXT_KEY_USAGE, false, &[0x30, 0x00]));
    assert!(matches!(
        verify_ca_constraints(&make_ca(Version::V3, empty_eku_ca_exts), 0, None),
        Err(X509Error::Der(_))
    ));

    // Critical NameConstraints on a CA certificate is rejected as unhandled.
    let mut name_constrained_exts = default_ca_extensions(None);
    name_constrained_exts.push(raw_ext(ID_CE_NAME_CONSTRAINTS, true, &[0x30, 0x00]));
    assert_eq!(
        verify_ca_constraints(
            &make_ca(Version::V3, name_constrained_exts),
            0,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::UnhandledCriticalExtension(ID_CE_NAME_CONSTRAINTS))
    );
}

#[test]
fn test_verify_certificate_chain_validity_and_self_issued_path_len() {
    let root_key = p256_key(0x11);
    let rollover_key = p256_key(0x12);
    let sub_ca_key = p256_key(0x22);
    let signer_key = p256_key(0x33);

    let not_before = make_instant!("2026-01-01T00:00:00Z");
    let not_after = make_instant!("2028-01-01T00:00:00Z");

    let root_pathlen_0 = build_cert(&CertSpec {
        version: Version::V3,
        serial: 1,
        issuer_cn: "Test TSA Root CA",
        subject_cn: "Test TSA Root CA",
        not_before,
        not_after,
        subject_key: &root_key,
        issuer_key: &root_key,
        extensions: default_ca_extensions(Some(0)),
    });

    // Self-issued key-rollover intermediate (`subject == issuer`) does not
    // increment non-self-issued intermediate count per RFC 5280 Section
    // 6.1.4(l).
    let self_issued_rollover = build_cert(&CertSpec {
        version: Version::V3,
        serial: 2,
        issuer_cn: "Test TSA Root CA",
        subject_cn: "Test TSA Root CA",
        not_before,
        not_after,
        subject_key: &rollover_key,
        issuer_key: &root_key,
        extensions: default_ca_extensions(None),
    });
    let leaf_under_rollover = build_cert(&CertSpec {
        version: Version::V3,
        serial: 3,
        issuer_cn: "Test TSA Root CA",
        subject_cn: "Test TSA Signer",
        not_before,
        not_after,
        subject_key: &signer_key,
        issuer_key: &rollover_key,
        extensions: default_signer_extensions(),
    });

    // Exact validity boundary checks (`not_before` and `not_after` inclusive).
    assert_eq!(verify_cert_validity_contains(&leaf_under_rollover, not_before), Ok(()));
    assert_eq!(verify_cert_validity_contains(&leaf_under_rollover, not_after), Ok(()));
    assert_eq!(
        verify_cert_validity_contains(&leaf_under_rollover, not_before - Duration::from_nanos(1)),
        Err(X509Error::CertificateValidityPeriod)
    );
    assert_eq!(
        verify_cert_validity_contains(&leaf_under_rollover, not_after + Duration::from_nanos(1)),
        Err(X509Error::CertificateValidityPeriod)
    );

    let sig_or_nr = KeyUsages::DigitalSignature | KeyUsages::NonRepudiation;

    // Empty trusted roots fails immediately.
    assert_eq!(
        verify_certificate_chain(
            &leaf_under_rollover,
            &[],
            &[],
            not_before,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::EmptyTrustedRoots)
    );

    // Direct leaf-anchor match succeeds.
    assert_eq!(
        verify_certificate_chain(
            &leaf_under_rollover,
            &[],
            core::slice::from_ref(&leaf_under_rollover),
            not_before,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );

    // Self-issued intermediate under pathLenConstraint=0 root succeeds.
    assert_eq!(
        verify_certificate_chain(
            &leaf_under_rollover,
            &[leaf_under_rollover.clone(), self_issued_rollover],
            core::slice::from_ref(&root_pathlen_0),
            not_before,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );

    // Non-self-issued intermediate under pathLenConstraint=0 root fails with
    // PathLenConstraintExceeded.
    let non_self_issued_sub_ca = build_cert(&CertSpec {
        version: Version::V3,
        serial: 4,
        issuer_cn: "Test TSA Root CA",
        subject_cn: "Test TSA Sub CA",
        not_before,
        not_after,
        subject_key: &sub_ca_key,
        issuer_key: &root_key,
        extensions: default_ca_extensions(None),
    });
    let leaf_under_sub_ca = build_cert(&CertSpec {
        version: Version::V3,
        serial: 5,
        issuer_cn: "Test TSA Sub CA",
        subject_cn: "Test TSA Signer",
        not_before,
        not_after,
        subject_key: &signer_key,
        issuer_key: &sub_ca_key,
        extensions: default_signer_extensions(),
    });
    assert_eq!(
        verify_certificate_chain(
            &leaf_under_sub_ca,
            &[leaf_under_sub_ca.clone(), non_self_issued_sub_ca],
            core::slice::from_ref(&root_pathlen_0),
            not_before,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::PathLenConstraintExceeded)
    );

    // Valid leaf signed by an expired issuer fails with
    // CertificateValidityPeriod in verify_issuer.
    let expired_issuer = build_cert(&CertSpec {
        version: Version::V3,
        serial: 6,
        issuer_cn: "Test TSA Sub CA",
        subject_cn: "Test TSA Sub CA",
        not_before: make_instant!("2024-01-01T00:00:00Z"),
        not_after: make_instant!("2025-01-01T00:00:00Z"),
        subject_key: &sub_ca_key,
        issuer_key: &sub_ca_key,
        extensions: default_ca_extensions(None),
    });
    assert_eq!(
        verify_certificate_chain(
            &leaf_under_sub_ca,
            &[],
            core::slice::from_ref(&expired_issuer),
            not_before,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::CertificateValidityPeriod)
    );

    // Direct trust-anchor leaf still runs verify_leaf_constraints before
    // returning Ok (keyCertSign-only root fails DigitalSignature check).
    let dig_sig = FlagSet::<KeyUsages>::from(KeyUsages::DigitalSignature);
    assert_eq!(
        verify_certificate_chain(
            &root_pathlen_0,
            &[],
            core::slice::from_ref(&root_pathlen_0),
            not_before,
            dig_sig,
            None,
        ),
        Err(X509Error::MissingKeyUsage(dig_sig))
    );

    // verify_certificate_chain threads required_eku into verify_issuer: an
    // issuer constrained to id-kp-timeStamping passes when required_eku is
    // Some(ID_KP_TIME_STAMPING) and fails when required_eku is None.
    let mut tsa_issuer_exts = default_ca_extensions(None);
    tsa_issuer_exts.push(make_ext(false, &ExtendedKeyUsage(vec![ID_KP_TIME_STAMPING])));
    let tsa_issuer = build_cert(&CertSpec {
        version: Version::V3,
        serial: 7,
        issuer_cn: "Test TSA Sub CA",
        subject_cn: "Test TSA Sub CA",
        not_before,
        not_after,
        subject_key: &sub_ca_key,
        issuer_key: &sub_ca_key,
        extensions: tsa_issuer_exts,
    });
    assert_eq!(
        verify_certificate_chain(
            &leaf_under_sub_ca,
            &[],
            core::slice::from_ref(&tsa_issuer),
            not_before,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );
    let leaf_no_eku = build_cert(&CertSpec {
        version: Version::V3,
        serial: 8,
        issuer_cn: "Test TSA Sub CA",
        subject_cn: "Test Leaf",
        not_before,
        not_after,
        subject_key: &signer_key,
        issuer_key: &sub_ca_key,
        extensions: vec![make_ext(true, &KeyUsage(dig_sig))],
    });
    assert_eq!(
        verify_certificate_chain(
            &leaf_no_eku,
            &[],
            core::slice::from_ref(&tsa_issuer),
            not_before,
            dig_sig,
            None,
        ),
        Err(X509Error::MissingExtendedKeyUsage(ANY_EXTENDED_KEY_USAGE))
    );
}

#[test]
fn test_verify_certificate_chain_max_depth_error_precedence_and_dos_bound() {
    let validation_time = make_instant!("2026-06-15T12:00:00Z");
    let not_before = make_instant!("2025-01-01T00:00:00Z");
    let not_after = make_instant!("2030-01-01T00:00:00Z");

    // 1. Build a chain of N certificates (`[leaf, I_1, ..., I_{N-2}, root]`)
    //    and verify exact MAX_CHAIN_DEPTH acceptance vs MAX_CHAIN_DEPTH + 1
    //    rejection.
    let build_chain_of_len = |chain_len: usize| -> (Certificate, Vec<Certificate>, Certificate) {
        assert!(chain_len >= 2);
        let keys: Vec<p256::ecdsa::SigningKey> =
            (0..chain_len).map(|i| p256_key(u8::try_from(i + 1).unwrap())).collect();
        let names: Vec<alloc::string::String> = (0..chain_len)
            .map(|i| {
                if i == 0 {
                    "Leaf TSA Signer".into()
                } else if i + 1 == chain_len {
                    "Root TSA CA".into()
                } else {
                    format!("Intermediate CA {i}")
                }
            })
            .collect();

        let root = build_cert(&CertSpec {
            version: Version::V3,
            serial: 100,
            issuer_cn: &names[chain_len - 1],
            subject_cn: &names[chain_len - 1],
            not_before,
            not_after,
            subject_key: &keys[chain_len - 1],
            issuer_key: &keys[chain_len - 1],
            extensions: default_ca_extensions(None),
        });

        let mut intermediates = Vec::new();
        for i in 1..(chain_len - 1) {
            intermediates.push(build_cert(&CertSpec {
                version: Version::V3,
                serial: u32::try_from(100 + i).unwrap(),
                issuer_cn: &names[i + 1],
                subject_cn: &names[i],
                not_before,
                not_after,
                subject_key: &keys[i],
                issuer_key: &keys[i + 1],
                extensions: default_ca_extensions(None),
            }));
        }

        let leaf = build_cert(&CertSpec {
            version: Version::V3,
            serial: 200,
            issuer_cn: &names[1],
            subject_cn: &names[0],
            not_before,
            not_after,
            subject_key: &keys[0],
            issuer_key: &keys[1],
            extensions: default_signer_extensions(),
        });

        let mut token_certs = vec![leaf.clone()];
        token_certs.extend(intermediates);
        (leaf, token_certs, root)
    };

    let sig_or_nr = KeyUsages::DigitalSignature | KeyUsages::NonRepudiation;

    let (leaf_ok, certs_ok, root_ok) = build_chain_of_len(MAX_CHAIN_DEPTH);
    assert_eq!(
        verify_certificate_chain(
            &leaf_ok,
            &certs_ok,
            core::slice::from_ref(&root_ok),
            validation_time,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Ok(())
    );

    let (leaf_too_deep, certs_too_deep, root_too_deep) = build_chain_of_len(MAX_CHAIN_DEPTH + 1);
    assert_eq!(
        verify_certificate_chain(
            &leaf_too_deep,
            &certs_too_deep,
            core::slice::from_ref(&root_too_deep),
            validation_time,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::UntrustedCertificateChain)
    );

    // 2. Rolled-over intermediate CAs sharing a Subject DN: an untrusted valid
    //    intermediate must report UntrustedCertificateChain rather than being
    //    clobbered by SignatureVerification or CertificateValidityPeriod from
    //    an expired wrong-key cert with the same Subject DN, regardless of
    //    certificate order in token_certs or tsa_root_certs.
    let unrelated_root_key = p256_key(0x90);
    let untrusted_root_key = p256_key(0x91);
    let new_interm_key = p256_key(0x92);
    let old_interm_key = p256_key(0x93);
    let leaf_key = p256_key(0x94);

    let unrelated_trusted_root = build_cert(&CertSpec {
        version: Version::V3,
        serial: 1,
        issuer_cn: "Trusted Root CA",
        subject_cn: "Trusted Root CA",
        not_before,
        not_after,
        subject_key: &unrelated_root_key,
        issuer_key: &unrelated_root_key,
        extensions: default_ca_extensions(None),
    });
    let interm_new = build_cert(&CertSpec {
        version: Version::V3,
        serial: 2,
        issuer_cn: "Untrusted Root CA",
        subject_cn: "Shared Intermediate CA",
        not_before,
        not_after,
        subject_key: &new_interm_key,
        issuer_key: &untrusted_root_key,
        extensions: default_ca_extensions(None),
    });
    let interm_old_wrong_key = build_cert(&CertSpec {
        version: Version::V3,
        serial: 3,
        issuer_cn: "Untrusted Root CA",
        subject_cn: "Shared Intermediate CA",
        not_before: make_instant!("2020-01-01T00:00:00Z"),
        not_after: make_instant!("2024-01-01T00:00:00Z"),
        subject_key: &old_interm_key,
        issuer_key: &untrusted_root_key,
        extensions: default_ca_extensions(None),
    });
    let leaf = build_cert(&CertSpec {
        version: Version::V3,
        serial: 4,
        issuer_cn: "Shared Intermediate CA",
        subject_cn: "TSA Signer",
        not_before,
        not_after,
        subject_key: &leaf_key,
        issuer_key: &new_interm_key,
        extensions: default_signer_extensions(),
    });

    for roots in [
        vec![unrelated_trusted_root.clone()],
        vec![unrelated_trusted_root.clone(), interm_old_wrong_key.clone()],
    ] {
        for bundle in [
            vec![leaf.clone(), interm_new.clone(), interm_old_wrong_key.clone()],
            vec![leaf.clone(), interm_old_wrong_key.clone(), interm_new.clone()],
        ] {
            assert_eq!(
                verify_certificate_chain(
                    &leaf,
                    &bundle,
                    &roots,
                    validation_time,
                    sig_or_nr,
                    Some(ID_KP_TIME_STAMPING),
                ),
                Err(X509Error::UntrustedCertificateChain)
            );
        }
    }

    // 3. Adversarial bundle of 20 distinct self-issued CA certificates sharing
    //    the same Subject DN and signing key is bounded by
    //    MAX_CHAIN_VERIFICATIONS rather than exploring P(20, 8) permutations.
    let loop_key = p256_key(0xA5);
    let loop_leaf = build_cert(&CertSpec {
        version: Version::V3,
        serial: 500,
        issuer_cn: "Loop CA",
        subject_cn: "Loop Leaf",
        not_before,
        not_after,
        subject_key: &leaf_key,
        issuer_key: &loop_key,
        extensions: default_signer_extensions(),
    });
    let mut adversarial_bundle: Vec<Certificate> = (1..=20)
        .map(|serial| {
            build_cert(&CertSpec {
                version: Version::V3,
                serial,
                issuer_cn: "Loop CA",
                subject_cn: "Loop CA",
                not_before,
                not_after,
                subject_key: &loop_key,
                issuer_key: &loop_key,
                extensions: default_ca_extensions(None),
            })
        })
        .collect();
    adversarial_bundle.insert(0, loop_leaf.clone());

    assert_eq!(
        verify_certificate_chain(
            &loop_leaf,
            &adversarial_bundle,
            core::slice::from_ref(&unrelated_trusted_root),
            validation_time,
            sig_or_nr,
            Some(ID_KP_TIME_STAMPING),
        ),
        Err(X509Error::UntrustedCertificateChain)
    );
}
