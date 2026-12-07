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

//! X.509 certificate signature and chain validation.
//!
//! Authoritative specifications:
//! - RFC 5280 (Internet X.509 PKI Certificate and CRL Profile): <https://www.rfc-editor.org/rfc/rfc5280>
//! - RFC 3279 (Algorithms and Identifiers for X.509 PKI): <https://www.rfc-editor.org/rfc/rfc3279>
//! - RFC 4055 (Additional Algorithms and Identifiers for RSA PKCS #1): <https://www.rfc-editor.org/rfc/rfc4055>
//! - RFC 5758 (X.509 PKI Validation for DSA and ECDSA): <https://www.rfc-editor.org/rfc/rfc5758>
//! - NIST SP 800-57 Part 1 Rev. 5: <https://csrc.nist.gov/pubs/sp/800/57/pt1/r5/final>

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

use const_oid::{
    ObjectIdentifier,
    db::{
        rfc5280::{
            ANY_EXTENDED_KEY_USAGE, ID_CE_BASIC_CONSTRAINTS, ID_CE_EXT_KEY_USAGE, ID_CE_KEY_USAGE,
            ID_KP_TIME_STAMPING,
        },
        rfc5912::{
            ECDSA_WITH_SHA_256, ECDSA_WITH_SHA_384, ECDSA_WITH_SHA_512, ID_EC_PUBLIC_KEY,
            ID_SHA_256, ID_SHA_384, ID_SHA_512, RSA_ENCRYPTION, SECP_256_R_1,
            SHA_256_WITH_RSA_ENCRYPTION, SHA_384_WITH_RSA_ENCRYPTION, SHA_512_WITH_RSA_ENCRYPTION,
        },
    },
};
use ecdsa::signature::hazmat::PrehashVerifier as _;
use oak_digest::{Digest, Sha256, Sha384, Sha512};
use oak_time::Instant;
use rsa::{Pkcs1v15Sign, RsaPublicKey, traits::PublicKeyParts as _};
use x509_cert::{
    Certificate, Version,
    der::{self, Encode, flagset::FlagSet, referenced::OwnedToRef as _},
    ext::pkix::{BasicConstraints, ExtendedKeyUsage, KeyUsage, KeyUsages},
    spki::{AlgorithmIdentifierOwned, SubjectPublicKeyInfoOwned},
};

#[cfg(test)]
#[path = "chain_tests.rs"]
pub(crate) mod chain_tests;
#[cfg(test)]
#[path = "signature_tests.rs"]
mod signature_tests;

/// Maximum certificate chain length from leaf TSA signer to root CA
/// (inclusive).
const MAX_CHAIN_DEPTH: usize = 8;

/// Maximum number of candidate issuer verifications attempted across a single
/// [`verify_certificate_chain`] invocation to bound backtracking work on cyclic
/// or duplicate certificate graphs.
const MAX_CHAIN_VERIFICATIONS: usize = 32;

/// Minimum accepted RSA public key modulus length in bits (256 bytes), per
/// NIST SP 800-57 Part 1 Rev. 5
/// (<https://csrc.nist.gov/pubs/sp/800/57/pt1/r5/final>).
const MIN_RSA_MODULUS_BITS: usize = 2048;

/// Structured error returned when validating X.509 certificates, signatures,
/// and certificate chains.
#[derive(thiserror::Error, Debug, PartialEq, Eq)]
pub(crate) enum X509Error {
    #[error("decoding ASN.1 DER: {0}")]
    Der(x509_cert::der::Error),

    #[error("empty trusted root certificate list")]
    EmptyTrustedRoots,

    #[error("unsupported X.509 certificate version, expected v3")]
    UnsupportedCertificateVersion,

    #[error("unrecognized critical extension {0} in certificate")]
    UnhandledCriticalExtension(ObjectIdentifier),

    #[error("unsupported digest algorithm {0}")]
    UnsupportedDigestAlgorithm(ObjectIdentifier),

    #[error("invalid parameters for digest algorithm {0}, expected absent or NULL")]
    InvalidDigestAlgorithmParameters(ObjectIdentifier),

    #[error("unsupported signature algorithm {0}")]
    UnsupportedSignatureAlgorithm(ObjectIdentifier),

    #[error("invalid parameters for signature algorithm {0}, expected absent or NULL")]
    InvalidSignatureAlgorithmParameters(ObjectIdentifier),

    #[error("invalid cryptographic signature: {0}")]
    SignatureVerification(String),

    #[error("certificate is not valid at validation time")]
    CertificateValidityPeriod,

    #[error("certificate KeyUsage does not permit any of {0:?}")]
    MissingKeyUsage(FlagSet<KeyUsages>),

    #[error("certificate ExtendedKeyUsage does not permit {0}")]
    MissingExtendedKeyUsage(ObjectIdentifier),

    #[error("issuer certificate missing BasicConstraints with cA=true")]
    MissingCaBasicConstraints,

    #[error("issuer certificate pathLenConstraint exceeded")]
    PathLenConstraintExceeded,

    #[error("no valid certificate chain from leaf certificate to a trusted root")]
    UntrustedCertificateChain,
}

// `#[from]` cannot be used on `X509Error::Der` because `#[from]` implies
// `#[source]`, which requires `core::error::Error`, and `x509-cert` (`der` 0.7)
// only implements `Error` for `der::Error` when its `std` feature is enabled.
impl From<x509_cert::der::Error> for X509Error {
    fn from(err: x509_cert::der::Error) -> Self {
        Self::Der(err)
    }
}

pub(crate) fn has_absent_or_null_params(alg: &AlgorithmIdentifierOwned) -> bool {
    alg.parameters.as_ref().is_none_or(|params| params.is_null())
}

/// Supported hash algorithms for RFC 3161 digests.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DigestAlgorithm {
    Sha256,
    Sha384,
    Sha512,
}

impl DigestAlgorithm {
    /// Parses and validates a SHA-2 `AlgorithmIdentifier` per RFC 5754 Section
    /// 2 (<https://www.rfc-editor.org/rfc/rfc5754#section-2>), accepting only
    /// absent or ASN.1 `NULL` parameters.
    pub(crate) fn from_algorithm(alg: &AlgorithmIdentifierOwned) -> Result<Self, X509Error> {
        let digest_alg = match alg.oid {
            ID_SHA_256 => Self::Sha256,
            ID_SHA_384 => Self::Sha384,
            ID_SHA_512 => Self::Sha512,
            oid => return Err(X509Error::UnsupportedDigestAlgorithm(oid)),
        };
        if !has_absent_or_null_params(alg) {
            return Err(X509Error::InvalidDigestAlgorithmParameters(alg.oid));
        }
        Ok(digest_alg)
    }

    pub(crate) fn digest(self, data: &[u8]) -> Digest {
        match self {
            Self::Sha256 => Digest::Sha256(Sha256::from_contents(data)),
            Self::Sha384 => Digest::Sha384(Sha384::from_contents(data)),
            Self::Sha512 => Digest::Sha512(Sha512::from_contents(data)),
        }
    }
}

/// Supported signature algorithms for RFC 3161 CMS `SignerInfo` and X.509
/// certificates.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SignatureAlgorithm {
    RsaPkcs1v15(DigestAlgorithm),
    Ecdsa(DigestAlgorithm),
}

impl SignatureAlgorithm {
    /// Parses and validates an X.509 signature `AlgorithmIdentifier` per:
    /// - RFC 3279 (<https://www.rfc-editor.org/rfc/rfc3279>)
    /// - RFC 4055 Section 5 (<https://www.rfc-editor.org/rfc/rfc4055#section-5>)
    /// - RFC 5758 Section 3.2 (<https://www.rfc-editor.org/rfc/rfc5758#section-3.2>)
    pub(crate) fn from_x509_algorithm(
        sig_alg: &AlgorithmIdentifierOwned,
    ) -> Result<Self, X509Error> {
        match sig_alg.oid {
            SHA_256_WITH_RSA_ENCRYPTION => Self::rsa_from_params(DigestAlgorithm::Sha256, sig_alg),
            SHA_384_WITH_RSA_ENCRYPTION => Self::rsa_from_params(DigestAlgorithm::Sha384, sig_alg),
            SHA_512_WITH_RSA_ENCRYPTION => Self::rsa_from_params(DigestAlgorithm::Sha512, sig_alg),
            ECDSA_WITH_SHA_256 => Self::ecdsa_from_x509_params(DigestAlgorithm::Sha256, sig_alg),
            ECDSA_WITH_SHA_384 => Self::ecdsa_from_x509_params(DigestAlgorithm::Sha384, sig_alg),
            ECDSA_WITH_SHA_512 => Self::ecdsa_from_x509_params(DigestAlgorithm::Sha512, sig_alg),
            oid => Err(X509Error::UnsupportedSignatureAlgorithm(oid)),
        }
    }

    pub(crate) fn digest_algorithm(self) -> DigestAlgorithm {
        match self {
            Self::RsaPkcs1v15(digest_alg) | Self::Ecdsa(digest_alg) => digest_alg,
        }
    }

    pub(crate) fn rsa_from_params(
        digest_alg: DigestAlgorithm,
        sig_alg: &AlgorithmIdentifierOwned,
    ) -> Result<Self, X509Error> {
        if !has_absent_or_null_params(sig_alg) {
            return Err(X509Error::InvalidSignatureAlgorithmParameters(sig_alg.oid));
        }
        Ok(Self::RsaPkcs1v15(digest_alg))
    }

    fn ecdsa_from_x509_params(
        digest_alg: DigestAlgorithm,
        sig_alg: &AlgorithmIdentifierOwned,
    ) -> Result<Self, X509Error> {
        if sig_alg.parameters.is_some() {
            return Err(X509Error::InvalidSignatureAlgorithmParameters(sig_alg.oid));
        }
        Ok(Self::Ecdsa(digest_alg))
    }
}

/// Verifies a signature over `message` against an X.509
/// `SubjectPublicKeyInfoOwned` for RSA PKCS#1 v1.5 (SHA-256/384/512) and ECDSA
/// P-256 (SHA-256/384/512) per:
/// - RFC 3279 (<https://www.rfc-editor.org/rfc/rfc3279>)
/// - RFC 4055 (<https://www.rfc-editor.org/rfc/rfc4055>)
/// - RFC 5758 (<https://www.rfc-editor.org/rfc/rfc5758>)
pub(crate) fn verify_spki_signature(
    spki: &SubjectPublicKeyInfoOwned,
    sig_alg: SignatureAlgorithm,
    message: &[u8],
    signature_bytes: &[u8],
) -> Result<(), X509Error> {
    let spki_ref = spki.owned_to_ref();

    match sig_alg {
        SignatureAlgorithm::RsaPkcs1v15(digest_alg) => {
            if spki.algorithm.oid != RSA_ENCRYPTION {
                return Err(X509Error::SignatureVerification(
                    "expected rsaEncryption SPKI algorithm".to_string(),
                ));
            }
            let rsa_key = RsaPublicKey::try_from(spki_ref)
                .map_err(|e| X509Error::SignatureVerification(format!("{e}")))?;
            if rsa_key.n().bits() < MIN_RSA_MODULUS_BITS {
                return Err(X509Error::SignatureVerification(format!(
                    "RSA modulus too small: {} bits, minimum is {MIN_RSA_MODULUS_BITS}",
                    rsa_key.n().bits()
                )));
            }
            let digest = digest_alg.digest(message);
            let verify_res = match digest_alg {
                DigestAlgorithm::Sha256 => rsa_key.verify(
                    Pkcs1v15Sign::new::<sha2::Sha256>(),
                    digest.as_ref(),
                    signature_bytes,
                ),
                DigestAlgorithm::Sha384 => rsa_key.verify(
                    Pkcs1v15Sign::new::<sha2::Sha384>(),
                    digest.as_ref(),
                    signature_bytes,
                ),
                DigestAlgorithm::Sha512 => rsa_key.verify(
                    Pkcs1v15Sign::new::<sha2::Sha512>(),
                    digest.as_ref(),
                    signature_bytes,
                ),
            };
            verify_res.map_err(|e| X509Error::SignatureVerification(format!("{e}")))
        }
        SignatureAlgorithm::Ecdsa(digest_alg) => {
            if spki.algorithm.oid != ID_EC_PUBLIC_KEY {
                return Err(X509Error::SignatureVerification(
                    "expected id-ecPublicKey SPKI algorithm".to_string(),
                ));
            }
            let curve_oid = spki
                .algorithm
                .parameters
                .as_ref()
                .ok_or_else(|| {
                    X509Error::SignatureVerification("missing EC curve parameters".to_string())
                })?
                .decode_as::<ObjectIdentifier>()
                .map_err(|e| X509Error::SignatureVerification(format!("{e}")))?;
            // Note: P-384 (`secp384r1`) is intentionally omitted for now to
            // avoid adding a `p384` crate dependency to `pes`.
            match curve_oid {
                SECP_256_R_1 => {
                    let vk = p256::ecdsa::VerifyingKey::try_from(spki_ref)
                        .map_err(|e| X509Error::SignatureVerification(format!("{e}")))?;
                    let sig = p256::ecdsa::Signature::from_der(signature_bytes)
                        .map_err(|e| X509Error::SignatureVerification(format!("{e}")))?;
                    // `ecdsa::VerifyingKey::verify_prehash` converts `digest`
                    // to a field element via `ecdsa::hazmat::bits2field` per
                    // RFC 6979 Section 2.3.2 (<https://www.rfc-editor.org/rfc/rfc6979#section-2.3.2>), truncating
                    // digests wider than the curve's field (e.g. SHA-384 or
                    // SHA-512 with P-256).
                    let digest = digest_alg.digest(message);
                    vk.verify_prehash(digest.as_ref(), &sig)
                        .map_err(|e| X509Error::SignatureVerification(format!("{e}")))
                }
                _ => Err(X509Error::SignatureVerification(format!(
                    "unsupported EC curve {curve_oid}"
                ))),
            }
        }
    }
}

/// Verifies that `subject` was cryptographically signed by `issuer`'s public
/// key per RFC 5280 Section 4.1.1.2
/// (<https://www.rfc-editor.org/rfc/rfc5280#section-4.1.1.2>).
fn verify_certificate_signature(
    subject: &Certificate,
    issuer: &Certificate,
) -> Result<(), X509Error> {
    if subject.tbs_certificate.signature != subject.signature_algorithm {
        return Err(X509Error::SignatureVerification(
            "certificate tbsCertificate.signature does not match signatureAlgorithm".to_string(),
        ));
    }
    let sig_alg = SignatureAlgorithm::from_x509_algorithm(&subject.signature_algorithm)?;
    let signature_bytes = subject.signature.as_bytes().ok_or_else(|| {
        X509Error::SignatureVerification(
            "certificate signature BIT STRING has non-zero unused bits".to_string(),
        )
    })?;
    let tbs_der = subject.tbs_certificate.to_der()?;
    verify_spki_signature(
        &issuer.tbs_certificate.subject_public_key_info,
        sig_alg,
        &tbs_der,
        signature_bytes,
    )
}

/// Verifies that `cert` is an X.509 v3 certificate without duplicate extension
/// OIDs or unrecognized critical extensions per:
/// - RFC 5280 Section 4.1.2.1 (<https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.1>)
/// - RFC 5280 Section 4.2 (<https://www.rfc-editor.org/rfc/rfc5280#section-4.2>)
pub(crate) fn verify_v3_and_critical_extensions(
    cert: &Certificate,
    allowed_critical_oids: &[ObjectIdentifier],
) -> Result<(), X509Error> {
    if cert.tbs_certificate.version != Version::V3 {
        return Err(X509Error::UnsupportedCertificateVersion);
    }
    if let Some(ref extensions) = cert.tbs_certificate.extensions {
        for (i, ext) in extensions.iter().enumerate() {
            if extensions[..i].iter().any(|prev| prev.extn_id == ext.extn_id) {
                return Err(X509Error::Der(der::ErrorKind::Failed.into()));
            }
            if ext.critical && !allowed_critical_oids.contains(&ext.extn_id) {
                return Err(X509Error::UnhandledCriticalExtension(ext.extn_id));
            }
        }
    }
    Ok(())
}

/// Validates the X.509 certificate chain from `signer_cert` up to a trust
/// anchor in `tsa_root_certs` at `validation_time` per:
/// - RFC 3161 Section 2.3 (<https://www.rfc-editor.org/rfc/rfc3161#section-2.3>)
/// - RFC 5280 Section 6.1 (<https://www.rfc-editor.org/rfc/rfc5280#section-6.1>)
///
/// Uses depth-first search with backtracking bounded by both
/// [`MAX_CHAIN_DEPTH`] and [`MAX_CHAIN_VERIFICATIONS`] so that tokens bundling
/// cross-signed or multiple candidate intermediate certificates resolve a valid
/// path when one exists without risking exponential path-building blowup.
pub(crate) fn verify_certificate_chain(
    signer_cert: &Certificate,
    token_certs: &[Certificate],
    tsa_root_certs: &[Certificate],
    validation_time: Instant,
) -> Result<(), X509Error> {
    if tsa_root_certs.is_empty() {
        return Err(X509Error::EmptyTrustedRoots);
    }
    verify_cert_validity_contains(signer_cert, validation_time)?;
    if tsa_root_certs.contains(signer_cert) {
        return Ok(());
    }

    let mut visited: Vec<&Certificate> = Vec::with_capacity(MAX_CHAIN_DEPTH - 1);
    visited.push(signer_cert);
    let mut remaining_verifications = MAX_CHAIN_VERIFICATIONS;
    verify_certificate_chain_recursive(
        signer_cert,
        token_certs,
        tsa_root_certs,
        validation_time,
        0,
        &mut visited,
        &mut remaining_verifications,
    )
}

fn record_direct_err(slot: &mut Option<X509Error>, err: X509Error) {
    if slot.is_none() || !matches!(err, X509Error::SignatureVerification(_)) {
        *slot = Some(err);
    }
}

fn record_branch_err(slot: &mut Option<X509Error>, err: X509Error) {
    if slot.is_none() || !matches!(err, X509Error::UntrustedCertificateChain) {
        *slot = Some(err);
    }
}

fn verify_certificate_chain_recursive<'a>(
    current_cert: &'a Certificate,
    token_certs: &'a [Certificate],
    tsa_root_certs: &'a [Certificate],
    validation_time: Instant,
    non_self_issued_intermediates: usize,
    visited: &mut Vec<&'a Certificate>,
    remaining_verifications: &mut usize,
) -> Result<(), X509Error> {
    // 1. Check if current_cert was directly issued and signed by a trusted root
    //    anchor in tsa_root_certs.
    let mut root_err: Option<X509Error> = None;
    for root in tsa_root_certs {
        if root.tbs_certificate.subject != current_cert.tbs_certificate.issuer {
            continue;
        }
        if *remaining_verifications == 0 {
            break;
        }
        *remaining_verifications -= 1;
        match verify_issuer(current_cert, root, validation_time, non_self_issued_intermediates) {
            Ok(()) => return Ok(()),
            Err(err) => record_direct_err(&mut root_err, err),
        }
    }

    // Adding another intermediate requires at least `visited.len() + 2`
    // certificates (`visited` + `candidate` + `root`), which would exceed
    // `MAX_CHAIN_DEPTH`.
    if visited.len() >= MAX_CHAIN_DEPTH - 1 {
        return Err(root_err.unwrap_or(X509Error::UntrustedCertificateChain));
    }

    // 2. Otherwise, try candidate intermediate issuers in token_certs with
    //    bounded backtracking.
    let mut verified_branch_err: Option<X509Error> = None;
    let mut candidate_err: Option<X509Error> = None;
    for candidate in token_certs {
        if *remaining_verifications == 0 {
            break;
        }
        if visited.contains(&candidate) || tsa_root_certs.contains(candidate) {
            continue;
        }
        if candidate.tbs_certificate.subject != current_cert.tbs_certificate.issuer {
            continue;
        }
        *remaining_verifications -= 1;
        match verify_issuer(current_cert, candidate, validation_time, non_self_issued_intermediates)
        {
            Ok(()) => {
                let next_intermediates =
                    if candidate.tbs_certificate.subject != candidate.tbs_certificate.issuer {
                        non_self_issued_intermediates + 1
                    } else {
                        non_self_issued_intermediates
                    };
                visited.push(candidate);
                match verify_certificate_chain_recursive(
                    candidate,
                    token_certs,
                    tsa_root_certs,
                    validation_time,
                    next_intermediates,
                    visited,
                    remaining_verifications,
                ) {
                    Ok(()) => return Ok(()),
                    Err(err) => {
                        visited.pop();
                        record_branch_err(&mut verified_branch_err, err);
                    }
                }
            }
            Err(err) => record_direct_err(&mut candidate_err, err),
        }
    }

    let err = match (verified_branch_err, root_err) {
        (Some(branch_err), _) if !matches!(branch_err, X509Error::UntrustedCertificateChain) => {
            branch_err
        }
        (_, Some(r_err)) if !matches!(r_err, X509Error::SignatureVerification(_)) => r_err,
        (Some(branch_err), _) => branch_err,
        (None, Some(r_err)) => r_err,
        (None, None) => candidate_err.unwrap_or(X509Error::UntrustedCertificateChain),
    };
    Err(err)
}

/// Verifies that `issuer` signed `subject`, is valid at `validation_time`, and
/// satisfies CA constraints for `intermediates_below`.
fn verify_issuer(
    subject: &Certificate,
    issuer: &Certificate,
    validation_time: Instant,
    intermediates_below: usize,
) -> Result<(), X509Error> {
    verify_certificate_signature(subject, issuer)?;
    verify_cert_validity_contains(issuer, validation_time)?;
    verify_ca_constraints(issuer, intermediates_below)
}

/// Verifies that `cert`'s validity period (`not_before..=not_after`) contains
/// `instant` per RFC 5280 Section 4.1.2.5
/// (<https://www.rfc-editor.org/rfc/rfc5280#section-4.1.2.5>).
pub(crate) fn verify_cert_validity_contains(
    cert: &Certificate,
    instant: Instant,
) -> Result<(), X509Error> {
    let validity = &cert.tbs_certificate.validity;
    let not_before =
        Instant::from_unix_nanos(validity.not_before.to_unix_duration().as_nanos() as i128);
    let not_after =
        Instant::from_unix_nanos(validity.not_after.to_unix_duration().as_nanos() as i128);

    if instant < not_before || instant > not_after {
        return Err(X509Error::CertificateValidityPeriod);
    }
    Ok(())
}

/// Verifies version and CA extensions (`BasicConstraints`, `KeyUsage`,
/// `ExtendedKeyUsage`, and critical extensions) on a CA certificate per:
/// - RFC 5280 Section 4.2 (<https://www.rfc-editor.org/rfc/rfc5280#section-4.2>)
/// - RFC 5280 Section 4.2.1.3 (<https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.3>)
/// - RFC 5280 Section 4.2.1.9 (<https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.9>)
/// - RFC 5280 Section 4.2.1.12 (<https://www.rfc-editor.org/rfc/rfc5280#section-4.2.1.12>)
/// - RFC 5280 Section 6.1.4(k)-(o) (<https://www.rfc-editor.org/rfc/rfc5280#section-6.1.4>)
fn verify_ca_constraints(
    ca_cert: &Certificate,
    intermediates_below: usize,
) -> Result<(), X509Error> {
    verify_v3_and_critical_extensions(
        ca_cert,
        &[ID_CE_BASIC_CONSTRAINTS, ID_CE_KEY_USAGE, ID_CE_EXT_KEY_USAGE],
    )?;

    let Some((_critical, basic_constraints)) = ca_cert.tbs_certificate.get::<BasicConstraints>()?
    else {
        return Err(X509Error::MissingCaBasicConstraints);
    };

    if !basic_constraints.ca {
        return Err(X509Error::MissingCaBasicConstraints);
    }
    if let Some(max_len) = basic_constraints.path_len_constraint
        && intermediates_below > usize::from(max_len)
    {
        return Err(X509Error::PathLenConstraintExceeded);
    }

    if let Some((_critical, key_usage)) = ca_cert.tbs_certificate.get::<KeyUsage>()?
        && !key_usage.key_cert_sign()
    {
        return Err(X509Error::MissingKeyUsage(KeyUsages::KeyCertSign.into()));
    }

    if let Some((_critical, ExtendedKeyUsage(oids))) =
        ca_cert.tbs_certificate.get::<ExtendedKeyUsage>()?
        && !oids.contains(&ID_KP_TIME_STAMPING)
        && !oids.contains(&ANY_EXTENDED_KEY_USAGE)
    {
        return Err(X509Error::MissingExtendedKeyUsage(ID_KP_TIME_STAMPING));
    }

    Ok(())
}
