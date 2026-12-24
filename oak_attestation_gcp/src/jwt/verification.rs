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
//

use alloc::fmt;

use base64::{Engine, engine::general_purpose::STANDARD};
use jwt::{Token, Unverified, Verified, VerifyWithKey};
use oak_time::Instant;
use x509_cert::{
    Certificate,
    der::Decode,
    ext::pkix::{BasicConstraints, KeyUsage},
};
use x509_verify::VerifyingKey;

use crate::jwt::{Claims, Header, algorithm::CertificateAlgorithm};

#[derive(thiserror::Error, Debug)]
pub enum AttestationVerificationError {
    #[error("could not verify JWT: {0}")]
    JWTError(#[from] jwt::Error),
    #[error("could not decode x5c: {0}")]
    X5CDecodeError(#[from] serde_json::Error),
    #[error("could not verify certificate: {0}")]
    X509VerificationError(x509_verify::Error),
    #[error("could not decode base64: {0}")]
    X509Base64DecodeError(base64::DecodeError),
    #[error("could not decode DER: {0}")]
    X509DerDecodeError(x509_cert::der::Error),
    #[error("certificate validity not_before: {not_before} > {current_time}")]
    X509ValidityNotBefore { not_before: Instant, current_time: Instant },
    #[error("certificate validity not_after: {not_after} > {current_time}")]
    X509ValidityNotAfter { not_after: Instant, current_time: Instant },
    #[error("token validity nbf: {nbf} > {current_time}")]
    JWTValidityNotBefore { nbf: Instant, current_time: Instant },
    #[error("token validity exp: {exp} < {current_time}")]
    JWTValidityExpiration { exp: Instant, current_time: Instant },
    #[error("empty x509 certificate chain")]
    EmptyX509Chain,
    #[error("invalid audience: want {want}, got {got}")]
    InvalidAudience { want: String, got: String },
    #[error("invalid debug status: want {want}, got {got}")]
    InvalidDebugStatus { want: &'static str, got: String },
    #[error("invalid software name: want {want}, got {got}")]
    InvalidSoftwareName { want: &'static str, got: String },
    #[error("{want} is a required software attribute, but only got {got:?}")]
    MissingRequiredSupportAttribute { want: &'static str, got: Vec<String> },
    #[error("issuer certificate is not a CA certificate")]
    IssuerIsNotCa,
    #[error(
        "issuer certificate path length constraint {path_len} exceeded by {intermediates_below} certificates"
    )]
    PathLenConstraintExceeded { path_len: u8, intermediates_below: usize },
    #[error("issuer certificate key usage does not permit certificate signing")]
    IssuerCannotSignCertificates,
    #[error("unknown error: {0}")]
    UnknownError(&'static str),
}

// Convenience From implementations for errors that don't implement
// std::error::Error.

impl From<x509_verify::Error> for AttestationVerificationError {
    fn from(e: x509_verify::Error) -> AttestationVerificationError {
        AttestationVerificationError::X509VerificationError(e)
    }
}

impl From<x509_cert::der::Error> for AttestationVerificationError {
    fn from(e: x509_cert::der::Error) -> AttestationVerificationError {
        AttestationVerificationError::X509DerDecodeError(e)
    }
}

/// Verifies the JWT attestation token from Confidential Space using the
/// provided root certificate.
///
/// The token is verified by checking the signature and the x5c chain in the
/// token against the provided root certificate.
pub fn verify_attestation_token(
    token: Token<Header, Claims, Unverified>,
    root: &Certificate,
    current_time: &oak_time::Instant,
    expected_audience: String,
) -> Result<Token<Header, Claims, Verified>, AttestationVerificationError> {
    report_attestation_token(token, root, current_time, expected_audience).into_checked_token()
}

/// Contains the results of (as complete as possible) verification of a JWT.
pub struct AttestationTokenVerificationReport {
    // Whether or not the token's claims have been checked. This includes:
    // - that the token was produced using a production image: https://cloud.google.com/confidential-computing/confidential-space/docs/confidential-space-images#types_of_images
    // - that the token's audience is as expected
    pub has_required_claims: Result<(), AttestationVerificationError>,
    /// Whether or not the token is valid (with respect to a timestamp).
    pub validity: Result<(), AttestationVerificationError>,
    /// The result of verifying the token (with respect to its signature
    /// issuer).
    pub verification: Result<Token<Header, Claims, Verified>, AttestationVerificationError>,
    /// The result of verifying the token's signature issuer.
    pub issuer_report: Result<CertificateReport, AttestationVerificationError>,
}

impl fmt::Debug for AttestationTokenVerificationReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AttestationTokenVerificationReport")
            .field("validity", &self.validity)
            .field("issuer_report", &self.issuer_report)
            .finish_non_exhaustive()
    }
}

impl AttestationTokenVerificationReport {
    pub fn into_checked_token(
        self,
    ) -> Result<Token<Header, Claims, Verified>, AttestationVerificationError> {
        match self {
            AttestationTokenVerificationReport {
                has_required_claims: Ok(()),
                validity: Ok(()),
                verification: Ok(verified_token),
                issuer_report,
            } => {
                let mut current_report = issuer_report;
                loop {
                    match current_report? {
                        CertificateReport {
                            validity: Ok(()),
                            verification: Ok(()),
                            issuer_report,
                        } => match *issuer_report {
                            IssuerReport::Root => return Ok(verified_token),
                            IssuerReport::OtherCertificate(certificate_report) => {
                                current_report = certificate_report;
                            }
                        },
                        CertificateReport { validity, verification, issuer_report: _ } => {
                            // This matches any non-Ok cases.
                            validity?;
                            verification?;
                            return Err(AttestationVerificationError::UnknownError(
                                "CertificateReport verification failed",
                            ));
                        }
                    }
                }
            }
            AttestationTokenVerificationReport {
                has_required_claims,
                validity,
                verification,
                issuer_report: _,
            } => {
                // This matches any non-Ok cases.
                has_required_claims?;
                validity?;
                verification?;
                Err(AttestationVerificationError::UnknownError(
                    "AttestationTokenVerificationReport verification failed",
                ))
            }
        }
    }
}

#[derive(Debug)]
pub enum IssuerReport {
    /// The result of verifying an issuer which is itself another certificate
    /// in the certificate chain.
    OtherCertificate(Result<CertificateReport, AttestationVerificationError>),
    /// Indicates that the issuer is the root certificate (on which no
    /// verification is performed; because it is necessarily trusted).
    Root,
}

/// Contains the results of verifying a certificate in a certificate chain.
#[derive(Debug)]
pub struct CertificateReport {
    /// Whether or not the certificate is valid (with respect to a timestamp).
    pub validity: Result<(), AttestationVerificationError>,
    /// Whether or not the certificate was verified (using its issuer's
    /// signature).
    pub verification: Result<(), AttestationVerificationError>,
    /// The verification report for the remaining items in the certificate
    /// chain. Wrapped in a [Box] due to the recursive type hierarchy.
    pub issuer_report: Box<IssuerReport>,
}

/// Returns a full report on the success/failure status of verifying the JWT
/// attestation token from Confidential Space using the provided root
/// certificate.
pub fn report_attestation_token(
    token: Token<Header, Claims, Unverified>,
    root: &Certificate,
    current_time: &oak_time::Instant,
    expected_audience: String,
) -> AttestationTokenVerificationReport {
    // Construct a chain of certificate verification reports, going
    // through all certificates in the chain.
    // See https://cloud.google.com/confidential-computing/confidential-space/docs/reference/token-claims and https://datatracker.ietf.org/doc/html/rfc7515#section-4.1.6
    // for details of chain ordering. (TL; DR: the certificate used to sign the
    // token is the first in the chain, followed by the certificate used to sign
    // that certificate, and so on until the last certificate, which is signed
    // by the root.)
    let mut issuer = Box::new(root.clone());
    let mut issuer_report = None;
    // A certificate's index in the chain is also the number of certificates
    // that sit between its issuer and the end entity certificate which signed
    // the token, which is what the issuer's path length constraint bounds.
    for (index, base64_der) in token.header().x509_chain.iter().enumerate().rev() {
        issuer_report = Some(try {
            let certificate = Box::new(
                Certificate::from_der(
                    &STANDARD
                        .decode(base64_der)
                        .map_err(AttestationVerificationError::X509Base64DecodeError)?,
                )
                .map_err(AttestationVerificationError::X509DerDecodeError)?,
            );
            let validity = verify_certificate_validity(certificate.as_ref(), current_time);
            let verification = verify_certificate(issuer.as_ref(), certificate.as_ref(), index);
            issuer = certificate;
            CertificateReport {
                validity,
                verification,
                issuer_report: Box::new(match issuer_report {
                    Some(issuer_report) => IssuerReport::OtherCertificate(issuer_report),
                    None => IssuerReport::Root,
                }),
            }
        });
    }
    let issuer_report = issuer_report.unwrap_or(Err(AttestationVerificationError::EmptyX509Chain));

    AttestationTokenVerificationReport {
        has_required_claims: enforce_required_claims(token.claims(), expected_audience),
        validity: verify_token_validity(&token, current_time),
        verification: try {
            // See https://cloud.google.com/confidential-computing/confidential-vm/docs/token-claims#token_items:
            // "Confidential VM supports the RS256 algorithm".
            token
                .verify_with_key(
                    &CertificateAlgorithm::rs256(issuer.as_ref())
                        .map_err(AttestationVerificationError::X509VerificationError)?,
                )
                .map_err(AttestationVerificationError::JWTError)?
        },
        issuer_report,
    }
}

fn enforce_required_claims(
    claims: &Claims,
    expected_audience: String,
) -> Result<(), AttestationVerificationError> {
    if claims.audience != expected_audience {
        return Err(AttestationVerificationError::InvalidAudience {
            want: expected_audience,
            got: claims.audience.clone(),
        });
    }
    // See 'dbgstat' in
    // https://cloud.google.com/confidential-computing/confidential-space/docs/reference/token-claims#top-level_claims.
    if claims.debug_status != "disabled-since-boot" {
        return Err(AttestationVerificationError::InvalidDebugStatus {
            want: "disabled-since-boot",
            got: claims.debug_status.clone(),
        });
    }
    // See 'swname' in
    // https://cloud.google.com/confidential-computing/confidential-space/docs/reference/token-claims#top-level_claims.
    if claims.software_name != "CONFIDENTIAL_SPACE" {
        return Err(AttestationVerificationError::InvalidSoftwareName {
            want: "CONFIDENTIAL_SPACE",
            got: claims.software_name.clone(),
        });
    }
    // See 'support_attributes' in
    // https://cloud.google.com/confidential-computing/confidential-space/docs/reference/token-claims#submods-claims.
    if !claims.submods.confidential_space.support_attributes.iter().any(|s| s == "STABLE") {
        return Err(AttestationVerificationError::MissingRequiredSupportAttribute {
            want: "STABLE",
            got: claims.submods.confidential_space.support_attributes.clone(),
        });
    }
    Ok(())
}
/// Maximum acceptable clock skew leeway applied to certificate and token
/// validity checks.
const CLOCK_SKEW_LEEWAY: oak_time::Duration = oak_time::Duration::from_seconds(60);

fn verify_certificate_validity(
    certificate: &Certificate,
    current_time: &oak_time::Instant,
) -> Result<(), AttestationVerificationError> {
    // TODO: b/427595536 - Need to deduplicate the Validity protos, then
    // this can go away.
    let not_before_nanos =
        certificate.tbs_certificate.validity.not_before.to_unix_duration().as_nanos();
    let not_after_nanos =
        certificate.tbs_certificate.validity.not_after.to_unix_duration().as_nanos();
    let not_before = Instant::from_unix_nanos(
        i128::try_from(not_before_nanos).expect("failed to convert u128 to i128"),
    );
    let not_after = Instant::from_unix_nanos(
        i128::try_from(not_after_nanos).expect("failed to convert u128 to i128"),
    );

    if not_before > *current_time + CLOCK_SKEW_LEEWAY {
        Err(AttestationVerificationError::X509ValidityNotBefore {
            not_before,
            current_time: *current_time,
        })
    } else if *current_time > not_after + CLOCK_SKEW_LEEWAY {
        Err(AttestationVerificationError::X509ValidityNotAfter {
            not_after,
            current_time: *current_time,
        })
    } else {
        Ok(())
    }
}

fn verify_certificate(
    issuer: &Certificate,
    certificate: &Certificate,
    intermediates_below: usize,
) -> Result<(), AttestationVerificationError> {
    verify_issuer_constraints(issuer, intermediates_below)?;
    VerifyingKey::try_from(issuer)?.verify(certificate)?;
    Ok(())
}

/// Verifies that `issuer` is permitted to issue the next certificate in the
/// chain, per RFC 5280 Section 6.1.4
/// (<https://www.rfc-editor.org/rfc/rfc5280#section-6.1.4>): `basicConstraints`
/// must be present with `cA` set, `keyUsage` (when present) must permit
/// certificate signing, and `pathLenConstraint` must allow the
/// `intermediates_below` certificates that sit between `issuer` and the end
/// entity certificate which signed the token.
///
/// Self-issued certificates are exempt. The only position a self-issued
/// certificate can occupy is the trust anchor, because every other certificate
/// is verified against the key of the one above it, and the trust anchor is
/// trusted by configuration rather than through its own extensions.
fn verify_issuer_constraints(
    issuer: &Certificate,
    intermediates_below: usize,
) -> Result<(), AttestationVerificationError> {
    if issuer.tbs_certificate.subject == issuer.tbs_certificate.issuer {
        return Ok(());
    }

    let (_critical, basic_constraints) = issuer
        .tbs_certificate
        .get::<BasicConstraints>()?
        .ok_or(AttestationVerificationError::IssuerIsNotCa)?;
    if !basic_constraints.ca {
        return Err(AttestationVerificationError::IssuerIsNotCa);
    }
    if let Some(path_len) = basic_constraints.path_len_constraint
        && intermediates_below > path_len as usize
    {
        return Err(AttestationVerificationError::PathLenConstraintExceeded {
            path_len,
            intermediates_below,
        });
    }

    if let Some((_critical, key_usage)) = issuer.tbs_certificate.get::<KeyUsage>()?
        && !key_usage.key_cert_sign()
    {
        return Err(AttestationVerificationError::IssuerCannotSignCertificates);
    }

    Ok(())
}

fn verify_token_validity(
    token: &Token<Header, Claims, Unverified>,
    current_time: &oak_time::Instant,
) -> Result<(), AttestationVerificationError> {
    let claims = token.claims();

    if claims.not_before > *current_time + CLOCK_SKEW_LEEWAY {
        Err(AttestationVerificationError::JWTValidityNotBefore {
            nbf: claims.not_before,
            current_time: *current_time,
        })
    } else if *current_time > claims.not_after + CLOCK_SKEW_LEEWAY {
        Err(AttestationVerificationError::JWTValidityExpiration {
            exp: claims.not_after,
            current_time: *current_time,
        })
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::assert_matches;
    use std::fs;

    use googletest::prelude::*;
    use jwt::{Token, Unverified};
    use oak_file_utils::data_path;
    use oak_time::{Duration, Instant, make_instant};
    use x509_cert::{Certificate, der::DecodePem};

    use crate::{
        OAK_SESSION_NOISE_V1_AUDIENCE,
        jwt::{
            Claims, Header,
            verification::{
                AttestationTokenVerificationReport, AttestationVerificationError,
                CertificateReport, IssuerReport, report_attestation_token,
                verify_attestation_token,
            },
        },
    };

    // The time has been set inside the validity interval of the test token.
    fn current_time() -> Instant {
        make_instant!("2025-07-01T17:31:32Z")
    }

    #[test]
    fn validate_token_ok() -> Result<()> {
        let token_str = read_testdata("valid_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        verify_attestation_token(
            unverified_token,
            &root,
            &current_time(),
            OAK_SESSION_NOISE_V1_AUDIENCE.to_string(),
        )?;

        Ok(())
    }

    #[test]
    fn report_token_ok() -> Result<()> {
        let token_str = read_testdata("valid_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            report_attestation_token(unverified_token, &root, &current_time(), OAK_SESSION_NOISE_V1_AUDIENCE.to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Ok(()),
                validity: Ok(()),
                verification: Ok(_),
                issuer_report: Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    #[test]
    fn validate_token_invalid_signature() -> Result<()> {
        let token_str = read_testdata("invalid_signature_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            unsafe {
                verify_attestation_token(
                    unverified_token,
                    &root,
                    &current_time(),
                    OAK_SESSION_NOISE_V1_AUDIENCE.to_string(),
                )
                .unwrap_err_unchecked()
            },
            AttestationVerificationError::JWTError(jwt::Error::InvalidSignature)
        );

        Ok(())
    }

    #[test]
    fn report_token_invalid_signature() -> Result<()> {
        let token_str = read_testdata("invalid_signature_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            report_attestation_token(unverified_token, &root, &current_time(), OAK_SESSION_NOISE_V1_AUDIENCE.to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Ok(()),
                validity: Ok(()),
                verification: Err(AttestationVerificationError::JWTError(
                    jwt::Error::InvalidSignature
                )),
                issuer_report: Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    // The chain of this token is [forged signer, test signer], where the test
    // signer is the end entity certificate that normally signs tokens and is
    // therefore not a CA. Accepting it as an issuer would let anybody holding
    // an end entity key under the root mint their own signing certificate.
    #[test]
    fn validate_token_non_ca_issuer() -> Result<()> {
        let token_str = read_testdata("non_ca_issuer_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            unsafe {
                verify_attestation_token(
                    unverified_token,
                    &root,
                    &current_time(),
                    OAK_SESSION_NOISE_V1_AUDIENCE.to_string(),
                )
                .unwrap_err_unchecked()
            },
            AttestationVerificationError::IssuerIsNotCa
        );

        Ok(())
    }

    #[test]
    fn report_token_non_ca_issuer() -> Result<()> {
        let token_str = read_testdata("non_ca_issuer_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            report_attestation_token(unverified_token, &root, &current_time(), OAK_SESSION_NOISE_V1_AUDIENCE.to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Ok(()),
                validity: Ok(()),
                verification: Ok(_),
                issuer_report: Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Err(AttestationVerificationError::IssuerIsNotCa),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    #[test]
    fn validate_token_expired_token() -> Result<()> {
        let token_str = read_testdata("expired_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        let expired_time = current_time() + Duration::from_seconds(120);
        let result = verify_attestation_token(
            unverified_token,
            &root,
            &expired_time,
            OAK_SESSION_NOISE_V1_AUDIENCE.to_string(),
        );
        let err = unsafe { result.unwrap_err_unchecked() };
        assert_matches!(err, AttestationVerificationError::JWTValidityExpiration { .. });

        Ok(())
    }

    #[test]
    fn report_token_expired_token() -> Result<()> {
        let token_str = read_testdata("expired_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        let expired_time = current_time() + Duration::from_seconds(120);
        assert_matches!(
            report_attestation_token(unverified_token, &root, &expired_time, OAK_SESSION_NOISE_V1_AUDIENCE.to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Ok(()),
                validity: Err(AttestationVerificationError::JWTValidityExpiration { .. }),
                verification: Ok(_),
                issuer_report: Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    #[test]
    fn validate_token_expired_cert() -> Result<()> {
        let token_str = read_testdata("long_lived_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        // Advance the clock by about 2 years
        let expired_current_time = current_time() + Duration::from_seconds(2 * 365 * 24 * 3600);

        assert_matches!(
            unsafe {
                verify_attestation_token(
                    unverified_token,
                    &root,
                    &expired_current_time,
                    OAK_SESSION_NOISE_V1_AUDIENCE.to_string(),
                )
                .unwrap_err_unchecked()
            },
            AttestationVerificationError::X509ValidityNotAfter { .. }
        );

        Ok(())
    }

    #[test]
    fn report_token_expired_cert() -> Result<()> {
        let token_str = read_testdata("long_lived_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        // Advance the clock by about 2 years
        let expired_current_time = current_time() + Duration::from_seconds(2 * 365 * 24 * 3600);

        assert_matches!(
            report_attestation_token(unverified_token, &root, &expired_current_time, OAK_SESSION_NOISE_V1_AUDIENCE.to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Ok(()),
                validity: Ok(()),
                verification: Ok(_),
                issuer_report: Ok(CertificateReport {
                    validity: Err(AttestationVerificationError::X509ValidityNotAfter { .. }),
                    verification: Ok(()),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    #[test]
    fn validate_token_debug_token() -> Result<()> {
        let token_str = read_testdata("debug_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        let result = verify_attestation_token(
            unverified_token,
            &root,
            &current_time(),
            OAK_SESSION_NOISE_V1_AUDIENCE.to_string(),
        );
        let err = unsafe { result.unwrap_err_unchecked() };
        assert_matches!(err, AttestationVerificationError::InvalidDebugStatus { .. });

        Ok(())
    }

    #[test]
    fn report_token_debug_token() -> Result<()> {
        let token_str = read_testdata("debug_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            report_attestation_token(unverified_token, &root, &current_time(), OAK_SESSION_NOISE_V1_AUDIENCE.to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Err(AttestationVerificationError::InvalidDebugStatus { .. }),
                validity: Ok(()),
                verification: Ok(_),
                issuer_report: Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    #[test]
    fn validate_token_invalid_audience() -> Result<()> {
        let token_str = read_testdata("valid_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        let result = verify_attestation_token(
            unverified_token,
            &root,
            &current_time(),
            "different_audience".to_string(),
        );
        let err = unsafe { result.unwrap_err_unchecked() };
        assert_matches!(err, AttestationVerificationError::InvalidAudience { .. });

        Ok(())
    }

    #[test]
    fn report_token_invalid_audience() -> Result<()> {
        let token_str = read_testdata("valid_token.jwt");
        let root = Certificate::from_pem(read_testdata("root_ca_cert.pem"))
            .expect("Failed to parse root certificate");

        let unverified_token: Token<Header, Claims, Unverified> =
            Token::parse_unverified(&token_str)?;

        assert_matches!(
            report_attestation_token(unverified_token, &root, &current_time(), "different_audience".to_string()),
            AttestationTokenVerificationReport {
                has_required_claims: Err(AttestationVerificationError::InvalidAudience { .. }),
                validity: Ok(()),
                verification: Ok(_),
                issuer_report: Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    ref issuer_report,
                })
            } if matches!(
                issuer_report.as_ref(),
                IssuerReport::OtherCertificate(Ok(CertificateReport {
                    validity: Ok(()),
                    verification: Ok(()),
                    issuer_report,
                })) if matches!(issuer_report.as_ref(), IssuerReport::Root)
            )
        );

        Ok(())
    }

    fn read_testdata(file: &str) -> String {
        fs::read_to_string(data_path(format!("oak_attestation_gcp/testdata/{file}"))).unwrap()
    }
}
