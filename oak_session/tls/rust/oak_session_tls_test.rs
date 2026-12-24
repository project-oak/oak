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

// Included directly (rather than the reverse) so this file can stay a
// plain `rust_test(srcs = [...])` target: the library's own source is
// spliced in here, giving these tests white-box access to its private
// items without requiring a `crate = ":oak_session_tls"` attribute
// (which rules_rust does not allow combined with `srcs`).
include!("oak_session_tls.rs");

use tokio::sync::Mutex;

fn load_test_cert(path: &str) -> CertificateDer<'static> {
    utils::load_cert_der(std::io::BufReader::new(
        std::fs::File::open(path).expect("failed to open cert file"),
    ))
}

fn load_test_key(path: &str) -> PrivateKeyDer<'static> {
    utils::load_key_der(std::io::BufReader::new(
        std::fs::File::open(path).expect("failed to open key file"),
    ))
}

#[tokio::test]
async fn test_handshake() -> Result<(), Box<dyn std::error::Error>> {
    let pair = TestSessionPair::create(None);
    let mut server = AsyncServer::spawn(pair.server_ctx);

    let mut client = do_handshake(&mut server, &pair.client_ctx).await;

    let msg = b"hello world";
    let encrypted = client.encrypt(msg)?;
    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    let msg2 = b"hello back";
    let encrypted2 = server.encrypt(msg2).await.unwrap();

    let decrypted2 =
        read_until_plaintext(&mut client, &mut server.from_server_tls_rx, encrypted2).await?;
    assert_eq!(decrypted2, msg2);

    Ok(())
}

async fn read_until_plaintext(
    client: &mut OakSessionTls,
    rx: &mut tokio::sync::mpsc::UnboundedReceiver<Vec<u8>>,
    initial_frame: Vec<u8>,
) -> Result<Vec<u8>, SessionError> {
    let mut all_plaintext = Vec::new();
    let mut current_frame = initial_frame;
    loop {
        let plaintext = client.decrypt(&current_frame)?;
        all_plaintext.extend(plaintext);
        if !all_plaintext.is_empty() {
            return Ok(all_plaintext);
        }
        current_frame = rx.recv().await.expect("channel closed");
    }
}

#[tokio::test]
async fn test_mtls_handshake() -> Result<(), Box<dyn std::error::Error>> {
    let client_cert = load_test_cert("oak_session/tls/testing/test_client.pem");
    let client_key = load_test_key("oak_session/tls/testing/test_client.key");

    let pair = TestSessionPair::create(Some(TlsIdentity {
        key_der: client_key,
        certs: vec![client_cert],
    }));
    let mut server = AsyncServer::spawn(pair.server_ctx);

    let mut client_session = do_handshake(&mut server, &pair.client_ctx).await;

    let msg = b"mtls test";
    let encrypted = client_session.encrypt(msg)?;
    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    Ok(())
}

#[tokio::test]
async fn test_large_data_transfer() -> Result<(), Box<dyn std::error::Error>> {
    let pair = TestSessionPair::create(None);
    let mut server = AsyncServer::spawn(pair.server_ctx);

    let mut client = do_handshake(&mut server, &pair.client_ctx).await;

    // Larger than one TLS record
    let msg = vec![0x42u8; 100 * 1024]; // 100 KB
    let encrypted = client.encrypt(&msg)?;
    assert!(!encrypted.is_empty());

    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    Ok(())
}

#[tokio::test]
async fn test_decrypt_invalid() -> Result<(), Box<dyn std::error::Error>> {
    let pair = TestSessionPair::create(None);
    let mut server = AsyncServer::spawn(pair.server_ctx);

    let mut client = do_handshake(&mut server, &pair.client_ctx).await;

    let msg = b"hello";
    let encrypted = client.encrypt(msg)?;

    // Add extra garbage data to the end of the encrypted buffer.
    let mut malformed = encrypted.clone();
    malformed.extend_from_slice(b"garbage");

    let res = server.decrypt(malformed).await;

    // rustls will return a Tls error when it tries to parse the garbage.
    assert!(res.is_err());

    Ok(())
}

#[tokio::test]
async fn test_default_client_config_handshake_fails() -> Result<(), Box<dyn std::error::Error>> {
    let server_cert = load_test_cert("oak_session/tls/testing/test_server.pem");
    let server_key = load_test_key("oak_session/tls/testing/test_server.key");

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            server_key.clone_key(),
            vec![server_cert.clone()],
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Default client config (no trust anchor or custom verifier).
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: None,
        tls_identity_provider: None,
        custom_cert_verifier: None,
        expected_server_name: None,
    })?;

    let mut server = AsyncServer::spawn(server_ctx);

    let rx = Arc::new(Mutex::new(&mut server.from_server_tls_rx));
    let result = client_ctx
        .new_initialized_session(
            |frame| {
                let tx = server.to_server_tls_tx.clone();
                async move { tx.send(frame).map_err(|_| std::io::Error::other("send failed")) }
            },
            {
                let rx = rx.clone();
                move || {
                    let rx = rx.clone();
                    async move { Ok(rx.lock().await.recv().await) }
                }
            },
        )
        .await;

    // Handshake should fail.
    assert!(result.is_err());

    Ok(())
}

#[tokio::test]
async fn test_certificate_rotation_works() -> Result<(), Box<dyn std::error::Error>> {
    let ca_cert = load_test_cert("oak_session/tls/testing/test_ca.pem");
    let server_cert = load_test_cert("oak_session/tls/testing/test_server.pem");
    let server_key = load_test_key("oak_session/tls/testing/test_server.key");

    let untrusted_cert = load_test_cert("oak_session/tls/testing/test_untrusted.pem");
    let untrusted_key = load_test_key("oak_session/tls/testing/test_untrusted.key");

    let current_identity = Arc::new(std::sync::Mutex::new(TlsIdentity {
        key_der: server_key,
        certs: vec![server_cert],
    }));

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: Box::new({
            let current = current_identity.clone();
            move || {
                let id = current.lock().unwrap();
                Ok(TlsIdentity { key_der: id.key_der.clone_key(), certs: id.certs.clone() })
            }
        }),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })
    .expect("failed to create server context");

    let client_ctx1 = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(
            ca_cert.clone(),
        )),
        tls_identity_provider: None,
        custom_cert_verifier: None,
        expected_server_name: None,
    })
    .expect("failed to create client context");

    // First session: should succeed with the trusted cert
    {
        let mut server1 = server_ctx.new_session()?;
        let mut client1 = client_ctx1.new_session()?;

        let frame = client1.get_tls_frame()?;
        let _ = server1.put_tls_frame(&frame)?;
        let frame = server1.get_tls_frame()?;
        let result = client1.put_tls_frame(&frame);

        assert!(result.is_ok(), "Client should accept the trusted certificate");
    }

    // Rotate certificate to untrusted one
    {
        let mut id = current_identity.lock().unwrap();
        id.key_der = untrusted_key;
        id.certs = vec![untrusted_cert];
    }

    let client_ctx2 = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(ca_cert)),
        tls_identity_provider: None,
        custom_cert_verifier: None,
        expected_server_name: None,
    })
    .expect("failed to create second client context");

    // Second session: should fail during handshake
    {
        let mut server2 = server_ctx.new_session()?;
        let mut client2 = client_ctx2.new_session()?;

        let frame = client2.get_tls_frame()?;
        let _ = server2.put_tls_frame(&frame)?;
        let frame = server2.get_tls_frame()?;

        // Client rejects the untrusted certificate emitted by the server's
        // rotated session
        let result = client2.put_tls_frame(&frame);
        assert!(result.is_err(), "Client should reject the untrusted certificate");
    }

    Ok(())
}

#[derive(Debug)]
struct MockVerifier {
    fail: bool,
    expect_inner_fail: Option<bool>,
}

impl CustomCertVerifier for MockVerifier {
    fn verify(
        &self,
        _end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        verify_result: Result<(), &rustls::Error>,
    ) -> Result<(), String> {
        if let Some(expect_fail) = self.expect_inner_fail
            && expect_fail != verify_result.is_err()
        {
            return Err(format!(
                "Expected inner fail: {}, got: {}",
                expect_fail,
                verify_result.is_err()
            ));
        }
        if self.fail {
            return Err("Mock validation failed".to_string());
        }
        Ok(())
    }
}

#[tokio::test]
async fn test_custom_verifier_success() -> Result<(), Box<dyn std::error::Error>> {
    let pair = TestSessionPair::create_with_verifier(
        None,
        Some(Box::new(MockVerifier { fail: false, expect_inner_fail: Some(false) })),
    );
    let mut server = AsyncServer::spawn(pair.server_ctx);

    let mut client = do_handshake(&mut server, &pair.client_ctx).await;

    let msg = b"success test";
    let encrypted = client.encrypt(msg)?;
    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    Ok(())
}

#[tokio::test]
async fn test_custom_verifier_failure() -> Result<(), Box<dyn std::error::Error>> {
    let pair = TestSessionPair::create_with_verifier(
        None,
        Some(Box::new(MockVerifier { fail: true, expect_inner_fail: Some(false) })),
    );
    let ctx = pair.server_ctx;
    let mut server = AsyncServer::spawn(ctx);

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        tokio::task::block_in_place(|| {
            tokio::runtime::Handle::current().block_on(async {
                do_handshake(&mut server, &pair.client_ctx).await;
            })
        });
    }));

    // The handshake should panic because do_handshake uses `.expect("client
    // handshake failed")`. We expect it to fail if our mock verifier works.
    assert!(result.is_err(), "Handshake should have failed due to custom verifier");

    Ok(())
}

#[tokio::test]
async fn test_custom_verifier_invalid_cert() -> Result<(), Box<dyn std::error::Error>> {
    let untrusted_cert = load_test_cert("oak_session/tls/testing/test_untrusted.pem");
    let server_cert = load_test_cert("oak_session/tls/testing/test_server.pem");
    let server_key = load_test_key("oak_session/tls/testing/test_server.key");

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            server_key.clone_key(),
            vec![server_cert.clone()],
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Client trusts untrusted_cert (so server_cert is invalid to it)
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(
            untrusted_cert,
        )),
        tls_identity_provider: None,
        custom_cert_verifier: Some(Box::new(MockVerifier {
            fail: true,
            expect_inner_fail: Some(true),
        })),
        expected_server_name: None,
    })?;

    let mut server = AsyncServer::spawn(server_ctx);

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        tokio::task::block_in_place(|| {
            tokio::runtime::Handle::current().block_on(async {
                do_handshake(&mut server, &client_ctx).await;
            })
        });
    }));

    // Should fail because standard validation rejects the certificate.
    assert!(result.is_err(), "Handshake should have failed due to standard validation");

    Ok(())
}

#[tokio::test]
async fn test_custom_verifier_invalid_self_signed_succeeds_with_custom_ok()
-> Result<(), Box<dyn std::error::Error>> {
    let ca_cert = load_test_cert("oak_session/tls/testing/test_ca.pem");
    let untrusted_cert = load_test_cert("oak_session/tls/testing/test_untrusted.pem");
    let untrusted_key = load_test_key("oak_session/tls/testing/test_untrusted.key");

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            untrusted_key.clone_key(),
            vec![untrusted_cert.clone()],
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Client trusts CA, so server's untrusted self-signed is rejected by
    // standard PKI. But custom verifier returns OK.
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(ca_cert)),
        tls_identity_provider: None,
        custom_cert_verifier: Some(Box::new(MockVerifier {
            fail: false,
            expect_inner_fail: Some(true),
        })),
        expected_server_name: None,
    })?;

    let mut server = AsyncServer::spawn(server_ctx);

    let mut client = do_handshake(&mut server, &client_ctx).await;

    let msg = b"success test";
    let encrypted = client.encrypt(msg)?;
    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    Ok(())
}

#[tokio::test]
async fn test_custom_verifier_invalid_self_signed_fails_with_custom_error()
-> Result<(), Box<dyn std::error::Error>> {
    let ca_cert = load_test_cert("oak_session/tls/testing/test_ca.pem");
    let untrusted_cert = load_test_cert("oak_session/tls/testing/test_untrusted.pem");
    let untrusted_key = load_test_key("oak_session/tls/testing/test_untrusted.key");

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            untrusted_key.clone_key(),
            vec![untrusted_cert.clone()],
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Client trusts CA, so server's untrusted self-signed is rejected.
    // Custom verifier also fails.
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(ca_cert)),
        tls_identity_provider: None,
        custom_cert_verifier: Some(Box::new(MockVerifier {
            fail: true,
            expect_inner_fail: Some(true),
        })),
        expected_server_name: None,
    })?;

    let mut server = AsyncServer::spawn(server_ctx);

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        tokio::task::block_in_place(|| {
            tokio::runtime::Handle::current().block_on(async {
                do_handshake(&mut server, &client_ctx).await;
            })
        });
    }));

    assert!(result.is_err(), "Handshake should have failed due to custom verifier");

    Ok(())
}

#[tokio::test]
async fn test_custom_server_name_match() -> Result<(), Box<dyn std::error::Error>> {
    let custom_name = "my-service.example.com";

    // Server generates a self-signed cert with the custom SAN.
    let server_provider = utils::create_self_signed_for(custom_name)?;
    let server_identity = server_provider.get_identity()?;

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            server_identity.key_der.clone_key(),
            server_identity.certs.clone(),
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Client uses a custom verifier to accept the self-signed cert, plus the
    // matching expected_server_name for SAN verification.
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: None,
        tls_identity_provider: None,
        custom_cert_verifier: Some(Box::new(MockVerifier { fail: false, expect_inner_fail: None })),
        expected_server_name: Some(custom_name.to_string()),
    })?;

    let mut server = AsyncServer::spawn(server_ctx);
    let mut client = do_handshake(&mut server, &client_ctx).await;

    let msg = b"custom SAN test";
    let encrypted = client.encrypt(msg)?;
    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    Ok(())
}

#[tokio::test]
async fn test_custom_server_name_mismatch_fails() -> Result<(), Box<dyn std::error::Error>> {
    // Server cert has SAN "oak-session-tls" (default).
    let server_provider = utils::create_self_signed()?;
    let server_identity = server_provider.get_identity()?;

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            server_identity.key_der.clone_key(),
            server_identity.certs.clone(),
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Client expects a different server name → SAN mismatch.
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: None,
        tls_identity_provider: None,
        // Even if custom verifier returns ok, the SAN mismatch in the inner
        // verifier should surface.
        custom_cert_verifier: Some(Box::new(MockVerifier { fail: true, expect_inner_fail: None })),
        expected_server_name: Some("wrong-name.example.com".to_string()),
    })?;

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut server = AsyncServer::spawn(server_ctx);
        tokio::task::block_in_place(|| {
            tokio::runtime::Handle::current().block_on(async {
                do_handshake(&mut server, &client_ctx).await;
            })
        });
    }));

    assert!(result.is_err(), "Handshake should have failed due to SAN mismatch");

    Ok(())
}

#[tokio::test]
async fn test_custom_server_name_mismatch_fails_even_when_custom_ok()
-> Result<(), Box<dyn std::error::Error>> {
    // Server cert has SAN "oak-session-tls" (default).
    let server_provider = utils::create_self_signed()?;
    let server_identity = server_provider.get_identity()?;

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            server_identity.key_der.clone_key(),
            server_identity.certs.clone(),
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })?;

    // Client expects a different server name → SAN mismatch.
    // Even if custom verifier returns Ok(()), SAN mismatch must surface and
    // fail.
    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: None,
        tls_identity_provider: None,
        custom_cert_verifier: Some(Box::new(MockVerifier { fail: false, expect_inner_fail: None })),
        expected_server_name: Some("wrong-name.example.com".to_string()),
    })?;

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut server = AsyncServer::spawn(server_ctx);
        tokio::task::block_in_place(|| {
            tokio::runtime::Handle::current().block_on(async {
                do_handshake(&mut server, &client_ctx).await;
            })
        });
    }));

    assert!(
        result.is_err(),
        "Handshake should have failed due to SAN mismatch even when custom verifier returns OK"
    );

    Ok(())
}

#[test]
fn test_create_self_signed_for_custom_name() {
    let custom_name = "my-custom-service.example.com";
    let provider =
        utils::create_self_signed_for(custom_name).expect("create_self_signed_for failed");
    let identity = provider.get_identity().expect("get_identity failed");
    assert!(!identity.certs[0].is_empty());

    // The custom name should appear in the DER-encoded certificate.
    let cert_bytes = identity.certs[0].as_ref();
    let name_bytes = custom_name.as_bytes();
    assert!(
        cert_bytes.windows(name_bytes.len()).any(|w| w == name_bytes),
        "custom server name not found in certificate SAN"
    );
}

struct TestSessionPair {
    pub server_ctx: OakSessionTlsServerContext,
    pub client_ctx: OakSessionTlsClientContext,
}

impl TestSessionPair {
    fn create(client_identity: Option<TlsIdentity>) -> Self {
        Self::create_with_verifier(client_identity, None)
    }

    fn create_with_verifier(
        client_identity: Option<TlsIdentity>,
        custom_cert_verifier: Option<Box<dyn CustomCertVerifier>>,
    ) -> Self {
        let ca_cert = load_test_cert("oak_session/tls/testing/test_ca.pem");
        let server_cert = load_test_cert("oak_session/tls/testing/test_server.pem");
        let server_key = load_test_key("oak_session/tls/testing/test_server.key");

        let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
            tls_identity_provider: utils::create_static_cert_identity_provider(
                server_key.clone_key(),
                vec![server_cert.clone()],
            ),
            client_trust_anchor_provider: client_identity
                .as_ref()
                .map(|_| utils::create_static_trust_anchor_provider(ca_cert.clone())),
            custom_cert_verifier: None,
        })
        .expect("failed to create server context");

        let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
            server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(ca_cert)),
            tls_identity_provider: client_identity
                .map(|id| utils::create_static_cert_identity_provider(id.key_der, id.certs)),
            custom_cert_verifier,
            expected_server_name: None,
        })
        .expect("failed to create client context");

        Self { server_ctx, client_ctx }
    }
}

/// A helper struct that runs an `OakSessionTls` server in a background task for
/// testing.
///
/// It uses two sets of channels:
/// 1. The "network pipe" channels (`to_server_tls_tx`, `from_server_tls_rx`)
///    which carry encrypted TLS frames. These mimic the actual communication
///    channel.
/// 2. The "control" channels (`to_server_enc_tx`, `from_server_plaintext_rx`)
///    which allow the test to interact with the server's plaintext side (e.g.,
///    asking it to encrypt data or receiving decrypted data).
struct AsyncServer {
    /// Channel for sending TLS-encrypted data to the server (mimicking network
    /// input).
    pub to_server_tls_tx: tokio::sync::mpsc::UnboundedSender<Vec<u8>>,
    /// Channel for receiving TLS-encrypted data from the server (mimicking
    /// network output).
    pub from_server_tls_rx: tokio::sync::mpsc::UnboundedReceiver<Vec<u8>>,
    /// Channel for receiving decrypted plaintext or errors from the server.
    pub from_server_plaintext_rx: tokio::sync::mpsc::UnboundedReceiver<Result<Vec<u8>, String>>,
    /// Channel for sending plaintext to the server to be encrypted.
    pub to_server_enc_tx: tokio::sync::mpsc::UnboundedSender<Vec<u8>>,
}

impl AsyncServer {
    fn spawn(ctx: OakSessionTlsServerContext) -> Self {
        let (to_server_tls_tx, mut to_server_tls_rx) =
            tokio::sync::mpsc::unbounded_channel::<Vec<u8>>();
        let (from_server_tls_tx, from_server_tls_rx) =
            tokio::sync::mpsc::unbounded_channel::<Vec<u8>>();
        let (from_server_plaintext_tx, from_server_plaintext_rx) =
            tokio::sync::mpsc::unbounded_channel::<Result<Vec<u8>, String>>();
        let (to_server_enc_tx, mut to_server_enc_rx) =
            tokio::sync::mpsc::unbounded_channel::<Vec<u8>>();

        tokio::spawn(async move {
            let (mut server, initial_data) = {
                let rx = Arc::new(Mutex::new(&mut to_server_tls_rx));
                ctx.new_initialized_session(
                    |frame| {
                        let tx = from_server_tls_tx.clone();
                        async move {
                            tx.send(frame)
                                .map_err(|_| std::io::Error::other("send failed"))
                        }
                    },
                    {
                        let rx = rx.clone();
                        move || {
                            let rx = rx.clone();
                            async move { Ok(rx.lock().await.recv().await) }
                        }
                    },
                )
                .await
                .expect("server handshake failed")
            };

            if !initial_data.is_empty() {
                from_server_plaintext_tx
                    .send(Ok(initial_data))
                    .expect("failed to send initial data");
            }

            loop {
                tokio::select! {
                    Some(plaintext) = to_server_enc_rx.recv() => {
                        match server.encrypt(&plaintext) {
                            Ok(encrypted) => {
                                from_server_tls_tx.send(encrypted).expect("failed to send TLS frame");
                            }
                            Err(e) => {
                                from_server_plaintext_tx.send(Err(format!("{:?}", e))).expect("failed to send error");
                            }
                        }
                    }
                    Some(frame) = to_server_tls_rx.recv() => {
                        match server.decrypt(&frame) {
                            Ok(decrypted) => {
                                if !decrypted.is_empty() {
                                    from_server_plaintext_tx.send(Ok(decrypted)).expect("failed to send decrypted plaintext");
                                }
                            }
                            Err(e) => {
                                from_server_plaintext_tx.send(Err(format!("{:?}", e))).expect("failed to send error");
                            }
                        }
                    }
                }
            }
        });

        Self { to_server_tls_tx, from_server_tls_rx, from_server_plaintext_rx, to_server_enc_tx }
    }

    async fn decrypt(&mut self, frame: Vec<u8>) -> Result<Vec<u8>, String> {
        self.to_server_tls_tx.send(frame).expect("failed to send TLS frame");
        self.from_server_plaintext_rx.recv().await.expect("failed to receive plaintext")
    }

    async fn encrypt(&mut self, plaintext: &[u8]) -> Result<Vec<u8>, String> {
        self.to_server_enc_tx.send(plaintext.to_vec()).expect("failed to send plaintext");
        self.from_server_tls_rx.recv().await.ok_or("server closed".to_string())
    }
}

async fn do_handshake(
    server: &mut AsyncServer,
    client_ctx: &OakSessionTlsClientContext,
) -> OakSessionTls {
    let rx = Arc::new(Mutex::new(&mut server.from_server_tls_rx));
    let (session, initial_data) = client_ctx
        .new_initialized_session(
            |frame| {
                let tx = server.to_server_tls_tx.clone();
                async move { tx.send(frame).map_err(|_| std::io::Error::other("send failed")) }
            },
            {
                let rx = rx.clone();
                move || {
                    let rx = rx.clone();
                    async move { Ok(rx.lock().await.recv().await) }
                }
            },
        )
        .await
        .expect("client handshake failed");

    if !initial_data.is_empty() {
        println!("Client: Received {} bytes of initial data during handshake", initial_data.len());
    }
    session
}

#[test]
fn test_create_self_signed_no_extensions() {
    let provider = utils::create_self_signed().expect("create_self_signed failed");
    let identity = provider.get_identity().expect("get_identity failed");
    assert!(!identity.certs[0].is_empty());
}

#[test]
fn test_create_self_signed_with_extensions() {
    let ext = rcgen::CustomExtension::from_oid_content(
        &[1, 2, 3, 4, 5, 6, 7, 8, 9],
        b"test-attestation-data".to_vec(),
    );
    let provider = utils::create_self_signed_with_extensions(vec![ext])
        .expect("create_self_signed_with_extensions failed");
    let identity = provider.get_identity().expect("get_identity failed");
    assert!(!identity.certs[0].is_empty());

    // The extension OID 1.2.3.4.5.6.7.8.9 should appear in the BER encoding:
    // 2a.03.04.05.06.07.08.09
    // (first two arcs 1.2 merge into 0x2a, rest are single-byte).
    let cert_bytes = identity.certs[0].as_ref();
    let oid_bytes: &[u8] = &[0x2a, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09];
    assert!(
        cert_bytes.windows(oid_bytes.len()).any(|w| w == oid_bytes),
        "extension OID not found in certificate DER"
    );
}

#[test]
fn test_create_self_signed_with_multiple_extensions() {
    let ext1 = rcgen::CustomExtension::from_oid_content(&[1, 2, 3, 4, 5, 100], b"first".to_vec());
    let ext2 =
        rcgen::CustomExtension::from_oid_content(&[1, 2, 3, 4, 5, 200, 1], b"second".to_vec());
    let provider = utils::create_self_signed_with_extensions(vec![ext1, ext2])
        .expect("create_self_signed_with_extensions failed");
    let identity = provider.get_identity().expect("get_identity failed");
    assert!(!identity.certs[0].is_empty());
}

#[tokio::test]
async fn test_handshake_with_cert_chain() -> Result<(), Box<dyn std::error::Error>> {
    let ca_cert = load_test_cert("oak_session/tls/testing/test_ca.pem");
    let server_cert = load_test_cert("oak_session/tls/testing/test_server.pem");
    let server_key = load_test_key("oak_session/tls/testing/test_server.key");

    let server_ctx = OakSessionTlsServerContext::create(ServerContextConfig {
        tls_identity_provider: utils::create_static_cert_identity_provider(
            server_key.clone_key(),
            vec![server_cert.clone(), ca_cert.clone()],
        ),
        client_trust_anchor_provider: None,
        custom_cert_verifier: None,
    })
    .expect("failed to create server context");

    let client_ctx = OakSessionTlsClientContext::create(ClientContextConfig {
        server_trust_anchor_provider: Some(utils::create_static_trust_anchor_provider(ca_cert)),
        tls_identity_provider: None,
        custom_cert_verifier: None,
        expected_server_name: None,
    })
    .expect("failed to create client context");

    let mut server = AsyncServer::spawn(server_ctx);
    let mut client = do_handshake(&mut server, &client_ctx).await;

    let msg = b"handshake with cert chain test";
    let encrypted = client.encrypt(msg)?;
    let decrypted = server.decrypt(encrypted).await.unwrap();
    assert_eq!(decrypted, msg);

    Ok(())
}

#[cfg(test)]
mod critical_cert_verification_tests {
    //! Regression tests for the certificate-validation bypass: a
    //! `CustomCertVerifier` returning `Ok` must never be able to override a
    //! critical standard-verification failure (hostname mismatch, expiry,
    //! not-yet-valid, or a bad chain signature), only trust-anchor-only
    //! failures such as `UnknownIssuer`. Each test here fails if the fix in
    //! `critical_verification_failure` (and its three call sites) is
    //! reverted.

    use super::*;

    #[derive(Debug)]
    struct MockInnerServerVerifier {
        result: Result<(), rustls::Error>,
    }

    impl ServerCertVerifier for MockInnerServerVerifier {
        fn verify_server_cert(
            &self,
            _end_entity: &CertificateDer<'_>,
            _intermediates: &[CertificateDer<'_>],
            _server_name: &ServerName<'_>,
            _ocsp_response: &[u8],
            _now: UnixTime,
        ) -> Result<ServerCertVerified, rustls::Error> {
            self.result.clone().map(|_| ServerCertVerified::assertion())
        }
        fn verify_tls12_signature(
            &self,
            _m: &[u8],
            _c: &CertificateDer<'_>,
            _d: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, rustls::Error> {
            Ok(HandshakeSignatureValid::assertion())
        }
        fn verify_tls13_signature(
            &self,
            _m: &[u8],
            _c: &CertificateDer<'_>,
            _d: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, rustls::Error> {
            Ok(HandshakeSignatureValid::assertion())
        }
        fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
            vec![SignatureScheme::ED25519]
        }
    }

    #[derive(Debug)]
    struct MockInnerClientVerifier {
        result: Result<(), rustls::Error>,
    }

    impl ClientCertVerifier for MockInnerClientVerifier {
        fn offer_client_auth(&self) -> bool {
            true
        }
        fn client_auth_mandatory(&self) -> bool {
            true
        }
        fn root_hint_subjects(&self) -> &[rustls::DistinguishedName] {
            &[]
        }
        fn verify_client_cert(
            &self,
            _end_entity: &CertificateDer<'_>,
            _intermediates: &[CertificateDer<'_>],
            _now: UnixTime,
        ) -> Result<ClientCertVerified, rustls::Error> {
            self.result.clone().map(|_| ClientCertVerified::assertion())
        }
        fn verify_tls12_signature(
            &self,
            _m: &[u8],
            _c: &CertificateDer<'_>,
            _d: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, rustls::Error> {
            Ok(HandshakeSignatureValid::assertion())
        }
        fn verify_tls13_signature(
            &self,
            _m: &[u8],
            _c: &CertificateDer<'_>,
            _d: &DigitallySignedStruct,
        ) -> Result<HandshakeSignatureValid, rustls::Error> {
            Ok(HandshakeSignatureValid::assertion())
        }
        fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
            vec![SignatureScheme::ED25519]
        }
    }

    fn dummy_cert() -> CertificateDer<'static> {
        CertificateDer::from(vec![0u8; 16])
    }

    fn dummy_server_name() -> ServerName<'static> {
        ServerName::try_from("example.com").unwrap()
    }

    fn delegating_server_verifier(
        result: Result<(), rustls::Error>,
        custom: Arc<dyn CustomCertVerifier>,
    ) -> DelegatingServerCertVerifier {
        DelegatingServerCertVerifier {
            inner: Arc::new(MockInnerServerVerifier { result }),
            custom,
        }
    }

    fn custom_only_server_verifier(
        result: Result<(), rustls::Error>,
        custom: Arc<dyn CustomCertVerifier>,
    ) -> CustomOnlyServerCertVerifier {
        CustomOnlyServerCertVerifier { inner: Arc::new(MockInnerServerVerifier { result }), custom }
    }

    fn delegating_client_verifier(
        result: Result<(), rustls::Error>,
        custom: Arc<dyn CustomCertVerifier>,
    ) -> DelegatingClientCertVerifier {
        DelegatingClientCertVerifier {
            inner: Arc::new(MockInnerClientVerifier { result }),
            custom,
        }
    }

    // --- DelegatingServerCertVerifier ---

    #[test]
    fn delegating_server_rejects_expired_even_when_custom_verifier_accepts() {
        let v = delegating_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::Expired)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err(), "an expired certificate must never be accepted by a custom verifier");
    }

    #[test]
    fn delegating_server_rejects_not_yet_valid_even_when_custom_verifier_accepts() {
        let v = delegating_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::NotValidYet)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err(), "a not-yet-valid certificate must never be accepted by a custom verifier");
    }

    #[test]
    fn delegating_server_rejects_bad_signature_even_when_custom_verifier_accepts() {
        let v = delegating_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::BadSignature)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err(), "a bad chain signature must never be accepted by a custom verifier");
    }

    #[test]
    fn delegating_server_rejects_hostname_mismatch_even_when_custom_verifier_accepts() {
        let v = delegating_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::NotValidForName)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err(), "a hostname mismatch must never be accepted by a custom verifier");
    }

    #[test]
    fn delegating_server_allows_unknown_issuer_override_when_custom_verifier_accepts() {
        let v = delegating_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_ok(), "UnknownIssuer is the documented, intended override case");
    }

    #[test]
    fn delegating_server_accepts_valid_certificate() {
        let v = delegating_server_verifier(Ok(()), Arc::new(MockVerifier { fail: false, expect_inner_fail: None }));
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_ok());
    }

    #[test]
    fn delegating_server_respects_custom_verifier_rejection_of_unknown_issuer() {
        let v = delegating_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer)),
            Arc::new(MockVerifier { fail: true, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err(), "a custom verifier's own rejection must still be respected");
    }

    // --- CustomOnlyServerCertVerifier ---

    #[test]
    fn custom_only_server_rejects_not_yet_valid_even_when_custom_verifier_accepts() {
        let v = custom_only_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::NotValidYet)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err(), "a not-yet-valid certificate must never be accepted, even with no trust anchor configured");
    }

    #[test]
    fn custom_only_server_allows_expired_override_when_custom_verifier_accepts() {
        // Unlike DelegatingServerCertVerifier, this verifier's `inner` is
        // always checked against an arbitrary, unrelated dummy root (see
        // build_verifier's (None, Some(custom)) arm) -- there is no real
        // trust anchor here by design. A direct Expired result from `inner`
        // (which in practice is masked by BadSignature from the dummy-root
        // mismatch -- see the real-certificate integration test below) must
        // remain overridable, since the custom verifier is the entire trust
        // decision for this verifier, not an override of a real one.
        let v = custom_only_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::Expired)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_ok());
    }

    #[test]
    fn custom_only_server_allows_bad_signature_override_when_custom_verifier_accepts() {
        // BadSignature is the routine, expected result here: it is what a
        // certificate signed by any key other than the arbitrary dummy root
        // (i.e. every real certificate presented to this verifier) produces,
        // confirmed empirically against real rustls-webpki verification --
        // see custom_only_server_accepts_real_valid_self_signed_certificate
        // below, which is the regression test for the bug this test guards:
        // an earlier version of this fix blocked BadSignature here too,
        // which broke every legitimate use of this verifier.
        let v = custom_only_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::BadSignature)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_ok());
    }

    #[test]
    fn custom_only_server_rejects_hostname_mismatch_even_when_custom_verifier_accepts() {
        let v = custom_only_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::NotValidForName)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_err());
    }

    #[test]
    fn custom_only_server_allows_unknown_issuer_override_when_custom_verifier_accepts() {
        // This is the expected steady state for CustomOnlyServerCertVerifier:
        // no trust anchor is configured, so UnknownIssuer is the routine
        // result the custom (e.g. attestation-based) verifier is meant to
        // override.
        let v = custom_only_server_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_server_cert(&dummy_cert(), &[], &dummy_server_name(), &[], UnixTime::now());
        assert!(r.is_ok());
    }

    // --- DelegatingClientCertVerifier (mTLS client-certificate path) ---

    #[test]
    fn delegating_client_rejects_expired_even_when_custom_verifier_accepts() {
        let v = delegating_client_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::Expired)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_client_cert(&dummy_cert(), &[], UnixTime::now());
        assert!(r.is_err(), "an expired client certificate must never be accepted by a custom verifier");
    }

    #[test]
    fn delegating_client_rejects_not_yet_valid_even_when_custom_verifier_accepts() {
        let v = delegating_client_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::NotValidYet)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_client_cert(&dummy_cert(), &[], UnixTime::now());
        assert!(r.is_err());
    }

    #[test]
    fn delegating_client_rejects_bad_signature_even_when_custom_verifier_accepts() {
        let v = delegating_client_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::BadSignature)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_client_cert(&dummy_cert(), &[], UnixTime::now());
        assert!(r.is_err(), "a bad chain signature on a client certificate must never be accepted by a custom verifier");
    }

    #[test]
    fn delegating_client_allows_unknown_issuer_override_when_custom_verifier_accepts() {
        let v = delegating_client_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer)),
            Arc::new(MockVerifier { fail: false, expect_inner_fail: None }),
        );
        let r = v.verify_client_cert(&dummy_cert(), &[], UnixTime::now());
        assert!(r.is_ok(), "UnknownIssuer is the documented, intended override case for mTLS too");
    }

    #[test]
    fn delegating_client_accepts_valid_certificate() {
        let v = delegating_client_verifier(Ok(()), Arc::new(MockVerifier { fail: false, expect_inner_fail: None }));
        let r = v.verify_client_cert(&dummy_cert(), &[], UnixTime::now());
        assert!(r.is_ok());
    }

    #[test]
    fn delegating_client_respects_custom_verifier_rejection_of_unknown_issuer() {
        let v = delegating_client_verifier(
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::UnknownIssuer)),
            Arc::new(MockVerifier { fail: true, expect_inner_fail: None }),
        );
        let r = v.verify_client_cert(&dummy_cert(), &[], UnixTime::now());
        assert!(r.is_err(), "a custom verifier's own rejection must still be respected for mTLS too");
    }

    // --- Real-certificate integration tests ---
    //
    // Everything above uses a mock `inner` verifier returning a fixed
    // result, which is precise for testing critical_verification_failure's
    // own logic but cannot catch a mismatch between what a mock returns and
    // what the *real* rustls-webpki verifier actually returns for a given
    // real certificate. This test exercises the real WebPkiServerVerifier,
    // built exactly as CustomOnlyServerCertVerifier's own build_verifier
    // constructs it (see the (None, Some(custom)) arm), against a genuinely
    // valid, non-expired, correctly-named self-signed certificate.
    //
    // This is the regression test for a real bug in an earlier version of
    // this fix: blocking BadSignature unconditionally broke every legitimate
    // use of CustomOnlyServerCertVerifier, because rustls-webpki reports
    // BadSignature -- not UnknownIssuer -- when a certificate's signature
    // doesn't match the arbitrary dummy root this verifier is built with,
    // which is true of every real certificate, valid or not.

    fn real_self_signed_cert(server_name: &str) -> CertificateDer<'static> {
        let params = rcgen::CertificateParams::new(vec![server_name.to_string()]).unwrap();
        let key_pair = rcgen::KeyPair::generate_for(&rcgen::PKCS_ECDSA_P256_SHA256).unwrap();
        let cert = params.self_signed(&key_pair).unwrap();
        CertificateDer::from(cert.der().to_vec())
    }

    #[test]
    fn custom_only_server_accepts_real_valid_self_signed_certificate() {
        // Mirrors build_verifier's (None, Some(custom)) arm exactly.
        let dummy_cert =
            rcgen::generate_simple_self_signed(vec!["dummy-root".to_string()]).unwrap();
        let dummy_cert_der = CertificateDer::from(dummy_cert.cert.der().to_vec());
        let mut root_store = RootCertStore::empty();
        root_store.add(dummy_cert_der).unwrap();
        let inner = WebPkiServerVerifier::builder(Arc::new(root_store)).build().unwrap();

        let v = CustomOnlyServerCertVerifier { inner, custom: Arc::new(MockVerifier { fail: false, expect_inner_fail: None }) };

        let real_cert = real_self_signed_cert("my-service.example.com");
        let server_name = ServerName::try_from("my-service.example.com").unwrap();

        let r = v.verify_server_cert(&real_cert, &[], &server_name, &[], UnixTime::now());
        assert!(
            r.is_ok(),
            "a genuinely valid self-signed certificate must be accepted via the custom \
             verifier, exactly as CustomOnlyServerCertVerifier is documented to support: {r:?}"
        );
    }

    #[test]
    fn custom_only_server_hostname_mismatch_is_indistinguishable_from_a_match() {
        // This documents a real, pre-existing structural property of this
        // verifier discovered while fixing the bypass above, not a claim
        // about correct behavior: rustls-webpki's path-building fails the
        // chain-signature check against the arbitrary dummy root before it
        // ever reaches hostname verification, for every real certificate --
        // matched name or not. So `inner`'s result is BadSignature either
        // way, and this verifier has no signal from `inner` alone to tell
        // the two cases apart; hostname verification here depends entirely
        // on what the application's own CustomCertVerifier chooses to check
        // (it is handed `end_entity` and can parse the SAN itself). This is
        // not something introduced or fixable by this patch -- it is a
        // property of using a dummy root at all -- and is called out
        // separately for the maintainer's awareness.
        let dummy_cert =
            rcgen::generate_simple_self_signed(vec!["dummy-root".to_string()]).unwrap();
        let dummy_cert_der = CertificateDer::from(dummy_cert.cert.der().to_vec());
        let mut root_store = RootCertStore::empty();
        root_store.add(dummy_cert_der).unwrap();
        let inner = WebPkiServerVerifier::builder(Arc::new(root_store)).build().unwrap();

        let real_cert = real_self_signed_cert("my-service.example.com");
        let wrong_name = ServerName::try_from("someone-else.example.com").unwrap();
        let right_name = ServerName::try_from("my-service.example.com").unwrap();

        let mismatch_result = inner.verify_server_cert(&real_cert, &[], &wrong_name, &[], UnixTime::now());
        let match_result = inner.verify_server_cert(&real_cert, &[], &right_name, &[], UnixTime::now());

        assert!(matches!(
            mismatch_result,
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::BadSignature))
        ));
        assert!(matches!(
            match_result,
            Err(rustls::Error::InvalidCertificate(rustls::CertificateError::BadSignature))
        ));
    }
}
