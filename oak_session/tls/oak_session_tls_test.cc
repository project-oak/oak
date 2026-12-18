/*
 * Copyright 2025 The Project Oak Authors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */
#include "oak_session/tls/oak_session_tls.h"

#include <queue>
#include <thread>

#include "absl/status/status_matchers.h"
#include "absl/status/statusor.h"
#include "absl/strings/string_view.h"
#include "absl/synchronization/mutex.h"
#include "gtest/gtest.h"
#include "oak_session/tls/util.h"
#include "openssl/base.h"
#include "openssl/ssl.h"

namespace oak::session::tls {
namespace {

using ::absl_testing::IsOk;
using ::absl_testing::StatusIs;
using ::testing::Eq;
using ::testing::HasSubstr;

constexpr char kTestServerKeyPath[] = "oak_session/tls/testing/test_server.key";
constexpr char kTestServerCertPath[] =
    "oak_session/tls/testing/test_server.pem";
constexpr char kTestClientKeyPath[] = "oak_session/tls/testing/test_client.key";
constexpr char kTestClientCertPath[] =
    "oak_session/tls/testing/test_client.pem";
constexpr char kTestCaCertPath[] = "oak_session/tls/testing/test_ca.pem";

// Forward declarations for test helpers (definitions at bottom of file).

// Performs the TLS handshake using the manual OakSessionTlsInitializer API
// until the client is ready. Used for testing the low-level handshake flow.
void HandshakeToClientReady(OakSessionTlsInitializer& server_initializer,
                            OakSessionTlsInitializer& client_initializer);

// Completes the server handshake by sending initial application data from
// the client. The server receives this data bundled with the final handshake.
void CompleteServerHandshakeWithData(
    OakSessionTlsInitializer& server_initializer, OakSessionTls& client_session,
    absl::string_view initial_data);

// Encrypts a message with the sender, decrypts with the receiver, and verifies
// the decrypted message matches the original.
void SendReceiveAndVerifyMessage(OakSessionTls& sender, OakSessionTls& receiver,
                                 absl::string_view message);

// Creates test data of the specified size with predictable content.
std::string CreateTestData(size_t size);

// Result of RunHandshake containing both client and server initialized
// sessions.
struct HandshakeResult {
  absl::StatusOr<InitializedSession> client;
  absl::StatusOr<InitializedSession> server;
};

// Runs NewInitializedSession for both client and server concurrently using
// thread-safe queues for communication. Returns both initialized sessions.
HandshakeResult RunHandshake(OakSessionTlsContext& client_ctx,
                             OakSessionTlsContext& server_ctx);

TEST(OakSessionTlsTest, ManualHandshake) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  // Manual handshake using OakSessionTlsInitializer
  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  HandshakeToClientReady(**server_initializer, **client_initializer);

  // The client should be ready to send data now.
  auto client_result = (*client_initializer)->GetOpenSession();
  ASSERT_THAT(client_result, IsOk());

  std::string client_message = "hello server";
  CompleteServerHandshakeWithData(**server_initializer, *client_result->session,
                                  client_message);

  auto server_result = (*server_initializer)->GetOpenSession();
  ASSERT_THAT(server_result, IsOk());
  // The initial application data is now in the InitializedSession struct.
  ASSERT_THAT(server_result->initial_data, Eq(client_message));

  // Send data from server to client.
  std::string server_message = "hello client";
  SendReceiveAndVerifyMessage(/*sender=*/*server_result->session,
                              /*receiver=*/*client_result->session,
                              server_message);

  // Send one more client message (non-initial)
  std::string client_message2 = "hello again client";
  SendReceiveAndVerifyMessage(/*sender=*/*client_result->session,
                              /*receiver=*/*server_result->session,
                              client_message2);
}

// Verify that PQC key exchange (X25519MLKEM768) is negotiated.
TEST(OakSessionTlsTest, PqcKeyExchangeNegotiated) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());

  // Verify that X25519MLKEM768 (hybrid PQC) was negotiated.
  // SSL_GROUP_X25519_MLKEM768 = 0x11ec (4588)
  uint16_t client_group = result.client->session->GetNegotiatedGroup();
  uint16_t server_group = result.server->session->GetNegotiatedGroup();

  EXPECT_EQ(client_group, SSL_GROUP_X25519_MLKEM768)
      << "Expected PQC key exchange (X25519MLKEM768), got group ID: "
      << client_group;
  EXPECT_EQ(server_group, SSL_GROUP_X25519_MLKEM768)
      << "Expected PQC key exchange (X25519MLKEM768), got group ID: "
      << server_group;
}

constexpr char kTestUntrustedKeyPath[] =
    "oak_session/tls/testing/test_untrusted.key";
constexpr char kTestUntrustedCertPath[] =
    "oak_session/tls/testing/test_untrusted.pem";

// Verify that a server certificate not signed by the trusted CA is rejected.
TEST(OakSessionTlsTest, UntrustedCertificateRejected) {
  // Server uses a self-signed certificate NOT in the client's trust anchor.

  auto server_provider =
      util::CreateFromFiles(kTestUntrustedKeyPath, kTestUntrustedCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Client trusts only the test CA, not the untrusted self-signed cert.
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  // Client sends ClientHello
  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT(client_hello, IsOk());

  // Server processes ClientHello
  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());

  // Server sends ServerHello + Certificate (untrusted)
  auto server_hello = (*server_initializer)->GetTLSFrame();
  ASSERT_THAT(server_hello, IsOk());

  // Client should reject the untrusted certificate
  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition,
                               HasSubstr("self signed certificate")));
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition,
                               HasSubstr("SSL_ERROR_SSL")));
}

TEST(OakSessionTlsTest, DefaultClientConfigHandshakeFails) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Default client config (no trust anchor or custom verifier).
  ClientContextConfig client_config;
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  // Client sends ClientHello
  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT(client_hello, IsOk());

  // Server processes ClientHello
  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());

  // Server sends ServerHello + Certificate
  auto server_hello = (*server_initializer)->GetTLSFrame();
  ASSERT_THAT(server_hello, IsOk());

  // Client should fail to handshake/process the server hello because
  // certificate verification is required but not configured (or fails default
  // verification).
  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition,
                               HasSubstr("SSL_ERROR_SSL")));
}

TEST(OakSessionTlsTest, CustomCertVerifierSuccess) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  bool custom_verifier_called = false;
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
      .custom_cert_verifier =
          [&](const std::vector<std::string>& chain, int err) {
            custom_verifier_called = true;
            EXPECT_GT(chain.size(), 0);
            EXPECT_EQ(err, X509_V_OK);
            return absl::OkStatus();
          },
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());
  EXPECT_TRUE(custom_verifier_called);
}

TEST(OakSessionTlsTest, CustomCertVerifierFailure) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  bool custom_verifier_called = false;
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
      .custom_cert_verifier =
          [&](const std::vector<std::string>& chain, int err) {
            custom_verifier_called = true;
            EXPECT_EQ(err, X509_V_OK);
            return absl::FailedPreconditionError("Custom logic rejected cert");
          },
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT(client_hello, IsOk());

  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());

  auto server_hello = (*server_initializer)->GetTLSFrame();
  ASSERT_THAT(server_hello, IsOk());

  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition));
  EXPECT_TRUE(custom_verifier_called);
}

TEST(OakSessionTlsTest, CustomCertVerifier_InvalidCertFails) {
  // Server uses a valid cert signed by test_ca.
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  bool custom_verifier_called = false;
  // Client trusts ONLY test_untrusted (acting as a different CA).
  // Therefore, the server's cert acts as an invalid cert.
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestUntrustedCertPath)),
      .custom_cert_verifier =
          [&](const std::vector<std::string>& chain, int err) {
            custom_verifier_called = true;
            EXPECT_NE(err, X509_V_OK);
            // We want this test to FAIL, so we don't override.
            return absl::FailedPreconditionError("Not overriding");
          },
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  auto client_initializer = (*client_ctx)->NewSession();
  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());
  auto server_hello = (*server_initializer)->GetTLSFrame();

  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition));
  // Custom verifier SHOULD be called now.
  EXPECT_TRUE(custom_verifier_called);
}

TEST(OakSessionTlsTest,
     CustomCertVerifier_InvalidSelfSignedCertSucceedsWithCustomOk) {
  // Server uses an untrusted self-signed certificate.
  auto server_provider =
      util::CreateFromFiles(kTestUntrustedKeyPath, kTestUntrustedCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  bool custom_verifier_called = false;
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
      .custom_cert_verifier =
          [&](const std::vector<std::string>& chain, int err) {
            custom_verifier_called = true;
            EXPECT_EQ(err, X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT);
            return absl::OkStatus();
          },
      .expected_server_name = "untrusted.example.com",
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  auto client_initializer = (*client_ctx)->NewSession();
  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());
  auto server_hello = (*server_initializer)->GetTLSFrame();

  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, IsOk());
  EXPECT_TRUE(custom_verifier_called);
}

TEST(OakSessionTlsTest,
     CustomCertVerifier_InvalidSelfSignedCertFailsWithCustomError) {
  // Server uses an untrusted self-signed certificate.
  auto server_provider =
      util::CreateFromFiles(kTestUntrustedKeyPath, kTestUntrustedCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  bool custom_verifier_called = false;
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
      .custom_cert_verifier =
          [&](const std::vector<std::string>& chain, int err) {
            custom_verifier_called = true;
            EXPECT_EQ(err, X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT);
            return absl::FailedPreconditionError("Custom logic rejected cert");
          },
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  auto client_initializer = (*client_ctx)->NewSession();
  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());
  auto server_hello = (*server_initializer)->GetTLSFrame();

  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition));
  EXPECT_TRUE(custom_verifier_called);
}

// Verify that the ServerContext can successfully rotate its certificate between
// sessions.
TEST(OakSessionTlsTest, CertificateRotationWorks) {
  auto server_key = util::LoadPrivateKeyFromFile(kTestServerKeyPath);
  ASSERT_THAT(server_key, IsOk());
  auto server_cert = util::LoadCertificateFromFile(kTestServerCertPath);
  ASSERT_THAT(server_cert, IsOk());

  auto untrusted_key = util::LoadPrivateKeyFromFile(kTestUntrustedKeyPath);
  ASSERT_THAT(untrusted_key, IsOk());
  auto untrusted_cert = util::LoadCertificateFromFile(kTestUntrustedCertPath);
  ASSERT_THAT(untrusted_cert, IsOk());

  class RotatingIdentityProvider : public TlsIdentityProvider {
   public:
    TlsIdentity current_identity;
    absl::StatusOr<TlsIdentity> GetIdentity() override {
      return current_identity;
    }
  };

  auto provider = std::make_unique<RotatingIdentityProvider>();
  auto* provider_ptr = provider.get();
  provider_ptr->current_identity = TlsIdentity{
      .key_asn1 = *server_key,
      .cert_chain = {*server_cert},
  };

  ServerContextConfig server_config{
      .tls_identity_provider = std::move(provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // First client session (should succeed because server uses the trusted cert).
  ClientContextConfig client_config1{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx1 = OakSessionTlsContext::Create(std::move(client_config1));
  ASSERT_THAT(client_ctx1, IsOk());

  auto server_initializer1 = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer1, IsOk());
  auto client_initializer1 = (*client_ctx1)->NewSession();
  ASSERT_THAT(client_initializer1, IsOk());

  HandshakeToClientReady(**server_initializer1, **client_initializer1);
  auto client_result1 = (*client_initializer1)->GetOpenSession();
  EXPECT_THAT(client_result1, IsOk());

  // Second client session (server rotates cert to untrusted).
  provider_ptr->current_identity = TlsIdentity{
      .key_asn1 = *untrusted_key,
      .cert_chain = {*untrusted_cert},
  };

  ClientContextConfig client_config2{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx2 = OakSessionTlsContext::Create(std::move(client_config2));
  ASSERT_THAT(client_ctx2, IsOk());

  auto server_initializer2 = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer2, IsOk());
  auto client_initializer2 = (*client_ctx2)->NewSession();
  ASSERT_THAT(client_initializer2, IsOk());

  // Client sends ClientHello
  auto client_hello = (*client_initializer2)->GetTLSFrame();
  ASSERT_THAT(client_hello, IsOk());

  // Server processes ClientHello
  ASSERT_THAT((*server_initializer2)->PutTLSFrame(*client_hello), IsOk());

  // Server sends ServerHello + Certificate (untrusted now)
  auto server_hello = (*server_initializer2)->GetTLSFrame();
  ASSERT_THAT(server_hello, IsOk());

  // Client should reject the untrusted certificate
  auto result = (*client_initializer2)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition));
}

TEST(OakSessionTlsTest, CreateAndUseMtlsSession) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
      .client_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  auto client_provider =
      util::CreateFromFiles(kTestClientKeyPath, kTestClientCertPath);
  ASSERT_THAT(client_provider, IsOk());
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
      .tls_identity_provider = std::move(*client_provider),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());

  // Verify sessions work by sending messages.
  SendReceiveAndVerifyMessage(*result.client->session, *result.server->session,
                              "hello from client");
  SendReceiveAndVerifyMessage(*result.server->session, *result.client->session,
                              "hello from server");
}

TEST(OakSessionTlsTest, ClientAuthenticatedServerDoesNotIssueSessionTickets) {
  auto server_identity_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_identity_provider, IsOk());
  auto server_identity = (*server_identity_provider)->GetIdentity();
  ASSERT_THAT(server_identity, IsOk());

  auto client_trust_anchor_provider =
      util::CreateTrustAnchorFromFile(kTestCaCertPath);
  ASSERT_THAT(client_trust_anchor_provider, IsOk());
  auto client_trust_anchors =
      (*client_trust_anchor_provider)->GetTrustAnchors();
  ASSERT_THAT(client_trust_anchors, IsOk());

  bssl::UniquePtr<SSL_CTX> server_ssl_ctx(SSL_CTX_new(TLS_server_method()));
  ASSERT_NE(server_ssl_ctx, nullptr);
  ASSERT_EQ(SSL_CTX_set_min_proto_version(server_ssl_ctx.get(), TLS1_3_VERSION),
            1);
  SSL_CTX_set_verify(server_ssl_ctx.get(),
                     SSL_VERIFY_PEER | SSL_VERIFY_FAIL_IF_NO_PEER_CERT,
                     nullptr);

  int new_session_ticket_count = 0;
  SSL_CTX_set_msg_callback(
      server_ssl_ctx.get(), [](int is_write, int, int content_type,
                               const void* buf, size_t len, SSL*, void* arg) {
        if (is_write == 1 && content_type == SSL3_RT_HANDSHAKE && len > 0 &&
            static_cast<const uint8_t*>(buf)[0] == SSL3_MT_NEW_SESSION_TICKET) {
          ++*static_cast<int*>(arg);
        }
      });
  SSL_CTX_set_msg_callback_arg(server_ssl_ctx.get(), &new_session_ticket_count);

  auto client_identity_provider =
      util::CreateFromFiles(kTestClientKeyPath, kTestClientCertPath);
  ASSERT_THAT(client_identity_provider, IsOk());
  auto client_identity = (*client_identity_provider)->GetIdentity();
  ASSERT_THAT(client_identity, IsOk());

  auto server_trust_anchor_provider =
      util::CreateTrustAnchorFromFile(kTestCaCertPath);
  ASSERT_THAT(server_trust_anchor_provider, IsOk());
  auto server_trust_anchors =
      (*server_trust_anchor_provider)->GetTrustAnchors();
  ASSERT_THAT(server_trust_anchors, IsOk());

  bssl::UniquePtr<SSL_CTX> client_ssl_ctx(SSL_CTX_new(TLS_client_method()));
  ASSERT_NE(client_ssl_ctx, nullptr);
  ASSERT_EQ(SSL_CTX_set_min_proto_version(client_ssl_ctx.get(), TLS1_3_VERSION),
            1);
  SSL_CTX_set_verify(client_ssl_ctx.get(), SSL_VERIFY_PEER, nullptr);
  SSL_CTX_set_session_cache_mode(client_ssl_ctx.get(), SSL_SESS_CACHE_CLIENT);

  auto server_initializer = OakSessionTlsInitializer::CreateServer(
      server_ssl_ctx.get(), &*server_identity, *client_trust_anchors);
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = OakSessionTlsInitializer::CreateClient(
      client_ssl_ctx.get(), kDefaultServerName, &*client_identity,
      *server_trust_anchors);
  ASSERT_THAT(client_initializer, IsOk());

  HandshakeToClientReady(**server_initializer, **client_initializer);
  auto client_result = (*client_initializer)->GetOpenSession();
  ASSERT_THAT(client_result, IsOk());
  CompleteServerHandshakeWithData(**server_initializer, *client_result->session,
                                  "hello server");

  auto server_result = (*server_initializer)->GetOpenSession();
  ASSERT_THAT(server_result, IsOk());
  auto encrypted_response = server_result->session->Encrypt("hello client");
  ASSERT_THAT(encrypted_response, IsOk());

  // BoringSSL sends two TLS 1.3 NewSessionTicket messages by default.
  // Client-authenticated sessions must not send one because it could bypass a
  // refreshed trust-anchor or custom-verifier policy.
  EXPECT_EQ(new_session_ticket_count, 0);
}

TEST(OakSessionTlsTest, ClientSetsTlsIdentServerDoesntRequest) {
  // Do not enable a trust anchor so the server does not request a client
  // certificate.
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Set client credentials (but server won't request them).
  auto client_provider =
      util::CreateFromFiles(kTestClientKeyPath, kTestClientCertPath);
  ASSERT_THAT(client_provider, IsOk());
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
      .tls_identity_provider = std::move(*client_provider),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());
}

TEST(OakSessionTlsTest, CustomServerNameMatch) {
  const std::string custom_name = "service.example.com";

  // Server generates a self-signed cert with the custom SAN.
  auto server_provider = util::CreateSelfSigned({}, custom_name);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Client sets expected_server_name to match the custom name.
  // Since the certificate is self-signed and not signed by a trusted CA,
  // standard verification will fail, but a custom_cert_verifier that returns
  // absl::OkStatus() will override it.
  ClientContextConfig client_config{
      .custom_cert_verifier =
          [](const std::vector<std::string>& chain, int err) {
            EXPECT_EQ(err, X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT);
            return absl::OkStatus();
          },
      .expected_server_name = custom_name,
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());
}

TEST(OakSessionTlsTest, CustomServerNameMismatchFails) {
  const std::string custom_name = "service.example.com";

  // Server generates a self-signed cert with the custom SAN.
  auto server_provider = util::CreateSelfSigned({}, custom_name);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Client sets a mismatched expected_server_name.
  // Standard verification will fail with hostname mismatch (since it doesn't
  // match the SAN). The custom verifier does not override the failure and
  // returns an error.
  ClientContextConfig client_config{
      .custom_cert_verifier =
          [](const std::vector<std::string>& chain, int err) {
            EXPECT_NE(err, X509_V_OK);
            return absl::FailedPreconditionError("reject mismatch");
          },
      .expected_server_name = "wrong-name.example.com",
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT(client_hello, IsOk());

  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());

  auto server_hello = (*server_initializer)->GetTLSFrame();
  ASSERT_THAT(server_hello, IsOk());

  // Client should reject due to mismatch (standard verification failure and
  // custom verifier returning error).
  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition));
}

TEST(OakSessionTlsTest, CustomServerNameMismatchFailsEvenWithCustomOk) {
  const std::string custom_name = "service.example.com";

  // Server generates a self-signed cert with the custom SAN.
  auto server_provider = util::CreateSelfSigned({}, custom_name);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Client sets a mismatched expected_server_name.
  // Even if the custom verifier returns absl::OkStatus(), the hostname mismatch
  // error MUST NOT be overridden and the handshake MUST fail.
  ClientContextConfig client_config{
      .custom_cert_verifier =
          [](const std::vector<std::string>& chain, int err) {
            EXPECT_EQ(err, X509_V_ERR_DEPTH_ZERO_SELF_SIGNED_CERT);
            return absl::OkStatus();
          },
      .expected_server_name = "wrong-name.example.com",
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  auto client_hello = (*client_initializer)->GetTLSFrame();
  ASSERT_THAT(client_hello, IsOk());

  ASSERT_THAT((*server_initializer)->PutTLSFrame(*client_hello), IsOk());

  auto server_hello = (*server_initializer)->GetTLSFrame();
  ASSERT_THAT(server_hello, IsOk());

  // Client should reject due to hostname mismatch even though custom verifier
  // returned OK.
  auto result = (*client_initializer)->PutTLSFrame(*server_hello);
  EXPECT_THAT(result, StatusIs(absl::StatusCode::kFailedPrecondition));
}

TEST(OakSessionTlsTest,
     ServerRequestsClientCertButClientDoesntSetFailsHandshake) {
  // Enable a client trust anchor, which will trigger client cert request.
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
      .client_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  // Don't set client credentials.
  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),

  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  // Handshake
  auto server_initializer = (*server_ctx)->NewSession();
  ASSERT_THAT(server_initializer, IsOk());
  auto client_initializer = (*client_ctx)->NewSession();
  ASSERT_THAT(client_initializer, IsOk());

  HandshakeToClientReady(**server_initializer, **client_initializer);

  // The client should be ready to send data now.
  auto client_result = (*client_initializer)->GetOpenSession();
  ASSERT_THAT(client_result, IsOk());

  // Now try to complete the handshake on the server side: it should fail.
  std::string client_message = "hello server";
  auto encrypted_initial_data = client_result->session->Encrypt(client_message);
  ASSERT_THAT(encrypted_initial_data, IsOk());

  ASSERT_THAT((*server_initializer)->PutTLSFrame(*encrypted_initial_data),
              StatusIs(absl::StatusCode::kFailedPrecondition));
}

TEST(OakSessionTlsTest, LargeDataTransfer) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());

  // Test large data transfer (100 KB, larger than 16384 frame size)
  std::string large_message = CreateTestData(100000);
  SendReceiveAndVerifyMessage(*result.client->session, *result.server->session,
                              large_message);
  SendReceiveAndVerifyMessage(*result.server->session, *result.client->session,
                              large_message);
}

std::string CreateTestData(size_t size) {
  std::string data;
  data.resize(size);
  for (size_t i = 0; i < size; ++i) {
    data[i] = static_cast<char>(i % 256);
  }
  return data;
}

void HandshakeToClientReady(OakSessionTlsInitializer& server_initializer,
                            OakSessionTlsInitializer& client_initializer) {
  auto client_frame_1 = client_initializer.GetTLSFrame();
  ASSERT_THAT(client_frame_1, IsOk());
  ASSERT_THAT(server_initializer.PutTLSFrame(*client_frame_1), IsOk());

  auto server_frame_1 = server_initializer.GetTLSFrame();
  ASSERT_THAT(server_frame_1, IsOk());
  ASSERT_THAT(client_initializer.PutTLSFrame(*server_frame_1), IsOk());

  ASSERT_TRUE(client_initializer.IsReady());
}

void CompleteServerHandshakeWithData(
    OakSessionTlsInitializer& server_initializer, OakSessionTls& client_session,
    absl::string_view initial_data) {
  auto encrypted_initial_data = client_session.Encrypt(initial_data);
  ASSERT_THAT(encrypted_initial_data, IsOk());

  ASSERT_THAT(server_initializer.PutTLSFrame(*encrypted_initial_data), IsOk());

  ASSERT_TRUE(server_initializer.IsReady());
}

void SendReceiveAndVerifyMessage(OakSessionTls& sender, OakSessionTls& receiver,
                                 absl::string_view message) {
  auto encrypted_message = sender.Encrypt(message);
  ASSERT_THAT(encrypted_message, IsOk());
  auto decrypted_message = receiver.Decrypt(*encrypted_message);
  ASSERT_THAT(decrypted_message, IsOk());
  ASSERT_THAT(*decrypted_message, Eq(message));
}

HandshakeResult RunHandshake(OakSessionTlsContext& client_ctx,
                             OakSessionTlsContext& server_ctx) {
  std::queue<std::string> client_to_server;
  std::queue<std::string> server_to_client;
  absl::Mutex mtx;

  absl::StatusOr<InitializedSession> server_result;
  std::thread server_thread([&]() {
    server_result = server_ctx.NewInitializedSession(
        /*send=*/
        [&](absl::string_view data) {
          absl::MutexLock lock(mtx);
          server_to_client.push(std::string(data));
          return absl::OkStatus();
        },
        /*receive=*/
        [&]() -> absl::StatusOr<std::string> {
          absl::MutexLock lock(mtx);
          mtx.Await(absl::Condition(
              +[](std::queue<std::string>* q) { return !q->empty(); },
              &client_to_server));
          auto msg = client_to_server.front();
          client_to_server.pop();
          return msg;
        });
  });

  auto client_result = client_ctx.NewInitializedSession(
      /*send=*/
      [&](absl::string_view data) {
        absl::MutexLock lock(mtx);
        client_to_server.push(std::string(data));
        return absl::OkStatus();
      },
      /*receive=*/
      [&]() -> absl::StatusOr<std::string> {
        absl::MutexLock lock(mtx);
        mtx.Await(absl::Condition(
            +[](std::queue<std::string>* q) { return !q->empty(); },
            &server_to_client));
        auto msg = server_to_client.front();
        server_to_client.pop();
        return msg;
      });

  server_thread.join();

  return {std::move(client_result), std::move(server_result)};
}

TEST(CreateSelfSignedTest, NoExtensions) {
  auto provider = util::CreateSelfSigned();
  ASSERT_THAT(provider, IsOk());

  auto identity = (*provider)->GetIdentity();
  ASSERT_THAT(identity, IsOk());
  EXPECT_FALSE(identity->key_asn1.empty());
  EXPECT_FALSE(identity->cert_chain.empty());
  EXPECT_FALSE(identity->cert_chain[0].empty());
}

TEST(CreateSelfSignedTest, SingleExtension) {
  std::string test_value = "test-attestation-data";
  std::vector<util::X509Extension> extensions = {
      {.oid = "1.2.3.4.5.6.7.8.9", .value = test_value, .critical = false}};

  auto provider = util::CreateSelfSigned(extensions);
  ASSERT_THAT(provider, IsOk());

  auto identity = (*provider)->GetIdentity();
  ASSERT_THAT(identity, IsOk());

  // Parse the certificate and verify the extension is present.
  const unsigned char* p =
      reinterpret_cast<const unsigned char*>(identity->cert_chain[0].data());
  bssl::UniquePtr<X509> cert(
      d2i_X509(nullptr, &p, identity->cert_chain[0].size()));
  ASSERT_NE(cert, nullptr);

  bssl::UniquePtr<ASN1_OBJECT> obj(
      OBJ_txt2obj("1.2.3.4.5.6.7.8.9", /*dont_search_names=*/1));
  ASSERT_NE(obj, nullptr);

  int idx = X509_get_ext_by_OBJ(cert.get(), obj.get(), -1);
  ASSERT_GE(idx, 0) << "extension not found in certificate";

  X509_EXTENSION* ext = X509_get_ext(cert.get(), idx);
  ASSERT_NE(ext, nullptr);
  EXPECT_EQ(X509_EXTENSION_get_critical(ext), 0);

  ASN1_OCTET_STRING* ext_data = X509_EXTENSION_get_data(ext);
  ASSERT_NE(ext_data, nullptr);
  std::string retrieved(
      reinterpret_cast<const char*>(ASN1_STRING_get0_data(ext_data)),
      ASN1_STRING_length(ext_data));
  EXPECT_THAT(retrieved, Eq(test_value));
}

TEST(CreateSelfSignedTest, MultipleExtensions) {
  std::vector<util::X509Extension> extensions = {
      {.oid = "1.2.3.4.5.100", .value = "first", .critical = false},
      {.oid = "1.2.3.4.5.200", .value = "second", .critical = true}};

  auto provider = util::CreateSelfSigned(extensions);
  ASSERT_THAT(provider, IsOk());

  auto identity = (*provider)->GetIdentity();
  ASSERT_THAT(identity, IsOk());

  const unsigned char* p =
      reinterpret_cast<const unsigned char*>(identity->cert_chain[0].data());
  bssl::UniquePtr<X509> cert(
      d2i_X509(nullptr, &p, identity->cert_chain[0].size()));
  ASSERT_NE(cert, nullptr);

  // Verify the first extension.
  {
    bssl::UniquePtr<ASN1_OBJECT> obj(
        OBJ_txt2obj("1.2.3.4.5.100", /*dont_search_names=*/1));
    int idx = X509_get_ext_by_OBJ(cert.get(), obj.get(), -1);
    ASSERT_GE(idx, 0);
    X509_EXTENSION* ext = X509_get_ext(cert.get(), idx);
    EXPECT_EQ(X509_EXTENSION_get_critical(ext), 0);
  }

  // Verify the second extension is critical.
  {
    bssl::UniquePtr<ASN1_OBJECT> obj(
        OBJ_txt2obj("1.2.3.4.5.200", /*dont_search_names=*/1));
    int idx = X509_get_ext_by_OBJ(cert.get(), obj.get(), -1);
    ASSERT_GE(idx, 0);
    X509_EXTENSION* ext = X509_get_ext(cert.get(), idx);
    EXPECT_EQ(X509_EXTENSION_get_critical(ext), 1);
  }
}

TEST(CreateSelfSignedTest, InvalidOidReturnsError) {
  std::vector<util::X509Extension> extensions = {
      {.oid = "not-a-valid-oid", .value = "data", .critical = false}};

  auto provider = util::CreateSelfSigned(extensions);
  EXPECT_THAT(provider, StatusIs(absl::StatusCode::kInvalidArgument));
}

TEST(OakSessionTlsTest, HandshakeWithCertChain) {
  auto server_key = util::LoadPrivateKeyFromFile(kTestServerKeyPath);
  ASSERT_THAT(server_key, IsOk());

  auto server_cert = util::LoadCertificateFromFile(kTestServerCertPath);
  ASSERT_THAT(server_cert, IsOk());
  auto ca_cert = util::LoadCertificateFromFile(kTestCaCertPath);
  ASSERT_THAT(ca_cert, IsOk());

  class StaticChainIdentityProvider : public TlsIdentityProvider {
   public:
    StaticChainIdentityProvider(std::string key, std::vector<std::string> chain)
        : current_identity_{.key_asn1 = std::move(key),
                            .cert_chain = std::move(chain)} {}
    absl::StatusOr<TlsIdentity> GetIdentity() override {
      return current_identity_;
    }

   private:
    TlsIdentity current_identity_;
  };

  ServerContextConfig server_config{
      .tls_identity_provider = std::make_unique<StaticChainIdentityProvider>(
          *server_key, std::vector<std::string>{*server_cert, *ca_cert}),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());

  SendReceiveAndVerifyMessage(*result.client->session, *result.server->session,
                              "hello server with chain");
}

TEST(OakSessionTlsTest, CleanShutdownDoesNotLoopInfinitely) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  ServerContextConfig server_config{
      .tls_identity_provider = std::move(*server_provider),
  };
  auto server_ctx = OakSessionTlsContext::Create(std::move(server_config));
  ASSERT_THAT(server_ctx, IsOk());

  ClientContextConfig client_config{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  };
  auto client_ctx = OakSessionTlsContext::Create(std::move(client_config));
  ASSERT_THAT(client_ctx, IsOk());

  auto result = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(result.client, IsOk());
  ASSERT_THAT(result.server, IsOk());

  // Initiate client shutdown.
  auto shutdown_frame = result.client->session->Shutdown();
  ASSERT_THAT(shutdown_frame, IsOk());
  EXPECT_FALSE(shutdown_frame->empty());

  // Deliver the close_notify frame to the server.
  // Before the fix, this call would enter an infinite loop and hang the test.
  // With the fix, it returns successfully with an empty decrypted payload.
  auto decrypted = result.server->session->Decrypt(*shutdown_frame);
  ASSERT_THAT(decrypted, IsOk());
  EXPECT_TRUE(decrypted->empty());
}

TEST(OakSessionTlsTest, GetSessionBindingTokenMatchesAndDiffers) {
  auto server_provider =
      util::CreateFromFiles(kTestServerKeyPath, kTestServerCertPath);
  ASSERT_THAT(server_provider, IsOk());
  auto server_ctx = OakSessionTlsContext::Create(ServerContextConfig{
      .tls_identity_provider = std::move(*server_provider),
  });
  ASSERT_THAT(server_ctx, IsOk());

  auto client_ctx = OakSessionTlsContext::Create(ClientContextConfig{
      .server_trust_anchor_provider =
          std::move(*util::CreateTrustAnchorFromFile(kTestCaCertPath)),
  });
  ASSERT_THAT(client_ctx, IsOk());

  auto first = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(first.client, IsOk());
  ASSERT_THAT(first.server, IsOk());

  auto second = RunHandshake(**client_ctx, **server_ctx);
  ASSERT_THAT(second.client, IsOk());
  ASSERT_THAT(second.server, IsOk());

  constexpr absl::string_view kInfo = "session-binding-info-a";
  auto client_token = first.client->session->GetSessionBindingToken(kInfo);
  auto client_token_again =
      first.client->session->GetSessionBindingToken(kInfo);
  auto server_token = first.server->session->GetSessionBindingToken(kInfo);
  ASSERT_THAT(client_token, IsOk());
  ASSERT_THAT(client_token_again, IsOk());
  ASSERT_THAT(server_token, IsOk());
  EXPECT_EQ(client_token->size(), 32u);
  EXPECT_EQ(*client_token, *client_token_again);
  EXPECT_EQ(*client_token, *server_token);

  auto client_empty_info = first.client->session->GetSessionBindingToken("");
  auto server_empty_info = first.server->session->GetSessionBindingToken("");
  ASSERT_THAT(client_empty_info, IsOk());
  ASSERT_THAT(server_empty_info, IsOk());
  EXPECT_EQ(client_empty_info->size(), 32u);
  EXPECT_EQ(*client_empty_info, *server_empty_info);
  EXPECT_NE(*client_empty_info, *client_token);

  auto diff_info =
      first.client->session->GetSessionBindingToken("session-binding-info-b");
  auto diff_session = second.client->session->GetSessionBindingToken(kInfo);
  ASSERT_THAT(diff_info, IsOk());
  ASSERT_THAT(diff_session, IsOk());
  EXPECT_NE(*client_token, *diff_info);
  EXPECT_NE(*client_token, *diff_session);
}
}  // namespace
}  // namespace oak::session::tls
