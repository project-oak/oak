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

#ifndef OAK_TLS_SESSION_OAK_SESSION_TLS_INITIALIZER_H_
#define OAK_TLS_SESSION_OAK_SESSION_TLS_INITIALIZER_H_

#include <cstddef>
#include <functional>
#include <optional>
#include <vector>

#include "absl/functional/any_invocable.h"
#include "absl/status/status.h"
#include "absl/status/statusor.h"
#include "absl/strings/string_view.h"
#include "absl/types/span.h"
#include "openssl/base.h"
#include "openssl/ssl.h"

namespace oak::session::tls {

/// The default server name used for SNI and certificate SAN verification.
///
/// This specific string is chosen as a service identifier for Oak Session TLS.
/// The choice of string is arbitrary, but it must be consistent between the
/// client and the server's certificate. The client uses this name to populate
/// the Server Name Indication (SNI) extension and, when hostname verification
/// is enabled, to verify that the server's certificate SAN matches.
constexpr char kDefaultServerName[] = "oak-session-tls";

class OakSessionTls;
class OakSessionTlsInitializer;

enum class OakSessionTlsMode { kClient, kServer };

// Function type for sending data over the wire.
// The callback should block until the data is sent.
using SendFn = std::function<absl::Status(absl::string_view data)>;

// Function type for receiving data from the wire.
// The callback should block until data is available.
using ReceiveFn = std::function<absl::StatusOr<std::string>()>;

// Result of a successful handshake via NewInitializedSession.
struct InitializedSession {
  // The initialized session, ready for encrypt/decrypt operations.
  std::unique_ptr<OakSessionTls> session;

  // Application-level plaintext data received and decrypted during the handshake.
  // This occurs if the peer bundled their first application request with the final
  // handshake message (e.g. in TLS 1.3). This is typically only populated on the
  // server side.
  //
  // **Important:**
  // 1. The caller MUST check if `initial_data` is non-empty. If it is, this data
  //    must be processed as the first received application message. Because it has
  //    already been decrypted and extracted during the handshake, it will NOT be
  //    returned by subsequent calls to `OakSessionTls::Decrypt`. Ignoring it can
  //    result in lost messages or protocol hangs.
  // 2. `initial_data` contains raw decrypted bytes from the transport stream. It is
  //    **not** guaranteed to represent a complete, deserializable message or a
  //    full protobuf. Its contents and framing depend entirely on the application-level
  //    protocol. Feed these bytes to the application's message framing or
  //    deserialization layer exactly as if they had been read from the stream after
  //    the handshake.
  std::string initial_data;
};

// The public/private key pair that this node will use.
// Both values should be non-empty.
struct TlsIdentity {
  // The private key that this node will use during handshake. If left blank, no
  // private key will be set for this node to send as verification.
  std::string key_asn1;

  // The certificate chain to be presented. The first certificate in the
  // vector must be the leaf certificate, containing the public key
  // corresponding to `key_asn1`. Subsequent certificates are intermediate CA
  // certificates, in order, up to the root.
  std::vector<std::string> cert_chain;
};

// A custom certificate verifier callback.
// Takes the full DER-encoded certificate chain and the result of standard
// BoringSSL verification (error_code).
// This callback is invoked regardless of whether standard verification succeeded or failed.
// - If standard verification succeeded, error_code is X509_V_OK (0).
// - If standard verification failed, error_code contains the specific failure reason.
// The callback can return absl::OkStatus() to approve the certificate (overriding
// any standard verification failure), or a non-OK status to reject it.
using CustomCertVerifier =
    std::function<absl::Status(const std::vector<std::string>& cert_chain, int error_code)>;

// Provider interface that returns a TlsIdentity.
// Called each time a new session is created on the context.
class TlsIdentityProvider {
 public:
  virtual ~TlsIdentityProvider() = default;
  virtual absl::StatusOr<TlsIdentity> GetIdentity() = 0;
};

// Provider interface that returns a trust anchor certificate (DER-encoded).
// Called each time a new session is created on the context.
class TrustAnchorProvider {
 public:
  virtual ~TrustAnchorProvider() = default;
  // Returns all DER-encoded trust anchors to install. Implementations must
  // return at least one anchor; return several to trust multiple roots
  // simultaneously (e.g. during CA key rotation).
  virtual absl::StatusOr<std::vector<std::string>> GetTrustAnchors() = 0;
};


// Parameters to configure OakSessionTlsContext for server behavior.
struct ServerContextConfig {
  // Provider that returns the key and certificate for this server.
  // Called each time a new session is created.
  std::unique_ptr<TlsIdentityProvider> tls_identity_provider;

  // Optional trust anchor provider for the client.
  // If set, client verification mode will be enabled, and client verification
  // will be required.
  std::unique_ptr<TrustAnchorProvider> client_trust_anchor_provider;

  // Optional custom certificate verifier. If provided, it will be called with
  // the result of standard verification, allowing it to override failures or
  // add additional checks.
  std::optional<CustomCertVerifier> custom_cert_verifier;
};

// Parameters to configure OakSessionTlsContext for client behavior.
//
// Server certificate verification is always enabled by default. If no
// server_trust_anchor_provider is configured, standard certificate verification
// will fail. In this case, a custom_cert_verifier must be provided to perform
// validation or bypass standard verification checks.
struct ClientContextConfig {
  // Optional provider for a trust anchor that can verify the server.
  // If not set, standard PKI verification will fail, and a custom_cert_verifier
  // must be provided to handle certificate validation.
  std::unique_ptr<TrustAnchorProvider> server_trust_anchor_provider;

  // If provided, called each time a new session is created to get the
  // client's TLS identity. Enables mTLS mode, allowing the server to
  // request a certificate for verification.
  std::unique_ptr<TlsIdentityProvider> tls_identity_provider;

  // Optional custom certificate verifier. If provided, it will be called with
  // the result of standard verification, allowing it to override failures or
  // add additional checks.
  std::optional<CustomCertVerifier> custom_cert_verifier;

  // The expected server name for SNI and certificate SAN verification.
  //
  // This value is used for two purposes:
  // 1. It populates the Server Name Indication (SNI) extension in the
  //    TLS ClientHello.
  // 2. When hostname verification is enabled (which it is by default if a
  //    trust anchor is provided), it is matched against the server
  //    certificate's Subject Alternative Name (SAN).
  //
  // If not set, defaults to kDefaultServerName ("oak-session-tls").
  std::optional<std::string> expected_server_name;
};

/**
 * Manages an SSL Context that will be used to create Oak TLS sessions.
 *
 * For most use cases, use NewInitializedSession() which handles the TLS
 * handshake automatically. Use NewSession() only if you need fine-grained
 * control over the handshake process (e.g., for async I/O or custom framing).
 */
class OakSessionTlsContext {
 public:
  static absl::StatusOr<std::unique_ptr<OakSessionTlsContext>> Create(
      ClientContextConfig config);
  static absl::StatusOr<std::unique_ptr<OakSessionTlsContext>> Create(
      ServerContextConfig config);

  // Create a new session and perform the TLS handshake using the provided
  // send/receive callbacks. Returns an initialized session ready for use.
  //
  // This is the recommended API for most use cases. The callbacks should be
  // blocking: send() should block until the data is sent, and receive() should
  // block until data is available.
  //
  // The returned `InitializedSession` contains both the session and any `initial_data`
  // that was received and decrypted during the final flight of the handshake. The
  // caller MUST check and process `initial_data` if it is non-empty.
  //
  // **Important:**
  // 1. The caller MUST check if `initial_data` is non-empty. If it is, this data
  //    must be processed as the first received application message. Because it has
  //    already been decrypted and extracted during the handshake, it will NOT be
  //    returned by subsequent calls to `OakSessionTls::Decrypt`. Ignoring it can
  //    result in lost messages or protocol hangs.
  // 2. `initial_data` contains raw decrypted bytes from the transport stream. It is
  //    **not** guaranteed to represent a complete, deserializable message or a
  //    full protobuf. Its contents and framing depend entirely on the application-level
  //    protocol. Feed these bytes to the application's message framing or
  //    deserialization layer exactly as if they had been read from the stream after
  //    the handshake.
  //
  // Example:
  //   auto result = context->NewInitializedSession(
  //       [&](absl::string_view data) { return socket.Send(data); },
  //       [&]() { return socket.Receive(); });
  //   if (result.ok()) {
  //     if (!result->initial_data.empty()) {
  //       ProcessRequest(result->initial_data);
  //     }
  //   }
  absl::StatusOr<InitializedSession> NewInitializedSession(SendFn send,
                                                           ReceiveFn receive);

  // Create a new OakSessionTlsInitializer for manual handshake control.
  //
  // Use this only if you need to drive the handshake yourself (e.g., for
  // async I/O or custom transport framing). For most use cases, prefer
  // NewInitializedSession() instead.
  //
  // When using this API, you must correctly implement the handshake loop:
  // - Client: send initial frame, then loop (receive, process, send response)
  // - Server: loop (receive, process, send response)
  // - After IsReady(), call GetOpenSession() to get the initialized session
  absl::StatusOr<std::unique_ptr<OakSessionTlsInitializer>> NewSession();

  OakSessionTlsContext(
      OakSessionTlsMode mode, bssl::UniquePtr<SSL_CTX> ssl_ctx,
      std::unique_ptr<TlsIdentityProvider> tls_identity_provider,
      std::unique_ptr<TrustAnchorProvider> trust_anchor_provider,
      std::optional<CustomCertVerifier> custom_cert_verifier,
      std::string expected_server_name = "")
      : mode_(mode),
        ssl_ctx_(std::move(ssl_ctx)),
        tls_identity_provider_(std::move(tls_identity_provider)),
        trust_anchor_provider_(std::move(trust_anchor_provider)),
        custom_cert_verifier_(std::move(custom_cert_verifier)),
        expected_server_name_(std::move(expected_server_name)) {}

 private:
  OakSessionTlsMode mode_;
  bssl::UniquePtr<SSL_CTX> ssl_ctx_;
  std::unique_ptr<TlsIdentityProvider> tls_identity_provider_;
  std::unique_ptr<TrustAnchorProvider> trust_anchor_provider_;
  std::optional<CustomCertVerifier> custom_cert_verifier_;
  std::string expected_server_name_;
};

/**
 * Manages the initialization state of an opening Oak TLS session.
 *
 * This class is used for manual handshake control. For most use cases,
 * prefer OakSessionTlsContext::NewInitializedSession() instead.
 *
 * Handshake flow:
 * 1. For clients: call GetTLSFrame() to get the initial ClientHello and send it
 * 2. Loop until IsReady():
 *    a. Receive data from peer and pass to PutTLSFrame()
 *    b. If not ready, call GetTLSFrame() and send any response
 * 3. Call GetOpenSession() to get the initialized session
 */
class OakSessionTlsInitializer {
 public:
  static absl::StatusOr<std::unique_ptr<OakSessionTlsInitializer>> CreateServer(
      SSL_CTX* ssl_ctx, const TlsIdentity* tls_identity = nullptr,
      absl::Span<const std::string> trust_anchors = {},
      const CustomCertVerifier* custom_cert_verifier = nullptr);

  static absl::StatusOr<std::unique_ptr<OakSessionTlsInitializer>> CreateClient(
      SSL_CTX* ssl_ctx, const std::string& expected_server_name,
      const TlsIdentity* tls_identity = nullptr,
      absl::Span<const std::string> trust_anchors = {},
      const CustomCertVerifier* custom_cert_verifier = nullptr);

  // Returns true if the handshake is complete.
  //
  // After the handshake is complete, the `GetOpenSession` method can be
  // used to get the open session for encrypting and decrypting application
  bool IsReady();

  // If the handshake is complete, returns an initialized session containing
  // the open Oak TLS session and any initial application-level plaintext data received
  // during the handshake.
  //
  // Otherwise, returns an error.
  //
  // The caller MUST check and process the returned `initial_data` if it is non-empty.
  //
  // **Important:**
  // 1. The caller MUST check if `initial_data` is non-empty. If it is, this data
  //    must be processed as the first received application message. Because it has
  //    already been decrypted and extracted during the handshake, it will NOT be
  //    returned by subsequent calls to `OakSessionTls::Decrypt`. Ignoring it can
  //    result in lost messages or protocol hangs.
  // 2. `initial_data` contains raw decrypted bytes from the transport stream. It is
  //    **not** guaranteed to represent a complete, deserializable message or a
  //    full protobuf. Its contents and framing depend entirely on the application-level
  //    protocol. Feed these bytes to the application's message framing or
  //    deserialization layer exactly as if they had been read from the stream after
  //    the handshake.
  //
  // This method can only be called once. After calling this method the first
  // time, any subsequent calls will return an error.
  absl::StatusOr<InitializedSession> GetOpenSession();

  // Put an incoming TLS frame into the initializer for processing.
  absl::Status PutTLSFrame(absl::string_view tlsFrame);

  // Get the next outgoing TLS frame to send to the peer.
  // Returns an empty string if there is no pending outgoing data.
  absl::StatusOr<std::string> GetTLSFrame();

 private:
  static absl::StatusOr<std::unique_ptr<OakSessionTlsInitializer>> Create(
      SSL_CTX* ssl_ctx, const TlsIdentity* tls_identity = nullptr,
      absl::Span<const std::string> trust_anchors = {},
      const CustomCertVerifier* custom_cert_verifier = nullptr);
  OakSessionTlsInitializer(bssl::UniquePtr<SSL> ssl, BIO* bio_read,
                           BIO* bio_write,
                           std::optional<CustomCertVerifier> custom_verifier)
      : ssl_(std::move(ssl)),
        bio_read_(bio_read),
        bio_write_(bio_write),
        custom_verifier_(std::move(custom_verifier)) {};
  bssl::UniquePtr<SSL> ssl_;
  BIO* bio_read_;
  BIO* bio_write_;
  std::string initial_data_;
  std::optional<CustomCertVerifier> custom_verifier_;
};

// Represents an open Oak Session (TLS) that can be used to encrypt and decrypt.
//
// Can not be constructed directionly, instead, you can get an initialized
// instance of an open session by successfully completing a handshake using
// OakSessionTlsInitializer.
class OakSessionTls {
 public:
  // Encrypts the message and returns the TLS frame that can be
  // send over the outer communication channel.
  absl::StatusOr<std::string> Encrypt(absl::string_view plaintext_message);

  // Decrypts the TLS frame sent over the outer channel and
  // returns the application level plaintext message.
  absl::StatusOr<std::string> Decrypt(absl::string_view tls_frame);

  // Shuts down the TLS session, generating a close_notify frame to send to the peer.
  absl::StatusOr<std::string> Shutdown();

  // Returns the TLS group ID (key exchange algorithm) negotiated during
  // handshake. Returns 0 if no group was negotiated (e.g., for TLS < 1.3).
  // Common values:
  //   - SSL_GROUP_X25519_MLKEM768 (0x11ec / 4588): Hybrid PQC
  //   - SSL_GROUP_X25519 (29): Classical X25519
  uint16_t GetNegotiatedGroup() const;

  // Derives a 32-byte session binding token from this established TLS 1.3
  // session using RFC 8446 Section 7.5 keying material export with the fixed
  // label "EXPORTER-oak-session-binding" and `info` as the exporter context.
  //
  // Security contract:
  // - The returned token is a public value (safe to transmit or sign in the
  //   clear) and must never be used as cryptographic key material.
  // - The token binds only to the TLS channel, not to peer identity. It only
  //   proves peer association once authenticated end-to-end (for example,
  //   signed by an attested key); clients may install a `CustomCertVerifier`
  //   that bypasses certificate verification, and servers may run without
  //   client authentication.
  // - Both peers derive the exact same token for the same `info`. If both
  //   sides sign binding tokens, callers must use role-distinct `info` values
  //   to prevent reflection attacks.
  //
  // Callers must synchronize access to `OakSessionTls` externally; do not call
  // concurrently with `Encrypt`, `Decrypt`, or `Shutdown`.
  absl::StatusOr<std::string> GetSessionBindingToken(
      absl::string_view info) const;

 private:
  // Initializers construct sessions.
  friend class OakSessionTlsInitializer;

  // Exports `out_len` bytes of TLS 1.3 keying material per RFC 8446 Section
  // 7.5. Kept private until a second caller needs a distinct exporter label.
  absl::StatusOr<std::string> ExportKeyingMaterial(
      absl::string_view label, size_t out_len,
      absl::string_view context = "") const;

  OakSessionTls(bssl::UniquePtr<SSL> ssl, BIO* bio_read, BIO* bio_write)
      : ssl_(std::move(ssl)), bio_read_(bio_read), bio_write_(bio_write) {};
  bssl::UniquePtr<SSL> ssl_;
  BIO* bio_read_;
  BIO* bio_write_;
};

}  // namespace oak::session::tls
#endif  // OAK_TLS_SESSION_OAK_SESSION_TLS_INITIALIZER_H_
