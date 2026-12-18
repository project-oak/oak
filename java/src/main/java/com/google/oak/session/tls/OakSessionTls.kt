/*
 * Copyright 2026 The Project Oak Authors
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

package com.google.oak.session.tls

import java.nio.ByteBuffer
import javax.net.ssl.SSLEngine
import javax.net.ssl.SSLEngineResult
import javax.net.ssl.SSLException

/**
 * Represents an open Oak Session (TLS) that can be used to encrypt and decrypt.
 *
 * Cannot be constructed directly. Instead, obtain an initialized instance by completing a handshake
 * using [OakSessionTlsInitializer] or [OakSessionTlsContext.newInitializedSession].
 *
 * This class wraps a completed [SSLEngine] and uses `wrap()`/`unwrap()` for encrypt/decrypt,
 * operating entirely on byte arrays without network sockets. This is the Kotlin equivalent of the
 * C++ `OakSessionTls` which uses BoringSSL's memory BIOs.
 */
class OakSessionTls internal constructor(private val engine: SSLEngine) {

  companion object {
    private const val MAX_TLS_FRAME_SIZE = 16 * 1024 + 256 // 16KB + overhead
    private const val SESSION_BINDING_TOKEN_LABEL = "EXPORTER-oak-session-binding"
    private const val SESSION_BINDING_TOKEN_LENGTH = 32
  }

  /**
   * Encrypts the plaintext message into the caller-provided buffer (or a newly allocated one if
   * capacity is insufficient or buffer is null) and returns it.
   *
   * After completion, the returned buffer is flipped and ready to be read from.
   *
   * @param plaintext the application-level plaintext message
   * @param outBuffer optional pre-allocated buffer to use as intermediate/destination space to
   *   avoid allocation churn
   * @return the ByteBuffer containing the TLS-encrypted frame (either outBuffer or a new one)
   * @throws OakSessionTlsException if encryption fails
   */
  @JvmOverloads
  @Throws(OakSessionTlsException::class)
  fun encrypt(plaintext: ByteArray, outBuffer: ByteBuffer? = null): ByteBuffer {
    try {
      val input = ByteBuffer.wrap(plaintext)
      val packetSize = engine.session.packetBufferSize
      val estimatedRecords = (plaintext.size / (packetSize - 256)) + 2
      val requiredCapacity = estimatedRecords * packetSize

      var output: ByteBuffer =
        if (outBuffer != null && outBuffer.capacity() >= requiredCapacity) {
          outBuffer
        } else {
          ByteBuffer.allocate(requiredCapacity)
        }
      output.clear()

      while (input.hasRemaining()) {
        val result = engine.wrap(input, output)
        when (result.status!!) {
          SSLEngineResult.Status.OK -> {}
          SSLEngineResult.Status.BUFFER_OVERFLOW -> {
            val expanded = ByteBuffer.allocate(output.capacity() + packetSize + MAX_TLS_FRAME_SIZE)
            output.flip()
            expanded.put(output)
            output = expanded
          }
          SSLEngineResult.Status.CLOSED -> throw OakSessionTlsException("SSL engine is closed")
          SSLEngineResult.Status.BUFFER_UNDERFLOW ->
            throw OakSessionTlsException("unexpected BUFFER_UNDERFLOW during wrap")
        }
      }

      output.flip()
      return output
    } catch (e: SSLException) {
      throw OakSessionTlsException("encryption failed", e)
    }
  }

  /**
   * Decrypts the TLS frame into the caller-provided buffer (or a newly allocated one if capacity is
   * insufficient or buffer is null) and returns it.
   *
   * After completion, the returned buffer is flipped and ready to be read from.
   *
   * @param tlsFrame the TLS-encrypted frame
   * @param outBuffer optional pre-allocated buffer to use as intermediate/destination space to
   *   avoid allocation churn
   * @return the ByteBuffer containing the decrypted plaintext (either outBuffer or a new one)
   * @throws OakSessionTlsException if decryption fails
   */
  @JvmOverloads
  @Throws(OakSessionTlsException::class)
  fun decrypt(tlsFrame: ByteArray, outBuffer: ByteBuffer? = null): ByteBuffer {
    try {
      val input = ByteBuffer.wrap(tlsFrame)
      val appSize = engine.session.applicationBufferSize
      val requiredCapacity = maxOf(tlsFrame.size, appSize + MAX_TLS_FRAME_SIZE)

      var output: ByteBuffer =
        if (outBuffer != null && outBuffer.capacity() >= requiredCapacity) {
          outBuffer
        } else {
          ByteBuffer.allocate(requiredCapacity)
        }
      output.clear()

      while (input.hasRemaining()) {
        val result = engine.unwrap(input, output)
        when (result.status!!) {
          SSLEngineResult.Status.OK -> {}
          SSLEngineResult.Status.BUFFER_OVERFLOW -> {
            val expanded = ByteBuffer.allocate(output.capacity() + appSize + MAX_TLS_FRAME_SIZE)
            output.flip()
            expanded.put(output)
            output = expanded
          }
          SSLEngineResult.Status.BUFFER_UNDERFLOW ->
            throw OakSessionTlsException("incomplete TLS record in decrypt")
          SSLEngineResult.Status.CLOSED -> throw OakSessionTlsException("SSL engine is closed")
        }
      }

      output.flip()
      return output
    } catch (e: SSLException) {
      throw OakSessionTlsException("decryption failed", e)
    }
  }

  /**
   * Derives a 32-byte session binding token from this established TLS 1.3 session using RFC 8446
   * Section 7.5 keying material export with the fixed label `"EXPORTER-oak-session-binding"` and
   * [info] as the exporter context.
   *
   * Security contract:
   * - The returned token is a public value (safe to transmit or sign in the clear) and must never
   *   be used as cryptographic key material.
   * - The token binds only to the TLS channel, not to peer identity. It only proves peer
   *   association once authenticated end-to-end (for example, signed by an attested key); clients
   *   may install a [CustomCertVerifier] that bypasses certificate verification, and servers may
   *   run without client authentication.
   * - Both peers derive the exact same token for the same [info]. If both sides sign binding
   *   tokens, callers must use role-distinct [info] values to prevent reflection attacks.
   *
   * Provider requirements:
   * - **JVM**: requires a Conscrypt-backed [SSLEngine] (either pass `Conscrypt.newProvider()` to
   *   `Config.Builder.provider` or install Conscrypt globally as the default JSSE provider).
   *   Standard JDK JSSE providers throw [OakSessionTlsException].
   * - **Android**: requires API 31+ and the platform [SSLEngine] via `android.net.ssl.SSLEngines`.
   *   Leave `Config.Builder.provider` unset (`null`); caller-supplied custom or bundled Conscrypt
   *   providers are not supported for [getSessionBindingToken] on Android.
   *
   * @param info application-specific context bytes for domain separation
   * @return a 32-byte session binding token bound to this TLS session
   * @throws OakSessionTlsException if the underlying engine is unsupported or export fails
   */
  @Throws(OakSessionTlsException::class)
  fun getSessionBindingToken(info: ByteArray): ByteArray =
    KeyingMaterialExporter.export(
      engine = engine,
      label = SESSION_BINDING_TOKEN_LABEL,
      context = info,
      length = SESSION_BINDING_TOKEN_LENGTH,
    )
}
