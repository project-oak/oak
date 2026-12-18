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

import com.google.oak.util.FileUtil
import java.util.concurrent.ArrayBlockingQueue
import java.util.concurrent.TimeUnit
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import kotlin.test.fail
import kotlinx.coroutines.runBlocking
import org.junit.Test
import org.junit.runner.RunWith
import org.junit.runners.JUnit4

/**
 * Tests [OakSessionTls] behavior with the default JDK JSSE provider (without Conscrypt installed in
 * `java.security.Security`).
 *
 * Runs as a separate test target because `OakSessionTlsTest` installs Conscrypt globally at JCA
 * priority 1, which breaks `SunJSSE`'s `NamedGroup` static initialization when `SunJSSE` is used in
 * the same JVM.
 */
@RunWith(JUnit4::class)
class OakSessionTlsDefaultProviderTest {

  @Test
  fun testGetSessionBindingTokenFailsWithDefaultJvmProvider() {
    val serverProvider =
      OakSessionTlsContext.createIdentityProviderFromFiles(
        TEST_SERVER_KEY_PATH,
        TEST_SERVER_CERT_PATH,
      )
    val serverCtx =
      OakSessionTlsContext.create(OakSessionServerTlsContext.Config.builder(serverProvider).build())
    val clientCtx =
      OakSessionTlsContext.create(
        OakSessionClientTlsContext.Config.builder()
          .serverTrustAnchorProvider(
            OakSessionTlsContext.createTrustAnchorProviderFromFile(TEST_CA_CERT_PATH)
          )
          .build()
      )

    val result = runHandshake(clientCtx, serverCtx)
    result.clientError?.let { fail("client error: ${it.message}") }
    result.serverError?.let { fail("server error: ${it.message}") }
    assertNotNull(result.client, "client handshake should succeed")
    assertNotNull(result.server, "server handshake should succeed")

    val clientEx =
      assertFailsWith<OakSessionTlsException> {
        result.client!!.session.getSessionBindingToken("session-binding-info".toByteArray())
      }
    assertTrue(
      clientEx.message.orEmpty().contains("Conscrypt"),
      "expected Conscrypt error message, got: ${clientEx.message}",
    )

    val serverEx =
      assertFailsWith<OakSessionTlsException> {
        result.server!!.session.getSessionBindingToken("session-binding-info".toByteArray())
      }
    assertTrue(
      serverEx.message.orEmpty().contains("Conscrypt"),
      "expected Conscrypt error message, got: ${serverEx.message}",
    )
  }

  private data class HandshakeResult(
    var client: OakSessionTlsInitializer.InitializedSession? = null,
    var server: OakSessionTlsInitializer.InitializedSession? = null,
    var clientError: Throwable? = null,
    var serverError: Throwable? = null,
  )

  private fun runHandshake(
    clientCtx: OakSessionTlsContext,
    serverCtx: OakSessionTlsContext,
  ): HandshakeResult {
    val clientToServer = ArrayBlockingQueue<ByteArray>(16)
    val serverToClient = ArrayBlockingQueue<ByteArray>(16)
    val result = HandshakeResult()

    val serverThread = Thread {
      try {
        result.server = runBlocking {
          serverCtx.newInitializedSession(
            { data -> serverToClient.put(data) },
            {
              clientToServer.poll(10, TimeUnit.SECONDS)
                ?: throw OakSessionTlsException("timed out waiting for client frame")
            },
          )
        }
      } catch (e: Throwable) {
        result.serverError = e
      }
    }
    serverThread.start()

    try {
      result.client = runBlocking {
        clientCtx.newInitializedSession(
          { data -> clientToServer.put(data) },
          {
            serverToClient.poll(10, TimeUnit.SECONDS)
              ?: throw OakSessionTlsException("timed out waiting for server frame")
          },
        )
      }
    } catch (e: Throwable) {
      result.clientError = e
    }

    serverThread.join(10_000)
    return result
  }

  companion object {
    private val TEST_SERVER_KEY_PATH =
      FileUtil.getRunfilePath("oak_session/tls/testing/test_server.key")
    private val TEST_SERVER_CERT_PATH =
      FileUtil.getRunfilePath("oak_session/tls/testing/test_server.pem")
    private val TEST_CA_CERT_PATH = FileUtil.getRunfilePath("oak_session/tls/testing/test_ca.pem")
  }
}
