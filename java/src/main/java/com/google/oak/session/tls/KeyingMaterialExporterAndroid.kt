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

import android.net.ssl.SSLEngines
import android.os.Build
import javax.net.ssl.SSLEngine
import javax.net.ssl.SSLException

/** Android implementation of TLS keying material export backed by [SSLEngines]. */
internal object KeyingMaterialExporter {
  @Throws(OakSessionTlsException::class)
  fun export(engine: SSLEngine, label: String, context: ByteArray, length: Int): ByteArray {
    if (Build.VERSION.SDK_INT < Build.VERSION_CODES.S) {
      throw OakSessionTlsException(
        "getSessionBindingToken requires Android API ${Build.VERSION_CODES.S} or higher " +
          "(current: ${Build.VERSION.SDK_INT})"
      )
    }
    if (!SSLEngines.isSupportedEngine(engine)) {
      throw OakSessionTlsException(
        "SSLEngine ${engine.javaClass.name} does not support TLS keying material export; " +
          "leave Config.provider unset on Android to use the platform SSLEngine"
      )
    }
    try {
      return SSLEngines.exportKeyingMaterial(engine, label, context, length)
        ?: throw OakSessionTlsException("SSL engine is closed or handshake is not complete")
    } catch (e: SSLException) {
      throw OakSessionTlsException("failed to export TLS keying material", e)
    }
  }
}
