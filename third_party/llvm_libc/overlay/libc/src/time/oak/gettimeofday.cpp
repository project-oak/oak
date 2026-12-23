//===-- Implementation of gettimeofday for Oak             -*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//

#include "src/time/gettimeofday.h"

#include "hdr/types/struct_timeval.h"
#include "src/__support/common.h"
#include "src/__support/macros/config.h"

namespace LIBC_NAMESPACE_DECL {

// The Restricted Kernel exposes no wall-clock source (the
// `__llvm_libc_timespec_get_utc` vendor callback always reports failure, so
// `timespec_get` cannot help here). Reporting the Unix epoch (0, 0) matches
// `time()` in `time.cpp` for bare-metal C/C++ callers that query wall time
// without requiring a host RTC. Consumers performing security-relevant time
// checks (such as certificate validity or session-ticket expiry in callers like
// libssl's `ssl_ctx_get_current_time`) must supply their own time source (e.g.
// via `SSL_CTX_set_current_time_cb`) rather than relying on this stub.
LLVM_LIBC_FUNCTION(int, gettimeofday, (struct timeval * tv, void* tz)) {
  (void)tz;
  if (tv != nullptr) {
    tv->tv_sec = 0;
    tv->tv_usec = 0;
  }
  return 0;
}

}  // namespace LIBC_NAMESPACE_DECL
