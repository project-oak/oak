#!/usr/bin/env bash
#
# Copyright 2026 The Project Oak Authors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#

set -euo pipefail

ORIG_RUNFILES_DIR="${RUNFILES_DIR:-${TEST_SRCDIR:-$0.runfiles}}"
WORKSPACE="${TEST_WORKSPACE:-_main}"
if [ -d "${ORIG_RUNFILES_DIR}/${WORKSPACE}" ]; then
  RUNFILES_ROOT="${ORIG_RUNFILES_DIR}/${WORKSPACE}"
else
  RUNFILES_ROOT="${PWD}"
fi

RUNNER="${RUNFILES_ROOT}/${MIRI_UB_RUNNER}"
OUT_FILE="${TEST_TMPDIR:-/tmp}/miri_ub_output_$$.txt"
trap 'rm -f "${OUT_FILE}"' EXIT

status=0
env -u TESTBRIDGE_TEST_ONLY -u TEST_TOTAL_SHARDS -u TEST_SHARD_INDEX -u TEST_SHARD_STATUS_FILE "${RUNNER}" >"${OUT_FILE}" 2>&1 || status=$?

if [ "${status}" -eq 0 ]; then
  echo "Expected Miri UB check to exit non-zero, but it succeeded:" >&2
  cat "${OUT_FILE}" >&2
  exit 1
fi

if ! grep -q "Undefined Behavior" "${OUT_FILE}"; then
  echo "Expected 'Undefined Behavior' in Miri output, got:" >&2
  cat "${OUT_FILE}" >&2
  exit 1
fi
