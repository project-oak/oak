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
if [ -d "${ORIG_RUNFILES_DIR}" ]; then
  ORIG_RUNFILES_DIR="$(cd "${ORIG_RUNFILES_DIR}" && pwd -P)"
fi
WORKSPACE="${TEST_WORKSPACE:-_main}"
if [ -d "${ORIG_RUNFILES_DIR}/${WORKSPACE}" ]; then
  RUNFILES_ROOT="${ORIG_RUNFILES_DIR}/${WORKSPACE}"
else
  RUNFILES_ROOT="${PWD}"
fi

cd "${RUNFILES_ROOT}"
# Provide a compact directory-based runfiles view (omitting MANIFEST and
# non-root transitive entries in _repo_mapping) so rules_rust's runfiles crate
# does not spend minutes parsing tens of thousands of lines inside Miri.
if [ -d "${ORIG_RUNFILES_DIR}/${WORKSPACE}" ]; then
  MIRI_RF_DIR="${TEST_TMPDIR:-/tmp}/miri_runfiles_$$"
  mkdir -p "${MIRI_RF_DIR}"
  for entry in "${ORIG_RUNFILES_DIR}"/*; do
    base="$(basename "${entry}")"
    if [ "${base}" = "_repo_mapping" ] || [ "${base}" = "MANIFEST" ]; then
      continue
    fi
    ln -s "${entry}" "${MIRI_RF_DIR}/${base}"
  done
  if [ -f "${ORIG_RUNFILES_DIR}/_repo_mapping" ]; then
    grep '^,' "${ORIG_RUNFILES_DIR}/_repo_mapping" >"${MIRI_RF_DIR}/_repo_mapping" || true
  fi
  export RUNFILES_DIR="${MIRI_RF_DIR}"
  unset RUNFILES_MANIFEST_FILE
elif [ -n "${ORIG_RUNFILES_DIR:-}" ]; then
  export RUNFILES_DIR="${ORIG_RUNFILES_DIR}"
fi

LIB_DIR="${RUNFILES_ROOT}/@RUSTC_LIB_SHORT_DIR@"
export LD_LIBRARY_PATH="${LIB_DIR}${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}"
export DYLD_FALLBACK_LIBRARY_PATH="${LIB_DIR}${DYLD_FALLBACK_LIBRARY_PATH:+:${DYLD_FALLBACK_LIBRARY_PATH}}"
export CARGO_MANIFEST_DIR=@CARGO_MANIFEST_DIR_EXPR@
@ENV_EXPORTS@

PW_EXTRA_ARGS=()
OUT_DIR_SHORT="@OUT_DIR_SHORT@"
if [ -n "${OUT_DIR_SHORT}" ]; then
  PW_EXTRA_ARGS+=(--out-dir "${OUT_DIR_SHORT}")
fi

BUILD_SCRIPT_FLAGS=()
BUILD_FLAGS_SHORT="@BUILD_FLAGS_SHORT@"
if [ -n "${BUILD_FLAGS_SHORT}" ]; then
  while IFS= read -r line || [ -n "${line}" ]; do
    if [ -n "${line}" ]; then
      BUILD_SCRIPT_FLAGS+=("${line}")
    fi
  done <"${RUNFILES_ROOT}/${BUILD_FLAGS_SHORT}"
fi

ENV_FILES=(
  @ENV_FILES@
)
ENV_IDX=0
for ef in ${ENV_FILES[@]+"${ENV_FILES[@]}"}; do
  tmp_env="${TEST_TMPDIR:-/tmp}/miri_env_${$}_${ENV_IDX}"
  ENV_IDX=$((ENV_IDX + 1))
  # Literal ${pwd} placeholders are intentional for rules_rust's process_wrapper.
  # shellcheck disable=SC2016
  sed -E \
    -e 's#[$][{]pwd[}]/bazel-out/[^/]+/(bin|genfiles)/external/#${pwd}/../#g' \
    -e 's#[$][{]pwd[}]/bazel-out/[^/]+/(bin|genfiles)/#${pwd}/#g' \
    -e 's#[$][{]pwd[}]/external/#${pwd}/../#g' \
    "${RUNFILES_ROOT}/${ef}" >"${tmp_env}"
  PW_EXTRA_ARGS+=(--env-file "${tmp_env}")
done

MIRI_FLAG_ARGS=(
  @MIRI_FLAGS@
)
if [ -n "${MIRIFLAGS:-}" ]; then
  read -r -a AMBIENT_MIRI_FLAGS <<<"${MIRIFLAGS}" || true
  MIRI_FLAG_ARGS+=(${AMBIENT_MIRI_FLAGS[@]+"${AMBIENT_MIRI_FLAGS[@]}"})
fi

ARGS=(
  @ARGS@
)

TEST_ARGS=(
  @TEST_ARGS@
)

USE_LIBTEST_HARNESS="@USE_LIBTEST_HARNESS@"
if [ "${USE_LIBTEST_HARNESS}" = "1" ]; then
  FILTER_ARGS=()
  if [ -n "${TESTBRIDGE_TEST_ONLY:-}" ]; then
    FILTER_ARGS+=("${TESTBRIDGE_TEST_ONLY}")
  fi
  if [ -n "${TEST_SHARD_STATUS_FILE:-}" ]; then
    : >"${TEST_SHARD_STATUS_FILE}"
  fi
  if [ "${TEST_TOTAL_SHARDS:-1}" -gt 1 ]; then
    # Literal ${pwd} is substituted by rules_rust's process_wrapper at runtime.
    # shellcheck disable=SC2016
    LIST_OUT="$(
      "${RUNFILES_ROOT}/@PROCESS_WRAPPER@" \
        --subst 'pwd=${pwd}' \
        ${PW_EXTRA_ARGS[@]+"${PW_EXTRA_ARGS[@]}"} \
        -- \
        "${RUNFILES_ROOT}/@MIRI@" \
        "${ARGS[@]}" \
        ${BUILD_SCRIPT_FLAGS[@]+"${BUILD_SCRIPT_FLAGS[@]}"} \
        ${MIRI_FLAG_ARGS[@]+"${MIRI_FLAG_ARGS[@]}"} \
        -- \
        ${TEST_ARGS[@]+"${TEST_ARGS[@]}"} \
        ${FILTER_ARGS[@]+"${FILTER_ARGS[@]}"} \
        "$@" \
        --list --format=terse
    )"
    SHARD_TESTS=()
    idx=0
    while IFS= read -r line; do
      case "${line}" in
        *": test")
          test_name="${line%: test}"
          if [ $((idx % TEST_TOTAL_SHARDS)) -eq "${TEST_SHARD_INDEX:-0}" ]; then
            SHARD_TESTS+=("${test_name}")
          fi
          idx=$((idx + 1))
          ;;
      esac
    done <<<"${LIST_OUT}"
    if [ "${#SHARD_TESTS[@]}" -eq 0 ]; then
      exit 0
    fi
    TEST_ARGS+=(--exact "${SHARD_TESTS[@]}")
  else
    TEST_ARGS+=(${FILTER_ARGS[@]+"${FILTER_ARGS[@]}"})
  fi
fi

# Literal ${pwd} is substituted by rules_rust's process_wrapper at runtime.
# shellcheck disable=SC2016
exec "${RUNFILES_ROOT}/@PROCESS_WRAPPER@" \
  --subst 'pwd=${pwd}' \
  ${PW_EXTRA_ARGS[@]+"${PW_EXTRA_ARGS[@]}"} \
  -- \
  "${RUNFILES_ROOT}/@MIRI@" \
  "${ARGS[@]}" \
  ${BUILD_SCRIPT_FLAGS[@]+"${BUILD_SCRIPT_FLAGS[@]}"} \
  ${MIRI_FLAG_ARGS[@]+"${MIRI_FLAG_ARGS[@]}"} \
  -- \
  ${TEST_ARGS[@]+"${TEST_ARGS[@]}"} \
  "$@"
