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

EXEC_ROOT="${PWD}"
WORK_DIR="$(mktemp -d)"
trap 'rm -rf "${WORK_DIR}"' EXIT

BIN_DIR="${WORK_DIR}/bin"
CARGO_HOME_DIR="${WORK_DIR}/cargo_home"
TMP_DIR="${WORK_DIR}/tmp"
mkdir -p "${BIN_DIR}" "${CARGO_HOME_DIR}" "${TMP_DIR}" "${EXEC_ROOT}/${SYSROOT_OUT}"

ln -s "${EXEC_ROOT}/${HOST_RUSTC}" "${BIN_DIR}/rustc"
ln -s "${EXEC_ROOT}/${HOST_CARGO}" "${BIN_DIR}/cargo"
ln -s "${EXEC_ROOT}/${MIRI_BIN}" "${BIN_DIR}/miri"
ln -s "${EXEC_ROOT}/${CARGO_MIRI_BIN}" "${BIN_DIR}/cargo-miri"

cat >"${CARGO_HOME_DIR}/config.toml" <<EOF
[source.crates-io]
replace-with = "vendored-sources"

[source.vendored-sources]
directory = "${EXEC_ROOT}/${STDLIBS_LIB_DIR}/vendor"
EOF

LIB_DIR="${EXEC_ROOT}/${HOST_RUSTC_LIB_DIR}"
export LD_LIBRARY_PATH="${LIB_DIR}${LD_LIBRARY_PATH:+:${LD_LIBRARY_PATH}}"
export DYLD_FALLBACK_LIBRARY_PATH="${LIB_DIR}${DYLD_FALLBACK_LIBRARY_PATH:+:${DYLD_FALLBACK_LIBRARY_PATH}}"
export CARGO_NET_OFFLINE=true
export CARGO_HOME="${CARGO_HOME_DIR}"
export MIRI_SYSROOT="${EXEC_ROOT}/${SYSROOT_OUT}"
export MIRI_LIB_SRC="${EXEC_ROOT}/${STDLIBS_LIB_DIR}"
export RUSTC="${BIN_DIR}/rustc"
export CARGO="${BIN_DIR}/cargo"
export TMPDIR="${TMP_DIR}"
export PATH="${BIN_DIR}:${PATH}"

if [ -n "${HOST_LINKER_WRAPPER:-}" ]; then
  export MIRI_EXEC_ROOT="${EXEC_ROOT}"
  export "${HOST_LINKER_ENV_VAR}=${EXEC_ROOT}/${HOST_LINKER_WRAPPER}"
fi

if [ -n "${MIRI_TARGET_JSON:-}" ]; then
  MIRI_TARGET="${EXEC_ROOT}/${MIRI_TARGET_JSON}"
fi

"${BIN_DIR}/cargo" miri setup --target="${MIRI_TARGET}"
