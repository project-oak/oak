#
# Copyright 2025 The Project Oak Authors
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

load("@oak//oak_containers/app_base:defs.bzl", "app_bundle")
load("@rules_cc//cc:cc_test.bzl", "cc_test")
load("@rules_rust//rust:defs.bzl", "rust_binary", "rust_library", "rust_test")

package(
    default_visibility = ["//visibility:public"],
    licenses = ["notice"],
)

rust_library(
    name = "private_memory_test_database_server_lib",
    srcs = [
        "test/database/lib.rs",
        "test/database/lock_state.rs",
        "test/database/service.rs",
    ],
    proc_macro_deps = ["@oak_crates_index//:async-trait"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak//oak_crypto",
        "@oak//oak_proto_rust",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:async-stream",
        "@oak_crates_index//:log",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:prost-types",
        "@oak_crates_index//:tokio",
        "@oak_crates_index//:tokio-stream",
        "@oak_crates_index//:tonic",
        "@pm_crates//:rand",
    ],
)

rust_test(
    name = "private_memory_test_database_server_lib_test",
    crate = ":private_memory_test_database_server_lib",
    target_compatible_with = ["@platforms//os:linux"],
)

rust_test(
    name = "private_memory_test",
    crate = ":private_memory_server_lib",
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "@oak_crates_index//:googletest",
        "@oak_crates_index//:tempfile",
    ],
)

rust_library(
    name = "attestation",
    srcs = ["src/attestation.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "@oak//oak_attestation_types",
        "@oak//oak_proto_rust",
        "@oak//oak_session",
        "@oak//oak_session/endorsed_evidence:oak_session_endorsed_evidence",
        "@oak_crates_index//:anyhow",
    ],
)

rust_library(
    name = "attestation_testing",
    testonly = True,
    srcs = ["src/attestation_testing.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "@oak//oak_attestation_types",
        "@oak//oak_attestation_verification_types",
        "@oak//oak_proto_rust",
        "@oak//oak_session",
        "@oak_crates_index//:anyhow",
    ],
)

rust_library(
    name = "encryption",
    srcs = ["src/encryption.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "@oak_crates_index//:anyhow",
        "@pm_crates//:aes-gcm-siv",
    ],
)

rust_test(
    name = "encryption_test",
    crate = ":encryption",
    target_compatible_with = ["@platforms//os:linux"],
)

rust_library(
    name = "log",
    srcs = ["src/log.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "//src/icing",
        "@oak_crates_index//:env_logger",
        "@oak_crates_index//:log",
    ],
)

rust_library(
    name = "metrics",
    srcs = ["src/metrics.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "//proto:sealed_memory_rust_proto",
        "//src/icing",
        "@oak//oak_containers/agent:oak_containers_agent",
        "@oak_crates_index//:lazy_static",
        "@oak_crates_index//:opentelemetry",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:tonic",
    ],
)

rust_test(
    name = "metrics_test",
    crate = ":metrics",
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":metrics_testing",
    ],
)

rust_library(
    name = "metrics_testing",
    testonly = True,
    srcs = ["src/metrics_testing.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "@oak_crates_index//:opentelemetry",
        "@oak_crates_index//:opentelemetry_sdk",
    ],
)

rust_library(
    name = "external_db_client",
    srcs = ["src/external_db_client.rs"],
    proc_macro_deps = [
        "@oak_crates_index//:async-trait",
    ],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":log",
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:futures",
        "@oak_crates_index//:opentelemetry",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:prost-types",
        "@oak_crates_index//:tonic",
        "@pm_crates//:rand",
    ],
)

rust_library(
    name = "session_binder",
    srcs = ["src/session_binder.rs"],
    proc_macro_deps = [
        "@oak_crates_index//:async-trait",
    ],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "//proto:sealed_memory_rust_proto",
        "@oak//oak_proto_rust",
        "@oak//oak_proto_rust/grpc",
        "@oak//oak_session",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:p256",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:rand",
        "@oak_crates_index//:rand_core",
        "@oak_crates_index//:serde",
        "@oak_crates_index//:tonic",
    ],
)

rust_library(
    name = "private_memory_server_lib",
    srcs = [
        "src/lib.rs",
    ],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":encryption",
        ":external_db_client",
        ":log",
        ":metrics",
        ":session_binder",
        "//app",
        "//database",
    ],
)

rust_library(
    name = "client",
    srcs = ["src/client.rs"],
    proc_macro_deps = [
        "@oak_crates_index//:async-trait",
    ],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":log",
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak//oak_proto_rust",
        "@oak//oak_session",
        "@oak//oak_session/tls/rust:oak_session_tls",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:futures",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:tonic",
        "@oak_crates_index//:zeroize",
    ],
)

_PRIVATE_MEMORY_SERVER_DEPS = [
    ":attestation",
    ":private_memory_server_lib",
    "//database",
    "@oak//oak_sdk/containers:oak_sdk_containers",
    "@oak//oak_session",
    "@oak_crates_index//:anyhow",
    "@oak_crates_index//:log",
    "@oak_crates_index//:nix",
    "@oak_crates_index//:serde_json",
    "@oak_crates_index//:tokio",
]

# Release enclave binary: emits no logs, because enclave stdout and stderr reach
# the untrusted host. Imported into google3 and endorsed with the prod key.
rust_binary(
    name = "private_memory_server",
    srcs = ["src/main.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = _PRIVATE_MEMORY_SERVER_DEPS,
)

rust_test(
    name = "private_memory_server_test",
    args = ["--test-threads=1"],
    crate = ":private_memory_server",
    target_compatible_with = ["@platforms//os:linux"],
)

# Staging enclave binary: identical to the release binary, but with logging.
# Only for environments that use the development signing key.
rust_binary(
    name = "private_memory_server_staging",
    srcs = ["src/main.rs"],
    crate_features = ["enclave_logging"],
    crate_name = "private_memory_server",
    target_compatible_with = ["@platforms//os:linux"],
    deps = _PRIVATE_MEMORY_SERVER_DEPS,
)

cc_test(
    name = "icing_porting_test",
    srcs = ["test/icing_porting_test.cc"],
    copts = ["-std=c++23"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "@com_google_googletest//:gtest_main",
        "@icing",
    ],
)

rust_library(
    name = "private_memory_test_utils",
    testonly = True,
    srcs = ["test/test_utils.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":attestation_testing",
        ":private_memory_server_lib",
        ":private_memory_test_database_server_lib",
        "//app",
        "//database",
        "@oak//oak_containers/launcher:lib",
        "@oak//oak_session",
        "@oak//oak_session/tls/rust:oak_session_tls",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:env_logger",
        "@oak_crates_index//:prost-types",
        "@oak_crates_index//:serde_json",
        "@oak_crates_index//:tokio",
        "@oak_crates_index//:which",
        "@rules_rust//tools/runfiles",
    ],
)

rust_library(
    name = "server_e2e_test_lib",
    testonly = True,
    srcs = ["test/e2e_test.rs"],
    data = [
        ":bundle",
        "@oak_containers_kernel//file",
        "@oak_containers_stage0//file",
        "@oak_containers_stage1//file",
        "@oak_containers_system_image//file",
    ],
    proc_macro_deps = ["@oak_crates_index//:async-trait"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":client",
        ":private_memory_server_lib",
        ":private_memory_test_database_server_lib",
        ":private_memory_test_utils",
        "//app",
        "//database",
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak//oak_client",
        "@oak//oak_client/tonic:oak_client_tonic",
        "@oak//oak_crypto",
        "@oak//oak_file_utils",
        "@oak//oak_proto_rust",
        "@oak//oak_proto_rust/grpc",
        "@oak//oak_session",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:env_logger",
        "@oak_crates_index//:futures",
        "@oak_crates_index//:futures-util",
        "@oak_crates_index//:log",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:prost-types",
        "@oak_crates_index//:serde_json",
        "@oak_crates_index//:tokio",
        "@oak_crates_index//:tonic",
    ],
)

rust_test(
    name = "session_binder_test",
    srcs = ["test/session_binder_test.rs"],
    proc_macro_deps = ["@oak_crates_index//:async-trait"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":private_memory_server_lib",
        "//proto:sealed_memory_rust_proto",
        "@oak//oak_session",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:tokio",
    ],
)

rust_test(
    name = "server_e2e_test",
    crate = ":server_e2e_test_lib",
    # Tracking: b/5034099
    flaky = True,
    target_compatible_with = ["@platforms//os:linux"],
)

rust_test(
    name = "server_e2e_test_containers",
    crate = ":server_e2e_test_lib",
    env = {"OAK_E2E_BACKEND": "container"},
    # Disabled for now as it is blocking CI
    # Tracking: b/5034099
    flaky = True,
    tags = [
        "manual",
        "requires-kvm",
    ],
    target_compatible_with = ["@platforms//os:linux"],
)

rust_test(
    name = "client_test",
    srcs = ["test/client_test.rs"],
    proc_macro_deps = ["@oak_crates_index//:async-trait"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":attestation_testing",
        ":client",
        ":metrics_testing",
        ":private_memory_server_lib",
        ":private_memory_test_database_server_lib",
        ":private_memory_test_utils",
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak//oak_client",
        "@oak//oak_client/tonic:oak_client_tonic",
        "@oak//oak_crypto",
        "@oak//oak_proto_rust",
        "@oak//oak_proto_rust/grpc",
        "@oak//oak_session",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:env_logger",
        "@oak_crates_index//:futures",
        "@oak_crates_index//:futures-util",
        "@oak_crates_index//:log",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:prost-types",
        "@oak_crates_index//:serde_json",
        "@oak_crates_index//:tokio",
        "@oak_crates_index//:tonic",
    ],
)

rust_test(
    name = "external_db_client_test",
    srcs = ["test/external_db_client_test.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        ":external_db_client",
        ":private_memory_test_database_server_lib",
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:futures",
        "@oak_crates_index//:prost-types",
        "@oak_crates_index//:tokio",
        "@oak_crates_index//:tokio-stream",
        "@oak_crates_index//:tonic",
    ],
)

rust_test(
    name = "search_test",
    srcs = ["test/search_test.rs"],
    target_compatible_with = ["@platforms//os:linux"],
    deps = [
        "//database",
        "//proto:sealed_memory_rust_proto",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:env_logger",
        "@oak_crates_index//:googletest",
        "@oak_crates_index//:log",
        "@oak_crates_index//:prost-types",
    ],
)

rust_test(
    name = "tls_client_test",
    srcs = ["test/tls_client_test.rs"],
    data = ["@oak//oak_session/tls/testing:test_keys"],
    deps = [
        ":client",
        ":metrics_testing",
        ":private_memory_server_lib",
        ":private_memory_test_utils",
        "//proto:sealed_memory_rust_proto",
        "//proto/grpc:sealed_memory_grpc_proto",
        "@oak//oak_session/tls/rust:oak_session_tls",
        "@oak_crates_index//:anyhow",
        "@oak_crates_index//:futures",
        "@oak_crates_index//:prost",
        "@oak_crates_index//:rustls-pki-types",
        "@oak_crates_index//:tokio",
        "@oak_crates_index//:tonic",
        "@rules_rust//tools/runfiles",
    ],
)

_BUNDLE_EXTRA_MOUNTS = ["""
    {
        "destination": "/tmp",
        "type": "tmpfs",
        "source": "tmpfs",
        "options": [
            "nosuid",
            "nodev",
            "mode=1777",
            "size=90%"
        ]
    }
"""]

_BUNDLE_PROCESS_RLIMITS = [
    '{"type":"RLIMIT_NOFILE","hard":524288,"soft":524288}',
]

# Release bundle (no logging), published as `private_memory_enclave_app`.
app_bundle(
    name = "bundle",
    binary = ":private_memory_server",
    extra_mounts = _BUNDLE_EXTRA_MOUNTS,
    process_rlimits = _BUNDLE_PROCESS_RLIMITS,
)

# Staging bundle (logging), published as `private_memory_enclave_app_staging`.
app_bundle(
    name = "bundle_staging",
    binary = ":private_memory_server_staging",
    extra_mounts = _BUNDLE_EXTRA_MOUNTS,
    process_rlimits = _BUNDLE_PROCESS_RLIMITS,
)
