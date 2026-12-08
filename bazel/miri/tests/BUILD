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

load("@rules_rust//rust:defs.bzl", "rust_library", "rust_test")
load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//bazel:defs.bzl", "any_platform")
load("//bazel/miri:defs.bzl", "rust_miri_test")

package(
    default_visibility = ["//visibility:private"],
    licenses = ["notice"],
)

_HOSTED_PLATFORMS = any_platform([
    "@rules_rust//rust/platform:aarch64-apple-darwin",
    "@rules_rust//rust/platform:x86_64-unknown-linux-gnu",
])

rust_library(
    name = "smoke_dep",
    srcs = ["smoke_dep.rs"],
    edition = "2024",
    target_compatible_with = _HOSTED_PLATFORMS,
)

rust_library(
    name = "smoke_lib",
    srcs = ["smoke.rs"],
    edition = "2024",
    target_compatible_with = _HOSTED_PLATFORMS,
    deps = [":smoke_dep"],
)

rust_miri_test(
    name = "smoke_lib_miri_test",
    size = "small",
    crate = ":smoke_lib",
    shard_count = 2,
    target_compatible_with = _HOSTED_PLATFORMS,
)

rust_test(
    name = "smoke_env_test",
    srcs = ["smoke_miri_env.rs"],
    data = ["testdata/greeting.txt"],
    edition = "2024",
    env = {
        "MIRI_TEST_GREETING": "hello from miri",
    },
    tags = ["manual"],
    target_compatible_with = _HOSTED_PLATFORMS,
    deps = [":smoke_lib"],
)

rust_miri_test(
    name = "smoke_miri_test",
    size = "small",
    crate = ":smoke_env_test",
    miri_flags = ["-Zmiri-disable-isolation"],
    target_compatible_with = _HOSTED_PLATFORMS,
)

rust_test(
    name = "ub_test",
    srcs = ["ub.rs"],
    edition = "2024",
    tags = ["manual"],
    target_compatible_with = _HOSTED_PLATFORMS,
)

rust_miri_test(
    name = "ub_miri_check",
    size = "small",
    crate = ":ub_test",
    tags = ["manual"],
    target_compatible_with = _HOSTED_PLATFORMS,
)

sh_test(
    name = "ub_detection_test",
    size = "small",
    srcs = ["ub_detection_test.sh"],
    data = [":ub_miri_check"],
    env = {
        "MIRI_UB_RUNNER": "$(rootpath :ub_miri_check)",
    },
    tags = ["miri"],
    target_compatible_with = _HOSTED_PLATFORMS,
)
