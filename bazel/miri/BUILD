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

load("//bazel:defs.bzl", "any_platform")
load(":sysroot.bzl", "miri_host_tools", "miri_sysroot")

_HOSTED_PLATFORMS = any_platform([
    "@rules_rust//rust/platform:aarch64-apple-darwin",
    "@rules_rust//rust/platform:x86_64-unknown-linux-gnu",
])

package(
    default_visibility = ["//visibility:public"],
    licenses = ["notice"],
)

exports_files([
    "sysroot_setup.sh",
    "test_runner.sh.tpl",
])

filegroup(
    name = "miri_bin",
    srcs = select({
        "@rules_rust//rust/platform:aarch64-apple-darwin": ["@miri_darwin_aarch64//:miri"],
        "@rules_rust//rust/platform:x86_64-unknown-linux-gnu": ["@miri_linux_x86_64//:miri"],
        "//conditions:default": [],
    }),
    target_compatible_with = _HOSTED_PLATFORMS,
)

filegroup(
    name = "cargo_miri_bin",
    srcs = select({
        "@rules_rust//rust/platform:aarch64-apple-darwin": ["@miri_darwin_aarch64//:cargo_miri"],
        "@rules_rust//rust/platform:x86_64-unknown-linux-gnu": ["@miri_linux_x86_64//:cargo_miri"],
        "//conditions:default": [],
    }),
    target_compatible_with = _HOSTED_PLATFORMS,
)

miri_host_tools(
    name = "host_tools",
    target_compatible_with = _HOSTED_PLATFORMS,
)

miri_sysroot(
    name = "miri_sysroot",
    cargo_miri = ":cargo_miri_bin",
    cargo_toml = "@stdlibs//:library/Cargo.toml",
    library_srcs = "@stdlibs//:library_srcs",
    miri = ":miri_bin",
    target_compatible_with = _HOSTED_PLATFORMS,
)
