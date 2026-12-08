#
# Copyright 2024 The Project Oak Authors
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
load("//bazel:defs.bzl", "any_platform")
load("//bazel/miri:defs.bzl", "rust_miri_test")

package(
    default_visibility = ["//:internal"],
    licenses = ["notice"],
)

rust_library(
    name = "oak_core",
    srcs = glob(["src/**"]),
    target_compatible_with = any_platform([
        "//:x86_64-linux-setting",
        "//:x86_64-none-setting",
        "//:x86_64-none-no_avx-setting",
    ]),
    deps = [
        "@oak_crates_index//:getrandom",
        "@oak_crates_index//:lock_api",
        "@oak_crates_index//:spinning_top",
    ],
)

rust_test(
    name = "oak_core_tests",
    crate = ":oak_core",
    target_compatible_with = ["@platforms//os:linux"],
)

rust_miri_test(
    name = "oak_core_miri_test",
    size = "small",
    crate = ":oak_core_tests",
    miri_flags = ["-Zmiri-disable-isolation"],
    test_args = [
        "--skip=timer::tests::",
    ],
)
