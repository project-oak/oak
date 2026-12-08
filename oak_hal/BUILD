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
load("//bazel:defs.bzl", "any_platform")
load("//bazel/miri:defs.bzl", "rust_miri_test")

package(
    default_visibility = ["//:internal"],
    licenses = ["notice"],
)

rust_library(
    name = "oak_hal",
    srcs = glob(["src/**"]),
    target_compatible_with = any_platform([
        "//:x86_64-none-setting",
        "//:x86_64-none-no_avx-setting",
        "//:x86_64-linux-setting",  # Needed for unit testing.
    ]),
    deps = [
        "//oak_linux_boot_params",
        "@oak_crates_index//:x86_64",
    ],
)

rust_test(
    name = "oak_hal_test",
    size = "small",
    crate = ":oak_hal",
    target_compatible_with = [
        "//:x86_64-linux-setting",
    ],
    deps = [
        "@oak_crates_index//:googletest",
    ],
)

rust_miri_test(
    name = "oak_hal_miri_test",
    size = "small",
    crate = ":oak_hal_test",
)
