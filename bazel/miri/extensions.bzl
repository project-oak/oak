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

"""Module extension for downloading Miri binaries matching Oak's Rust nightly."""

load("@bazel_tools//tools/build_defs/repo:http.bzl", "http_archive")
load("//bazel/rust:defs.bzl", "MIRI_SHA256S", "RUST_NIGHTLY_DATE", "SUPPORTED_HOST_TRIPLES")

_HOST_REPO_NAMES = {
    "x86_64-unknown-linux-gnu": "miri_linux_x86_64",
    "aarch64-apple-darwin": "miri_darwin_aarch64",
}

_MIRI_BUILD_FILE = """\
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "miri",
    srcs = ["bin/miri"],
)

filegroup(
    name = "cargo_miri",
    srcs = ["bin/cargo-miri"],
)
"""

def _miri_impl(_ctx):
    for triple in SUPPORTED_HOST_TRIPLES:
        if triple not in _HOST_REPO_NAMES:
            fail("Missing Miri repository name mapping for host triple '{}'.".format(triple))
        repo_name = _HOST_REPO_NAMES[triple]
        archive = "{}/miri-nightly-{}.tar.xz".format(RUST_NIGHTLY_DATE, triple)
        http_archive(
            name = repo_name,
            build_file_content = _MIRI_BUILD_FILE,
            sha256 = MIRI_SHA256S[archive],
            strip_prefix = "miri-nightly-{triple}/miri-preview".format(triple = triple),
            urls = ["https://static.rust-lang.org/dist/" + archive],
        )

miri = module_extension(
    implementation = _miri_impl,
)
