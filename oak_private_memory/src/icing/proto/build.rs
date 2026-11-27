//
// Copyright 2025 The Project Oak Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

use std::path::PathBuf;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let proto_srcs = std::env::var("ICING_PROTO_SRCS").expect("missing ICING_PROTO_SRCS");
    let all_protos: Vec<PathBuf> = proto_srcs.split_whitespace().map(PathBuf::from).collect();
    let proto_root = all_protos
        .iter()
        .find_map(|p| p.to_str()?.strip_suffix("icing/proto/document.proto").map(PathBuf::from))
        .expect("missing icing/proto/document.proto in ICING_PROTO_SRCS");

    prost_build::Config::new()
        .compile_protos(&all_protos, &[proto_root])
        .expect("proto compilation failed");

    Ok(())
}
