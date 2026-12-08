//
// Copyright 2026 The Project Oak Authors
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
//

#[test]
fn runs_under_miri_with_env_and_data() {
    assert!(std::hint::black_box(cfg!(miri)), "expected execution under Miri");
    assert_eq!(smoke_lib::sum_slice(&[10, 20, 30]), 60);
    assert_eq!(std::env::var("MIRI_TEST_GREETING").unwrap(), "hello from miri");

    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("testdata/greeting.txt");
    let greeting = std::fs::read_to_string(path).unwrap();
    assert_eq!(greeting.trim(), "hello from miri");
}
