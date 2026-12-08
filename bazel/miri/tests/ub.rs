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

#[inline(never)]
unsafe fn write_both(a: *mut u32, b: *mut u32) {
    // Safety: intentional aliasing UB for negative Miri verification.
    let r1 = unsafe { &mut *a };
    // Safety: intentional aliasing UB for negative Miri verification.
    let r2 = unsafe { &mut *b };
    *r1 = 1;
    *r2 = 2;
    let _ = *r1;
}

#[test]
fn triggers_stacked_borrows_ub() {
    let mut x = 0u32;
    let ptr: *mut u32 = &mut x;
    let p1 = std::hint::black_box(ptr);
    let p2 = std::hint::black_box(ptr);
    // Safety: intentional aliasing UB for negative Miri verification.
    unsafe { write_both(p1, p2) };
}
