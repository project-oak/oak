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

#![cfg_attr(not(test), no_std)]

/// Sums a slice via pointer iteration to exercise valid `unsafe` under Miri.
pub fn sum_slice(xs: &[u32]) -> u32 {
    let mut acc = 0u32;
    let mut ptr = xs.as_ptr();
    // Safety: `ptr.add(xs.len())` stays within or one-past the slice
    // allocation.
    let end = unsafe { ptr.add(xs.len()) };
    while ptr != end {
        // Safety: `ptr != end`, so `ptr` points to a valid element within `xs`.
        acc = smoke_dep::add(acc, unsafe { *ptr });
        // Safety: `ptr < end`, so advancing by 1 stays within or one-past `xs`.
        ptr = unsafe { ptr.add(1) };
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sums_slice() {
        assert_eq!(sum_slice(&[1, 2, 3, 4]), 10);
    }

    #[test]
    fn sums_empty_slice() {
        assert_eq!(sum_slice(&[]), 0);
    }
}
