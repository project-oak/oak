//
// Copyright 2022 The Project Oak Authors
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

//! C `libm` exports backed by the `libm` crate for bare-metal enclaves.
//!
//! `//third_party/llvm_libc` intentionally omits `libm.a` from its static
//! outputs, so any unexported C math symbol referenced by C/C++ enclave code
//! would otherwise resolve to Rust's prebuilt `+soft-float` `compiler_builtins`
//! (mismatching Clang's SSE2 `%xmm0` ABI). Exporting the standard `f32`/`f64`
//! entrypoints here under Oak's `-soft-float,+sse,+sse2,+avx` enclave toolchain
//! ensures every C/C++ math call uses the matching hard-float ABI.

/// Generates `#[unsafe(no_mangle)] pub extern "C"` wrappers that forward each
/// listed C math symbol to the identically named function in the `libm` crate.
///
/// The macro takes the C signature first (either 1-argument or 2-argument),
/// followed by a colon and the list of symbol names to export:
///
/// - `export_libm!(fn(f64) -> f64: sqrt, floor);` expands to:
///   `#[unsafe(no_mangle)] pub extern "C" fn sqrt(x: f64) -> f64 {
///   libm::sqrt(x) }` (and the same for `floor`).
/// - `export_libm!(fn(f64, f64) -> f64: pow);` expands to:
///   `#[unsafe(no_mangle)] pub extern "C" fn pow(x: f64, y: f64) -> f64 {
///   libm::pow(x, y) }`
macro_rules! export_libm {
    (fn($ty:ty) -> $ret:ty: $($name:ident),+ $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name(x: $ty) -> $ret {
                libm::$name(x)
            }
        )+
    };
    (fn($ty1:ty, $ty2:ty) -> $ret:ty: $($name:ident),+ $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            pub extern "C" fn $name(x: $ty1, y: $ty2) -> $ret {
                libm::$name(x, y)
            }
        )+
    };
}

// Single-precision C math entrypoints.
export_libm!(fn(f32) -> f32: ceilf, cosf, expf, expm1f, logf, roundf, sinf, sqrtf, tanhf);
export_libm!(fn(f32, f32) -> f32: fmaxf, fminf, fmodf, powf);

// Double-precision C math entrypoints.
export_libm!(fn(f64) -> f64:
    acos, acosh, asin, asinh, atan, atanh, cbrt, ceil, cos, cosh, exp, expm1, fabs, floor, log,
    log10, log1p, log2, round, sin, sinh, sqrt, tan, tanh, trunc
);
export_libm!(fn(f64, f64) -> f64: atan2, fmax, fmin, fmod, hypot, pow);

// Exported directly rather than via `export_libm!` because the `libm` crate
// does not provide `lrint`, requiring forwarding to `libm::rint` with a cast.
#[unsafe(no_mangle)]
pub extern "C" fn lrint(x: f64) -> core::ffi::c_long {
    libm::rint(x) as core::ffi::c_long
}
