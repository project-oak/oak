"""Functions to set up the various rust-related dependencies."""

# This should be kept in sync with the value in flake.nix
# Chosen to match the current internal Rust nightly (go/current-rust-nightly)
# You'll likely need to update the sha256 hashes below as well.
RUST_NIGHTLY_DATE = "2026-11-19"

RUST_NIGHTLY_VERSION = "nightly/" + RUST_NIGHTLY_DATE

RUST_VERSIONS = [
    RUST_NIGHTLY_VERSION,
]

SUPPORTED_HOST_TRIPLES = [
    "x86_64-unknown-linux-gnu",
    "aarch64-apple-darwin",
]

# The instruction set the bare-metal targets are compiled for. Shared so that
# the Linux baseline in //oak_benchmarks can be built to match; a benchmark
# comparing the two is only meaningful if both were compiled the same way.
# The bare-metal toolchain appends -soft-float, which is a linking concern
# rather than an instruction set one and does not apply to hosted targets.
ENCLAVE_TARGET_FEATURES = "+sse,+sse2,+ssse3,+sse4.1,+sse4.2,+avx,+avx2,+rdrand,+aes,+pclmulqdq"

ENCLAVE_TARGET_CPU = "x86-64-v3"

SUPPORTED_TARGET_TRIPLES = [
    "x86_64-unknown-linux-gnu",
    "aarch64-apple-darwin",
    "x86_64-unknown-none",
    "wasm32-unknown-unknown",
    "wasm32-wasip2",
]

SUPPORTED_RUST_COMPONENTS = [
    "cargo",
    "clippy",
    "llvm-tools",
    "rust-std",
    "rustc",
    "rustfmt",
]

# Note: be careful here: if a key is *absent* from this map, rules_rust just
# assumes you don't want to verify that component, and will raise a warning but
# will not fail the build. So when updating verions.
# We have some backup checks to try to help make sure all keys are present.
RUST_SHA256S = {
    # Linux x86_64 Host
    "2026-11-19/cargo-nightly-x86_64-unknown-linux-gnu.tar.xz": "4455a1381f791013555bceb545298775b342c1701bbf9ce0f6b0d1415553b6a6",
    "2026-11-19/clippy-nightly-x86_64-unknown-linux-gnu.tar.xz": "b848afaa3221f9115857969bac038b79fa5b480d33c1612ba144e19da2831c17",
    "2026-11-19/llvm-tools-nightly-x86_64-unknown-linux-gnu.tar.xz": "ef9cc3579d05b40f1d81adb62472462d6661453e723f9c9f467d11461b604142",
    "2026-11-19/rust-std-nightly-x86_64-unknown-linux-gnu.tar.xz": "bbf6ebd1769e9f47990f9b1861ffd18cc6c3fa7a8c04f20d61128e2e0f67d535",
    "2026-11-19/rustc-nightly-x86_64-unknown-linux-gnu.tar.xz": "386eb7054ebead2afe21203e47da88784831688a22ad08b525fa8aafb48efdda",
    "2026-11-19/rustfmt-nightly-x86_64-unknown-linux-gnu.tar.xz": "4f1e379405b930d763bc9a23aa36d9b653b8f7b4a7e067a862c5098998b0a360",
    # macOS ARM64 Host
    "2026-11-19/cargo-nightly-aarch64-apple-darwin.tar.xz": "5b32d7f0466798832fb72a805b210602cb31b24c5444ca9737a9e40f4b7a58d8",
    "2026-11-19/clippy-nightly-aarch64-apple-darwin.tar.xz": "e8aef1cdb1f576ebee6713ac2ed6e1a455f5384dfec6765bf46e4600aba73389",
    "2026-11-19/llvm-tools-nightly-aarch64-apple-darwin.tar.xz": "01da7cd670235aacbe040bade68b6da6be75abc1ac2cea61db9a4cfb1291eac7",
    "2026-11-19/rust-std-nightly-aarch64-apple-darwin.tar.xz": "18ee29a1d520b63208cb99426865bac02072daefe512bc02dc20aa6fa0d8b534",
    "2026-11-19/rustc-nightly-aarch64-apple-darwin.tar.xz": "5f1c552c080a991839223b9466021de44ab63c53990374ed6170e513ce917346",
    "2026-11-19/rustfmt-nightly-aarch64-apple-darwin.tar.xz": "eeda17f91c31a6f45119c94ba8a7c572af5f4a49061d5060c34a1e3a66d9c202",
    # Target-only triples
    "2026-11-19/rust-std-nightly-wasm32-unknown-unknown.tar.xz": "107670899d2018f9e5cf1fafd2c41c5a915c410ab7670f6a67936dd545beebc7",
    "2026-11-19/rust-std-nightly-wasm32-wasip2.tar.xz": "3db349c8668c13975428eca648fe96c20abfc73e0abb4804a3861848c71078d6",
    "2026-11-19/rust-std-nightly-x86_64-unknown-none.tar.xz": "92a878671ed03ebbf49d67d08b4ec7d184fe67e528023dc3ae817bb791d9b07a",
}

# SHA-256 digests from
# https://static.rust-lang.org/dist/2026-11-19/channel-rust-nightly.toml
# under [pkg.miri-preview.target.*].
MIRI_SHA256S = {
    # Linux x86_64 Host
    "2026-11-19/miri-nightly-x86_64-unknown-linux-gnu.tar.xz": "2eb6748e2c0543e6dbc491e897d4bc6536ffdc772e4461bef692da41dbf41b25",
    # macOS ARM64 Host
    "2026-11-19/miri-nightly-aarch64-apple-darwin.tar.xz": "cbbc45b1bddd05fa25e47393661f8e37a925d8285a9c2adaacafca0aec8df6dc",
}

STDLIBS_SHA256 = "c2285c184a6410c29f37daaa8a013bb606f177c8430dbae466058dd6407ecf67"

# If updates change stdlib dependencies, you may need to update these. Hunt
# around in your bazel cache's `$BAZEL_CACHE/external/stdlibs/vendor` path to see what's available.
# Most likely you can just pick the latest one.
STDLIBS_DEPS_VERSIONS = {
    "cfg-if": "1.0.5",
    "libc": "0.2.191",
    "rustc-demangle": "0.1.28",
}

RUST_EDITION = "2024"
