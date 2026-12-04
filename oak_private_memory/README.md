# Private memory

This directory contains the source code of private memory.

## Build flavors

Everything the enclave writes to stdout or stderr leaves the TCB: the Oak
Containers system image forwards the guest journal to the untrusted host
launcher, which writes it to host logs. The enclave therefore has two builds,
both copied into the Kokoro artifacts by `just build-and-test-and-copy`:

| Bazel target      | Kokoro artifact                      | Logging |
| ----------------- | ------------------------------------ | ------- |
| `:bundle`         | `private_memory_enclave_app`         | None    |
| `:bundle_staging` | `private_memory_enclave_app_staging` | Enabled |

The release build turns off `log` output and panic messages, limits Icing native
logging to FATAL, and redirects stdout and stderr to `/dev/null` at startup, so
writes from C++ libraries and the Rust runtime are dropped too. Each first-party
enclave crate also denies `clippy::dbg_macro`, `clippy::print_stdout`, and
`clippy::print_stderr`. Only environments that accept the development signing
key should run the staging build, which has no GitHub transparent release
buildconfig. See `ENCLAVE_LOGGING` in `src/main.rs`.
