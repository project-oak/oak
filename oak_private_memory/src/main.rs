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
//

// Enclave stdout and stderr leave the TCB, so the enclave must never print to
// them directly. See `ENCLAVE_LOGGING`.
#![deny(clippy::dbg_macro, clippy::print_stdout, clippy::print_stderr)]

use std::{
    net::{IpAddr, Ipv4Addr, SocketAddr},
    os::fd::{AsRawFd, IntoRawFd},
    process::ExitCode,
};

use anyhow::Context;
use oak_sdk_containers::{OrchestratorClient, default_orchestrator_channel};
use private_memory_server_lib::{
    app::{PersistenceQueue, run_persistence_service},
    log::{debug, error},
};
use tokio::net::TcpListener;

const ENCLAVE_APP_PORT: u16 = 8080;

/// Whether this build of the enclave emits logs.
///
/// Everything the enclave writes to stdout or stderr leaves the TCB:
/// `oak-syslogd` forwards the guest journal to the untrusted host launcher,
/// which writes it to host logs. Only the `private_memory_server_staging`
/// binary (crate feature `enclave_logging`, endorsed with the development
/// signing key) enables logs. The default release binary turns off `log`
/// output and panic messages, limits Icing native logging to FATAL, and points
/// stdout and stderr at `/dev/null`, so that writes from C++ libraries and
/// the Rust runtime don't reach the host either.
const ENCLAVE_LOGGING: bool = cfg!(feature = "enclave_logging");

fn install_panic_hook(enclave_logging: bool) {
    if enclave_logging {
        let default_hook = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            private_memory_server_lib::metrics::record_global_panic();
            default_hook(info);
        }));
    } else {
        // The default hook prints the panic message, which may contain user
        // data, to stderr.
        std::panic::set_hook(Box::new(|_| {
            private_memory_server_lib::metrics::record_global_panic();
        }));
    }
}

fn main() -> ExitCode {
    if !ENCLAVE_LOGGING {
        // Fail closed: without the redirect, any code in the process could
        // write to the host.
        if redirect_stdout_and_stderr_to_dev_null().is_err() {
            return ExitCode::FAILURE;
        }
    }
    install_panic_hook(ENCLAVE_LOGGING);
    private_memory_server_lib::log::init_logging(ENCLAVE_LOGGING);
    // Build the runtime after the panic hook is set, and log errors instead of
    // returning them from `main`, which would print them to stderr.
    let runtime = match tokio::runtime::Builder::new_multi_thread().enable_all().build() {
        Ok(runtime) => runtime,
        Err(err) => {
            error!("building tokio runtime: {err:?}");
            return ExitCode::FAILURE;
        }
    };
    match runtime.block_on(run()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            error!("exiting with error: {err:?}");
            ExitCode::FAILURE
        }
    }
}

async fn run() -> Result<(), Box<dyn std::error::Error>> {
    if ENCLAVE_LOGGING {
        log_tmp_mount();
    }

    let orchestrator_channel =
        default_orchestrator_channel().await.context("failed to create orchestrator channel")?;

    let mut orchestrator_client = OrchestratorClient::create(&orchestrator_channel);

    let session_binder =
        private_memory_server_lib::session_binder::OrchestratorSessionBinder::create_from_channel(
            &orchestrator_channel,
        )
        .await
        .context("failed to create session binder")?;

    let application_config_bytes = orchestrator_client
        .get_application_config()
        .await
        .context("failed to get application config")?;

    let application_config: private_memory_server_lib::app::ApplicationConfig =
        serde_json::from_slice(application_config_bytes.as_slice())
            .expect("Invalid application config");

    // Prefetch endorsed evidence (DICE chain) once at startup.
    let endorsed_evidence = orchestrator_client
        .get_endorsed_evidence()
        .await
        .context("failed to get endorsed evidence")?;

    let evidence = endorsed_evidence.evidence.context("missing evidence")?;
    let endorsements = endorsed_evidence.endorsements.context("missing endorsements")?;

    let session_config_factory = attestation::create_orchestrator_session_config_factory(
        evidence,
        endorsements,
        session_binder,
    );

    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), ENCLAVE_APP_PORT);
    let listener = TcpListener::bind(addr).await?;

    let metrics = private_memory_server_lib::metrics::get_global_metrics();
    let (persistence, persistence_rx) = PersistenceQueue::new();
    let persistence_join_handle =
        tokio::spawn(run_persistence_service(persistence_rx, metrics.clone()));

    let join_handle = tokio::spawn(private_memory_server_lib::app::service::create(
        listener,
        application_config,
        metrics,
        persistence,
        session_config_factory,
        None, // TLS not yet configured in production
        std::sync::Arc::new(oak_private_memory_database::clock::SystemClock),
    ));
    orchestrator_client.notify_app_ready().await.context("failed to notify that app is ready")?;
    debug!("Private memory is now serving!");
    join_handle.await??;

    persistence_join_handle.await?;

    debug!("Done!!");
    Ok(())
}

/// Replaces the stdout and stderr file descriptors with `/dev/null`.
fn redirect_stdout_and_stderr_to_dev_null() -> anyhow::Result<()> {
    let dev_null = std::fs::OpenOptions::new().write(true).open("/dev/null")?;
    let raw_fd = dev_null.as_raw_fd();
    for fd in [nix::libc::STDOUT_FILENO, nix::libc::STDERR_FILENO] {
        if raw_fd == fd {
            // `OpenOptions::open` sets `O_CLOEXEC`, and POSIX `dup2(fd, fd)` is
            // a no-op that would leave `FD_CLOEXEC` set.
            nix::fcntl::fcntl(fd, nix::fcntl::FcntlArg::F_SETFD(nix::fcntl::FdFlag::empty()))?;
        } else {
            nix::unistd::dup2(raw_fd, fd)?;
        }
    }
    // If stdout or stderr started closed, `open` may have returned fd 1 or 2;
    // dropping `dev_null` would close it again.
    if matches!(raw_fd, nix::libc::STDOUT_FILENO | nix::libc::STDERR_FILENO) {
        let _ = dev_null.into_raw_fd();
    }
    Ok(())
}

/// Logs the `/tmp` mount and its free space to verify the tmpfs mount.
fn log_tmp_mount() {
    if let Ok(mounts) = std::fs::read_to_string("/proc/mounts") {
        for line in mounts.lines().filter(|line| line.contains("/tmp")) {
            log::info!("tmp mount: {line}");
        }
    }
    if let Ok(output) = std::process::Command::new("df").arg("-h").arg("/tmp").output() {
        log::info!("tmp df: {}", String::from_utf8_lossy(&output.stdout));
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{
        Arc, Mutex,
        atomic::{AtomicBool, Ordering},
    };

    use super::*;

    static PROCESS_STATE_LOCK: Mutex<()> = Mutex::new(());

    type PanicHook = Box<dyn Fn(&std::panic::PanicHookInfo<'_>) + Sync + Send + 'static>;

    struct PanicHookGuard(Option<PanicHook>);

    impl Drop for PanicHookGuard {
        fn drop(&mut self) {
            if let Some(hook) = self.0.take() {
                std::panic::set_hook(hook);
            }
        }
    }

    #[test]
    fn redirect_keeps_stdout_and_stderr_open_when_stderr_started_closed() {
        let _guard = PROCESS_STATE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let saved_stdout = nix::unistd::dup(nix::libc::STDOUT_FILENO).unwrap();
        let saved_stderr = nix::unistd::dup(nix::libc::STDERR_FILENO).unwrap();
        let dev_null_stat = nix::sys::stat::stat("/dev/null").unwrap();

        let result = std::panic::catch_unwind(|| {
            // Simulate a launcher that started the process with stderr closed:
            // `open("/dev/null")` will reuse fd 2.
            nix::unistd::close(nix::libc::STDERR_FILENO).unwrap();
            redirect_stdout_and_stderr_to_dev_null().unwrap();

            for fd in [nix::libc::STDOUT_FILENO, nix::libc::STDERR_FILENO] {
                let flags = nix::fcntl::fcntl(fd, nix::fcntl::FcntlArg::F_GETFD)
                    .expect("fd must remain open after redirect");
                assert_eq!(flags, 0, "FD_CLOEXEC must be cleared on fd {fd}");
                let fd_stat = nix::sys::stat::fstat(fd).unwrap();
                assert_eq!(
                    (fd_stat.st_dev, fd_stat.st_ino, fd_stat.st_rdev),
                    (dev_null_stat.st_dev, dev_null_stat.st_ino, dev_null_stat.st_rdev),
                    "fd {fd} must point to /dev/null"
                );
            }
        });

        let _ = nix::unistd::dup2(saved_stdout, nix::libc::STDOUT_FILENO);
        let _ = nix::unistd::dup2(saved_stderr, nix::libc::STDERR_FILENO);
        let _ = nix::unistd::close(saved_stdout);
        let _ = nix::unistd::close(saved_stderr);
        if let Err(payload) = result {
            std::panic::resume_unwind(payload);
        }
    }

    #[test]
    fn release_panic_hook_records_global_panic_and_suppresses_previous_hook() {
        let _guard = PROCESS_STATE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _restore = PanicHookGuard(Some(std::panic::take_hook()));
        let previous_called = Arc::new(AtomicBool::new(false));
        let spy_called = previous_called.clone();
        std::panic::set_hook(Box::new(move |_| {
            spy_called.store(true, Ordering::SeqCst);
        }));
        install_panic_hook(false);

        let before = private_memory_server_lib::metrics::global_panic_count();
        let caught = std::panic::catch_unwind(|| panic!("synthetic test panic"));
        let after = private_memory_server_lib::metrics::global_panic_count();

        assert!(caught.is_err());
        assert_eq!(after, before + 1);
        assert!(!previous_called.load(Ordering::SeqCst));
    }

    #[test]
    fn staging_panic_hook_records_global_panic_and_chains_previous_hook() {
        let _guard = PROCESS_STATE_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        let _restore = PanicHookGuard(Some(std::panic::take_hook()));
        let previous_called = Arc::new(AtomicBool::new(false));
        let spy_called = previous_called.clone();
        std::panic::set_hook(Box::new(move |_| {
            spy_called.store(true, Ordering::SeqCst);
        }));
        install_panic_hook(true);

        let before = private_memory_server_lib::metrics::global_panic_count();
        let caught = std::panic::catch_unwind(|| panic!("synthetic staging panic"));
        let after = private_memory_server_lib::metrics::global_panic_count();

        assert!(caught.is_err());
        assert_eq!(after, before + 1);
        assert!(previous_called.load(Ordering::SeqCst));
    }
}
