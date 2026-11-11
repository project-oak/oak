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

//! Utilities for end-to-end testing of the Oak Private Memory server.
//!
//! This module provides tools to start the server in different environments
//! (host-based or container-based) and manage its lifecycle during tests.

use std::{
    net::{IpAddr, Ipv4Addr, SocketAddr},
    sync::{Arc, Mutex},
    time::SystemTime,
};

use anyhow::Result;
use oak_containers_launcher::{Args, Launcher, QemuParams, QemuVmType, TrustedApplicationAddress};
pub use oak_private_memory_database::clock::{Clock, SystemClock, system_time_to_timestamp};
use oak_private_memory_database::database::{MAX_DATABASE_SIZE, MAX_GRPC_DECODE_SIZE};
use oak_session::config::SessionConfig;
use oak_session_tls::OakSessionTlsServerContext;
pub use private_memory_server_lib::app::{MAX_MEMORY_TTL_SECONDS, METADATA_BLANKET_TTL_SECONDS};
use private_memory_server_lib::{
    app,
    app::{ApplicationConfig, PersistenceQueue, run_persistence_service},
    metrics::Metrics,
};
use private_memory_test_database_server_lib::service::SealedMemoryDatabaseServiceTestImpl;
use runfiles::Runfiles;
use tokio::{net::TcpListener, sync::watch};

/// Initializes logging for tests if it hasn't been initialized already.
fn init_logging() {
    let _ = env_logger::builder().is_test(true).try_init();
}

/// Starts a test database server on a random available port.
///
/// Returns the bound socket address and a handle to the spawned task.
pub async fn start_test_database() -> Result<(SocketAddr, tokio::task::JoinHandle<Result<()>>)> {
    start_test_database_with_service(Arc::default()).await
}

/// Like [`start_test_database`], but serves `service`, which the test can then
/// control (e.g. to hold a write).
pub async fn start_test_database_with_service(
    service: Arc<SealedMemoryDatabaseServiceTestImpl>,
) -> Result<(SocketAddr, tokio::task::JoinHandle<Result<()>>)> {
    let db_addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0);
    let db_listener = TcpListener::bind(db_addr).await?;
    let db_addr = db_listener.local_addr()?;
    let db_handle =
        tokio::spawn(private_memory_test_database_server_lib::service::serve(db_listener, service));
    Ok((db_addr, db_handle))
}

/// Starts the Private Memory server in the current process (host mode)
/// with default configuration.
///
/// This function spins up the main application service, a test database
/// service, and the persistence worker.
///
/// Returns the server address and join handles for the spawned tasks.
pub async fn start_server() -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_config(default_test_application_config, None).await
}

/// Starts the Private Memory server in host mode with an optional custom clock.
///
/// If no clock is provided, the standard [`SystemClock`] is used.
pub async fn start_server_with_clock(
    clock: Option<Arc<dyn Clock>>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_config(default_test_application_config, clock).await
}

/// Starts the Private Memory server in host mode with a custom
/// `ApplicationConfig`.
///
/// `config_fn` receives the database address and returns the desired
/// `ApplicationConfig`. Use [`default_test_application_config`] for the
/// standard test configuration.
pub async fn start_server_with_config(
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    clock: Option<Arc<dyn Clock>>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_metrics(
        config_fn,
        clock,
        private_memory_server_lib::metrics::get_global_metrics(),
    )
    .await
}

/// Like [`start_server_with_config`], but the server and persistence worker
/// record into `metrics` instead of the global metrics singleton, so tests can
/// read the recorded values back.
pub async fn start_server_with_metrics(
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    clock: Option<Arc<dyn Clock>>,
    metrics: Arc<Metrics>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_session_config_factory(
        config_fn,
        clock,
        Arc::new(attestation_testing::dummy_server_session_config),
        metrics,
    )
    .await
}

/// Returns a memory info reader that always reports all memory as available.
///
/// The server rejects new sessions once RAM utilization exceeds 80%, so tests
/// that don't exercise memory admission control use this instead of the real
/// `/proc/meminfo`, which would make them depend on how loaded the host is.
pub fn ample_memory_reader() -> app::meminfo::MemInfoReader {
    Arc::new(|| Ok(app::meminfo::MemoryInfo { total_bytes: 1 << 30, available_bytes: 1 << 30 }))
}

/// Like [`start_server_with_metrics`], but the server creates the config of
/// each Noise session with `session_config_factory`.
pub async fn start_server_with_session_config_factory(
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    clock: Option<Arc<dyn Clock>>,
    session_config_factory: Arc<dyn Fn() -> SessionConfig + Send + Sync>,
    metrics: Arc<Metrics>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_meminfo_reader(
        config_fn,
        clock,
        session_config_factory,
        ample_memory_reader(),
        metrics,
    )
    .await
}

/// Like [`start_server_with_session_config_factory`], but uses `meminfo_reader`
/// to sample available memory so tests can change memory pressure while
/// sessions are open.
pub async fn start_server_with_meminfo_reader(
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    clock: Option<Arc<dyn Clock>>,
    session_config_factory: Arc<dyn Fn() -> SessionConfig + Send + Sync>,
    meminfo_reader: app::meminfo::MemInfoReader,
    metrics: Arc<Metrics>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    init_logging();

    let (db_addr, db_handle) = start_test_database().await?;
    let (addr, server_handle, persistence_handle) =
        spawn_server(db_addr, config_fn, clock, session_config_factory, meminfo_reader, metrics)
            .await?;
    Ok((addr, server_handle, db_handle, persistence_handle))
}

/// Starts the Private Memory server in host mode with default configuration,
/// on the test database at `db_addr`, which other servers may share.
///
/// Returns the server address and join handles for the server and the
/// persistence worker.
pub async fn start_server_with_database(
    db_addr: SocketAddr,
) -> Result<(SocketAddr, tokio::task::JoinHandle<Result<()>>, tokio::task::JoinHandle<()>)> {
    init_logging();

    spawn_server(
        db_addr,
        default_test_application_config,
        None,
        Arc::new(attestation_testing::dummy_server_session_config),
        ample_memory_reader(),
        private_memory_server_lib::metrics::get_global_metrics(),
    )
    .await
}

/// Spawns the server and its persistence worker, on the test database at
/// `db_addr`.
async fn spawn_server(
    db_addr: SocketAddr,
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    clock: Option<Arc<dyn Clock>>,
    session_config_factory: Arc<dyn Fn() -> SessionConfig + Send + Sync>,
    meminfo_reader: app::meminfo::MemInfoReader,
    metrics: Arc<Metrics>,
) -> Result<(SocketAddr, tokio::task::JoinHandle<Result<()>>, tokio::task::JoinHandle<()>)> {
    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0);
    let listener = TcpListener::bind(addr).await?;
    let addr = listener.local_addr()?;

    let application_config = config_fn(db_addr);

    let (persistence, persistence_rx) = PersistenceQueue::new();
    let persistence_join_handle =
        tokio::spawn(run_persistence_service(persistence_rx, metrics.clone()));

    let clock = clock.unwrap_or_else(|| Arc::new(SystemClock));

    Ok((
        addr,
        tokio::spawn(app::service::create_with_meminfo_reader(
            listener,
            application_config,
            metrics,
            persistence,
            session_config_factory,
            None, // TLS not configured in tests
            clock,
            meminfo_reader,
        )),
        persistence_join_handle,
    ))
}

/// Returns the default `ApplicationConfig` for tests, pointing at the given
/// database address.
pub fn default_test_application_config(db_addr: SocketAddr) -> ApplicationConfig {
    ApplicationConfig {
        database_service_host: db_addr,
        max_database_size_bytes: MAX_DATABASE_SIZE,
        max_grpc_decode_size_bytes: MAX_GRPC_DECODE_SIZE,
        default_error_propagation_in_response: false,
        blanket_ttl_seconds: METADATA_BLANKET_TTL_SECONDS,
        max_memory_ttl_seconds: MAX_MEMORY_TTL_SECONDS,
        enable_int8_embedding: false,
        allowed_memory_sources: vec![],
        min_available_memory_ratio: app::meminfo::DEFAULT_MIN_AVAILABLE_MEMORY_RATIO,
        request_min_available_memory_ratio:
            app::meminfo::DEFAULT_REQUEST_MIN_AVAILABLE_MEMORY_RATIO,
        max_map_count_ratio: app::admission::DEFAULT_MAX_MAP_COUNT_RATIO,
        max_active_sessions: app::admission::DEFAULT_MAX_ACTIVE_SESSIONS,
    }
}

/// Starts the Private Memory server in host mode with optional TLS context.
///
/// If a TLS server context is provided, the server will accept both Noise
/// and TLS sessions. If `None`, TLS sessions will return `UNIMPLEMENTED`.
pub async fn start_server_with_tls(
    tls_server_context: Option<Arc<OakSessionTlsServerContext>>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_tls_and_metrics(
        tls_server_context,
        default_test_application_config,
        private_memory_server_lib::metrics::get_global_metrics(),
    )
    .await
}

/// Like [`start_server_with_tls`], but builds the `ApplicationConfig` with
/// `config_fn`, and the server and persistence worker record into `metrics`
/// instead of the global metrics singleton.
pub async fn start_server_with_tls_and_metrics(
    tls_server_context: Option<Arc<OakSessionTlsServerContext>>,
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    metrics: Arc<Metrics>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    start_server_with_tls_and_meminfo_reader(
        tls_server_context,
        config_fn,
        ample_memory_reader(),
        metrics,
    )
    .await
}

/// Like [`start_server_with_tls_and_metrics`], but uses `meminfo_reader` to
/// sample available memory.
pub async fn start_server_with_tls_and_meminfo_reader(
    tls_server_context: Option<Arc<OakSessionTlsServerContext>>,
    config_fn: fn(SocketAddr) -> ApplicationConfig,
    meminfo_reader: app::meminfo::MemInfoReader,
    metrics: Arc<Metrics>,
) -> Result<(
    SocketAddr,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<Result<()>>,
    tokio::task::JoinHandle<()>,
)> {
    init_logging();

    let (db_addr, db_handle) = start_test_database().await?;

    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::UNSPECIFIED), 0);
    let listener = TcpListener::bind(addr).await?;
    let addr = listener.local_addr()?;

    let application_config = config_fn(db_addr);

    let (persistence, persistence_rx) = PersistenceQueue::new();
    let persistence_join_handle =
        tokio::spawn(run_persistence_service(persistence_rx, metrics.clone()));

    Ok((
        addr,
        tokio::spawn(app::service::create_with_meminfo_reader(
            listener,
            application_config,
            metrics,
            persistence,
            std::sync::Arc::new(attestation_testing::dummy_server_session_config),
            tls_server_context,
            Arc::new(SystemClock),
            meminfo_reader,
        )),
        db_handle,
        persistence_join_handle,
    ))
}

/// Starts the Private Memory server inside an Oak Container (container mode).
///
/// This function launches a QEMU VM running the Oak Containers system image and
/// the Private Memory enclave application. It also starts a local test database
/// service and configures QEMU to forward traffic to it.
///
/// Returns the enclave URL, a handle to the database service, the VM
/// launcher, and a receiver for QEMU exit notifications.
pub async fn start_container_server() -> Result<(
    String,                              // Enclave URL
    tokio::task::JoinHandle<Result<()>>, // DB handle
    Launcher,
    watch::Receiver<Option<std::process::ExitStatus>>, // QEMU exit receiver
)> {
    let (db_addr, db_handle) = start_test_database().await?;
    let db_port = db_addr.port();

    // Host IP for the enclave in default network mode.
    let host_ip = Ipv4Addr::new(10, 0, 2, 100);
    let application_config = ApplicationConfig {
        database_service_host: SocketAddr::new(IpAddr::V4(host_ip), db_port),
        max_database_size_bytes: MAX_DATABASE_SIZE,
        max_grpc_decode_size_bytes: MAX_GRPC_DECODE_SIZE,
        default_error_propagation_in_response: false,
        blanket_ttl_seconds: METADATA_BLANKET_TTL_SECONDS,
        max_memory_ttl_seconds: MAX_MEMORY_TTL_SECONDS,
        enable_int8_embedding: false,
        allowed_memory_sources: vec![],
        min_available_memory_ratio: app::meminfo::DEFAULT_MIN_AVAILABLE_MEMORY_RATIO,
        request_min_available_memory_ratio:
            app::meminfo::DEFAULT_REQUEST_MIN_AVAILABLE_MEMORY_RATIO,
        max_map_count_ratio: app::admission::DEFAULT_MAX_MAP_COUNT_RATIO,
        max_active_sessions: app::admission::DEFAULT_MAX_ACTIVE_SESSIONS,
    };
    let application_config_bytes = serde_json::to_vec(&application_config)?;

    let vmm_binary = which::which("qemu-system-x86_64").expect("could not find qemu path");
    let r = Runfiles::create().unwrap();
    let system_image = runfiles::rlocation!(r, "oak_containers_system_image/file/downloaded")
        .expect("could not find system image");
    let stage0_binary = runfiles::rlocation!(r, "oak_containers_stage0/file/downloaded")
        .expect("could not find stage0 binary");
    let kernel = runfiles::rlocation!(r, "oak_containers_kernel/file/downloaded")
        .expect("could not find kernel");
    let initrd = runfiles::rlocation!(r, "oak_containers_stage1/file/downloaded")
        .expect("could not find initrd");
    let container_bundle =
        runfiles::rlocation!(r, "_main/bundle.tar").expect("could not find container bundle");

    let args = Args {
        system_image,
        container_bundle,
        application_config: application_config_bytes,
        extra_guest_to_host_ports: vec![db_port],
        qemu_params: QemuParams {
            vmm_binary,
            stage0_binary,
            kernel,
            initrd,
            memory_size: Some("8G".to_owned()),
            num_cpus: 2,
            ramdrive_size: 3_000_000,
            telnet_console: None,
            virtio_guest_cid: None,
            pci_passthrough: None,
            vm_type: QemuVmType::Default,
        },
        communication_channel: oak_containers_launcher::ChannelType::Network,
    };

    let mut launcher = Launcher::create(args).await?;
    let exit_rx = launcher.subscribe_exit();
    let enclave_addr = match launcher.get_trusted_app_address().await? {
        TrustedApplicationAddress::Network(addr) => addr,
        _ => anyhow::bail!("Expected network address"),
    };

    Ok((format!("http://{enclave_addr}"), db_handle, launcher, exit_rx))
}

/// Represents the active test backend and its associated resources.
#[allow(clippy::large_enum_variant)]
pub enum TestBackend {
    /// Server is running as a local task in the host process.
    Host {
        server_handle: tokio::task::JoinHandle<Result<()>>,
        db_handle: tokio::task::JoinHandle<Result<()>>,
        persistence_handle: tokio::task::JoinHandle<()>,
    },
    /// Server is running inside a QEMU VM.
    Container { launcher: Launcher, db_handle: tokio::task::JoinHandle<Result<()>> },
}

/// A unified context for end-to-end tests that abstracts over the execution
/// environment.
///
/// It uses the `OAK_E2E_BACKEND` environment variable to determine whether to
/// start the server in `host` mode (default) or `container` mode.
///
/// In container mode, a background watchdog task automatically panics the test
/// if QEMU exits unexpectedly. The watchdog is cancelled during [`teardown`].
pub struct TestContext {
    /// The base URL of the running server.
    pub url: String,
    /// The specific backend handles for the current session.
    pub backend: TestBackend,
    /// Background task that panics if QEMU exits unexpectedly (container mode
    /// only).
    guard_handle: Option<tokio::task::JoinHandle<()>>,
}

impl TestContext {
    /// Sets up a new test environment by starting the server in the appropriate
    /// mode.
    pub async fn setup() -> Result<Self> {
        if std::env::var("OAK_E2E_BACKEND").as_deref() == Ok("container") {
            let (url, db_handle, launcher, mut exit_rx) = start_container_server().await?;
            let guard_handle = tokio::spawn(async move {
                let _ = exit_rx.changed().await;
                panic!("QEMU exited unexpectedly: {:?}", *exit_rx.borrow());
            });
            Ok(Self {
                url,
                backend: TestBackend::Container { launcher, db_handle },
                guard_handle: Some(guard_handle),
            })
        } else {
            let (addr, server_handle, db_handle, persistence_handle) = start_server().await?;
            Ok(Self {
                url: format!("http://{}", addr),
                backend: TestBackend::Host { server_handle, db_handle, persistence_handle },
                guard_handle: None,
            })
        }
    }

    /// Sets up a new test environment with a custom clock.
    ///
    /// Note: Custom clocks are currently only supported in `host` mode. In
    /// `container` mode, the custom clock is ignored and the server uses
    /// the VM's system time.
    pub async fn setup_with_clock(clock: Arc<dyn Clock>) -> Result<Self> {
        if std::env::var("OAK_E2E_BACKEND").as_deref() == Ok("container") {
            // MockClock is ignored in container mode
            Self::setup().await
        } else {
            let (addr, server_handle, db_handle, persistence_handle) =
                start_server_with_clock(Some(clock)).await?;
            Ok(Self {
                url: format!("http://{}", addr),
                backend: TestBackend::Host { server_handle, db_handle, persistence_handle },
                guard_handle: None,
            })
        }
    }

    /// Returns true if the server is running in host mode.
    pub fn is_host(&self) -> bool {
        matches!(self.backend, TestBackend::Host { .. })
    }

    /// Cleans up the test environment, ensuring that the server and any
    /// associated VMs are properly terminated.
    pub async fn teardown(self) {
        // Abort the watchdog before killing QEMU to avoid a spurious panic.
        if let Some(handle) = self.guard_handle {
            handle.abort();
        }
        if let TestBackend::Container { mut launcher, .. } = self.backend {
            launcher.kill().await;
        }
    }
}

/// A mock implementation of the [`Clock`] trait that returns a fixed,
/// controllable time.
pub struct MockClock {
    /// The current time stored in the mock.
    pub time: Arc<Mutex<SystemTime>>,
}

impl MockClock {
    /// Creates a new mock clock initialized to the given time.
    pub fn new(time: SystemTime) -> Self {
        Self { time: Arc::new(Mutex::new(time)) }
    }

    /// Updates the time returned by this clock.
    pub fn set_time(&self, time: SystemTime) {
        let mut guard = self.time.lock().unwrap();
        *guard = time;
    }
}

impl Clock for MockClock {
    /// Returns the current mock time.
    fn now(&self) -> SystemTime {
        let guard = self.time.lock().unwrap();
        *guard
    }
}
