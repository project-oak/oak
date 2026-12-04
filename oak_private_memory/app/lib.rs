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

// Enclave stdout and stderr leave the TCB; see `ENCLAVE_LOGGING` in main.rs.
#![deny(clippy::dbg_macro, clippy::print_stdout, clippy::print_stderr)]

use std::net::SocketAddr;

use serde::{Deserialize, Serialize};

pub mod admission;
mod context;
mod db_client;
mod dek;
mod dek_rotation;
pub mod drain;
mod handler;
pub mod meminfo;
mod packing;
mod persistence_worker;
pub mod service;
#[cfg(test)]
mod test_util;

pub use persistence_worker::{PersistenceQueue, PersistenceTracker, run_persistence_service};

/// The trusted sever configuration.
#[derive(Serialize, Deserialize, Debug, Clone)]
#[serde(deny_unknown_fields)]
pub struct ApplicationConfig {
    pub database_service_host: SocketAddr,

    /// Maximum database size in bytes. Default: 512 MB.
    #[serde(default = "default_max_database_size_bytes")]
    pub max_database_size_bytes: usize,

    /// Maximum gRPC decode message size in bytes. Default: 100 MB.
    #[serde(default = "default_max_grpc_decode_size_bytes")]
    pub max_grpc_decode_size_bytes: usize,

    /// Accepted but ignored: errors are always returned inside
    /// `SealedMemoryResponse.error` (as `google.rpc.Status`).
    ///
    /// The field is kept only so that a deployed config still setting it does
    /// not break startup — `ApplicationConfig` is `deny_unknown_fields` and
    /// `main.rs` panics on a parse failure, so removing it outright would
    /// crash-loop any server whose config has not been cleaned up yet. Delete
    /// it once no deployed config mentions it.
    #[serde(default)]
    pub default_error_propagation_in_response: bool,

    /// The blanket TTL for metadata in seconds. Default: 2 years + 1 day.
    #[serde(default = "default_blanket_ttl_seconds")]
    pub blanket_ttl_seconds: i64,

    /// The maximum allowed per-item TTL in seconds. Default: 2 years.
    #[serde(default = "default_max_memory_ttl_seconds")]
    pub max_memory_ttl_seconds: i64,

    /// When true, the embedding index uses 8-bit quantization, reducing
    /// index size with negligible recall loss. Default: false.
    #[serde(default)]
    pub enable_int8_embedding: bool,

    /// When non-empty, only memories whose `source.source_id` is in this
    /// list are accepted. Memories without a source or with an unlisted
    /// source_id are rejected with `InvalidArgument`.
    #[serde(default)]
    pub allowed_memory_sources: Vec<String>,

    /// Minimum available memory ratio (`MemAvailable` / `MemTotal`) required to
    /// accept new sessions. Rejects incoming session handshakes with
    /// `RESOURCE_EXHAUSTED` when available RAM drops below this ratio
    /// threshold, leaving headroom for already-open sessions. Default: 0.20
    /// (20% available, i.e. 80% RAM utilization).
    #[serde(default = "default_min_available_memory_ratio")]
    pub min_available_memory_ratio: f64,

    /// Minimum available memory ratio (`MemAvailable` / `MemTotal`) required to
    /// execute follow-up RPCs on already-open sessions. Rejects follow-up RPC
    /// calls in-band with `RESOURCE_EXHAUSTED` when available RAM drops below
    /// this ratio threshold. Must be in `(0.0, min_available_memory_ratio]`;
    /// out-of-range values are logged as errors and replaced at startup (see
    /// `admission::AdmissionController::new`) rather than failing startup.
    /// Default: 0.10 (10% available, i.e. 90% RAM utilization).
    #[serde(default = "default_request_min_available_memory_ratio")]
    pub request_min_available_memory_ratio: f64,

    /// Maximum process map count (lines in `/proc/self/maps`) as a fraction of
    /// `vm.max_map_count`. Each session owns an Icing instance (~55-70 memory
    /// mappings), and the process crashes once `vm.max_map_count` is reached.
    /// New session handshakes are rejected with `RESOURCE_EXHAUSTED` once the
    /// map count reaches this fraction. Must be in (0.0, 1.0]. Default: 0.8.
    #[serde(default = "default_max_map_count_ratio")]
    pub max_map_count_ratio: f64,

    /// Maximum number of live sessions per enclave. New session handshakes
    /// are rejected with `RESOURCE_EXHAUSTED` once this many sessions are
    /// live (including closed sessions still waiting to be persisted). Must
    /// be greater than 0. Default: 1000.
    #[serde(default = "default_max_active_sessions")]
    pub max_active_sessions: usize,
}

fn default_max_active_sessions() -> usize {
    crate::admission::DEFAULT_MAX_ACTIVE_SESSIONS
}

fn default_max_map_count_ratio() -> f64 {
    crate::admission::DEFAULT_MAX_MAP_COUNT_RATIO
}

fn default_min_available_memory_ratio() -> f64 {
    crate::meminfo::DEFAULT_MIN_AVAILABLE_MEMORY_RATIO
}

fn default_request_min_available_memory_ratio() -> f64 {
    crate::meminfo::DEFAULT_REQUEST_MIN_AVAILABLE_MEMORY_RATIO
}

fn default_max_database_size_bytes() -> usize {
    oak_private_memory_database::database::MAX_DATABASE_SIZE
}

fn default_max_grpc_decode_size_bytes() -> usize {
    oak_private_memory_database::database::MAX_GRPC_DECODE_SIZE
}

pub use oak_private_memory_database::clock::{
    MAX_MEMORY_TTL_SECONDS, METADATA_BLANKET_TTL_SECONDS, SECONDS_PER_DAY, SECONDS_PER_YEAR,
};

fn default_blanket_ttl_seconds() -> i64 {
    METADATA_BLANKET_TTL_SECONDS
}

fn default_max_memory_ttl_seconds() -> i64 {
    MAX_MEMORY_TTL_SECONDS
}

/// A convenience trait to convert various error types into tonic::Status.
pub(crate) trait IntoTonicResult<T>
where
    Self: Sized,
{
    /// Convert the subject into a tonic::Result<T> with the given code and
    /// message.
    fn into_tonic_result(self, code: tonic::Code, message: &str) -> tonic::Result<T>;

    /// Convert the subject into a tonic::Result<T> with Internal code and
    /// provided message.
    fn into_internal_error(self, message: &str) -> tonic::Result<T> {
        self.into_tonic_result(tonic::Code::Internal, message)
    }

    /// Convert the subject into a tonic::Result<T> with InvalidArgument code
    /// and provided message.
    fn into_invalid_argument(self, message: &str) -> tonic::Result<T> {
        self.into_tonic_result(tonic::Code::InvalidArgument, message)
    }

    /// Convert the subject into a tonic::Result<T> with FailedPrecondition code
    /// and provided message.
    fn into_failed_precondition(self, message: &str) -> tonic::Result<T> {
        self.into_tonic_result(tonic::Code::FailedPrecondition, message)
    }
}

/// Provide conversions for all Result types.
impl<T, E: core::fmt::Debug> IntoTonicResult<T> for std::result::Result<T, E> {
    fn into_tonic_result(self, code: tonic::Code, message: &str) -> tonic::Result<T> {
        self.map_err(|e| tonic::Status::new(code, format!("{message}: {e:?}")))
    }
}

/// Provide conversions for Option types.
impl<T> IntoTonicResult<T> for Option<T> {
    fn into_tonic_result(self, code: tonic::Code, message: &str) -> tonic::Result<T> {
        self.ok_or_else(|| tonic::Status::new(code, message.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn application_config_rejects_unknown_fields() {
        let json = r#"{
            "database_service_host": "127.0.0.1:8080",
            "not_a_real_field": true
        }"#;
        let result = serde_json::from_str::<ApplicationConfig>(json);
        assert!(result.is_err(), "expected deserialization to fail for unknown field");
        let err = result.unwrap_err().to_string();
        assert!(
            err.contains("not_a_real_field"),
            "error should mention the unknown field, got: {err}"
        );
    }

    #[test]
    fn application_config_default_and_custom_memory_threshold() {
        let default_json = r#"{
            "database_service_host": "127.0.0.1:8080"
        }"#;
        let config = serde_json::from_str::<ApplicationConfig>(default_json).unwrap();
        assert_eq!(
            config.min_available_memory_ratio,
            crate::meminfo::DEFAULT_MIN_AVAILABLE_MEMORY_RATIO
        );
        assert_eq!(
            config.request_min_available_memory_ratio,
            crate::meminfo::DEFAULT_REQUEST_MIN_AVAILABLE_MEMORY_RATIO
        );

        let custom_json = r#"{
            "database_service_host": "127.0.0.1:8080",
            "min_available_memory_ratio": 0.25,
            "request_min_available_memory_ratio": 0.15
        }"#;
        let config = serde_json::from_str::<ApplicationConfig>(custom_json).unwrap();
        assert_eq!(config.min_available_memory_ratio, 0.25);
        assert_eq!(config.request_min_available_memory_ratio, 0.15);
    }

    #[test]
    fn application_config_default_and_custom_max_map_count_ratio() {
        let default_json = r#"{
            "database_service_host": "127.0.0.1:8080"
        }"#;
        let config = serde_json::from_str::<ApplicationConfig>(default_json).unwrap();
        assert_eq!(config.max_map_count_ratio, crate::admission::DEFAULT_MAX_MAP_COUNT_RATIO);

        let custom_json = r#"{
            "database_service_host": "127.0.0.1:8080",
            "max_map_count_ratio": 0.5
        }"#;
        let config = serde_json::from_str::<ApplicationConfig>(custom_json).unwrap();
        assert_eq!(config.max_map_count_ratio, 0.5);
    }

    #[test]
    fn application_config_default_and_custom_max_active_sessions() {
        let default_json = r#"{
            "database_service_host": "127.0.0.1:8080"
        }"#;
        let config = serde_json::from_str::<ApplicationConfig>(default_json).unwrap();
        assert_eq!(config.max_active_sessions, crate::admission::DEFAULT_MAX_ACTIVE_SESSIONS);
        assert_eq!(config.max_active_sessions, 1000);

        let custom_json = r#"{
            "database_service_host": "127.0.0.1:8080",
            "max_active_sessions": 500
        }"#;
        let config = serde_json::from_str::<ApplicationConfig>(custom_json).unwrap();
        assert_eq!(config.max_active_sessions, 500);
    }
}
