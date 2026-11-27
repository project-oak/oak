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

use oak_private_memory_database::database::Database;
use sealed_memory_grpc_proto::oak::private_memory::sealed_memory_database_service_client::SealedMemoryDatabaseServiceClient;
use tonic::transport::Channel;
use zeroize::Zeroizing;

use crate::{admission::ActiveSessionGuard, persistence_worker::PersistTicket};

/// The state for each client connection.
pub struct UserSessionContext {
    pub dek: Zeroizing<Vec<u8>>,
    /// Key-encryption key from `KeySync`, kept in session RAM to unwrap a
    /// rotated DEK on rebase or wrap a new DEK during `RotateDek`.
    pub kek: Zeroizing<Vec<u8>>,
    pub uid: String,

    pub database: Database,
    // This is the opaque version string received when reading in the current
    // database. It should be provided to calls that will write the database
    // back, so that the version can be checked, to prevent data loss due to
    // concurrent database write-back.
    pub database_version: String,
    pub database_service_client: SealedMemoryDatabaseServiceClient<Channel>,
    /// When true, the database is not persisted when the session closes.
    pub disable_persistence_on_close: bool,
    /// Live-session guard for this session. The handler moves its guard here
    /// when handing the context to the persistence worker, so the session
    /// (and its Icing instance) keeps counting in `active_sessions` until the
    /// context is actually dropped.
    pub session_guard: Option<ActiveSessionGuard>,
    /// Set while the context is queued for the persistence worker with
    /// unpersisted changes; the worker closes it with the outcome.
    pub persist_ticket: Option<PersistTicket>,
}
