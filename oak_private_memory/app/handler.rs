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
use std::{
    collections::{HashMap, hash_map},
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
};

use external_db_client::{BlobId, DataBlobHandler, MetadataBlobRead};
use log::{debug, error, info, warn};
use metrics::RequestMetricName;
use oak_private_memory_database::{
    IcingTempDir, MemoryId,
    clock::Clock,
    database::Database,
    encryption::decrypt_database,
    icing::{
        ConflictPolicy, DuplicateMemoryName, IcingDatabaseConfig, IcingMetaDatabase,
        IndexCorrupted, InvalidSearchQuery, PageToken, WriteConflict,
    },
};
use prost::Message;
use sealed_memory_grpc_proto::oak::private_memory::sealed_memory_database_service_client::SealedMemoryDatabaseServiceClient;
use sealed_memory_rust_proto::{oak::private_memory::sync_database_request, prelude::v1::*};
use tokio::{
    sync::{RwLockReadGuard, RwLockWriteGuard},
    time::Instant,
};
use tonic::transport::Channel;
use zeroize::Zeroizing;

use crate::{
    IntoTonicResult,
    admission::{ActiveSessionGuard, AdmissionController},
    context::UserSessionContext,
    db_client::SharedDbClient,
    dek_rotation,
    drain::{DrainController, SessionSlot},
    packing::ResponsePacking,
    persistence_worker::{self, PersistenceQueue},
};

/// How many times KeySync re-reads the stored DEK after failing to decrypt the
/// database, to follow rotations that commit between its reads.
const MAX_KEY_SYNC_DEK_SWITCHES: u32 = 2;

/// Why [`get_or_create_db`] failed. `Undecryptable` lets KeySync retry with a
/// freshly read DEK.
enum LoadDbError {
    Undecryptable(anyhow::Error),
    Status(tonic::Status),
}

impl From<tonic::Status> for LoadDbError {
    fn from(status: tonic::Status) -> Self {
        Self::Status(status)
    }
}

// The implementation for one active Oak Private Memory session.
// A new instances of this struct is created per-request.
pub struct SealedMemorySessionHandler {
    /// Shared with `DrainController`, which takes the context out at shutdown.
    session_context: Arc<SessionSlot>,
    db_client: Arc<SharedDbClient>,
    metrics: Arc<metrics::Metrics>,
    persistence: PersistenceQueue,
    clock: Arc<dyn Clock>,
    max_database_size_bytes: usize,
    blanket_ttl_seconds: i64,
    max_memory_ttl_seconds: i64,
    enable_int8_embedding: bool,
    allowed_memory_sources: Vec<String>,
    /// Set once the handler observes an unrecoverable `DATA_LOSS` failure so
    /// pipelined or concurrent requests (including `KeySync`) cannot populate a
    /// new session before the stream closes.
    session_terminated: AtomicBool,
    session_guard: Option<ActiveSessionGuard>,
    admission: Option<Arc<AdmissionController>>,
    drain: Option<Arc<DrainController>>,
}

impl Drop for SealedMemorySessionHandler {
    fn drop(&mut self) {
        let session_guard = self.session_guard.take();
        match self.session_context.try_write() {
            Ok(mut slot) => {
                if let Some(context) = slot.take() {
                    enqueue_on_close(&self.persistence, &self.metrics, context, session_guard);
                }
            }
            // Locked by a drain taking the context out (then nothing is left
            // to persist) or by a request this handler outlived. Persist
            // whatever is left once the lock is free.
            Err(_) => {
                let slot = self.session_context.clone();
                let persistence = self.persistence.clone();
                let metrics = self.metrics.clone();
                match tokio::runtime::Handle::try_current() {
                    Ok(runtime) => {
                        runtime.spawn(async move {
                            if let Some(context) = slot.write().await.take() {
                                enqueue_on_close(&persistence, &metrics, context, session_guard);
                            }
                        });
                    }
                    Err(e) => {
                        metrics.inc_persistence_enqueue_failures();
                        warn!("session context is locked and no runtime is available: {e}");
                    }
                }
            }
        }
    }
}

/// Queues a closed session for persistence, unless its client opted out.
fn enqueue_on_close(
    persistence: &PersistenceQueue,
    metrics: &metrics::Metrics,
    mut context: UserSessionContext,
    session_guard: Option<ActiveSessionGuard>,
) {
    if context.database.is_corrupted() {
        warn!("database index is corrupted; dropping session without persisting");
        return;
    }
    if context.disable_persistence_on_close {
        info!("persistence disabled for this session, skipping");
        return;
    }
    // The context (and its Icing instance) outlives its handler while it
    // waits in the persistence queue; keep it counted until then.
    context.session_guard = session_guard;
    info!("sending session context to persistence service");
    // Count the session before sending it, so that the worker can't dequeue
    // it before it's counted. The gauge may still briefly under-count if the
    // worker reads the queue length concurrently; it corrects itself at the
    // next enqueue or pickup.
    metrics.inc_db_persist_queue_size();
    if let Err(e) = persistence.enqueue(context) {
        metrics.dec_db_persist_queue_size();
        metrics.inc_persistence_enqueue_failures();
        warn!("failed to send session context to persistence service: {}", e);
    }
}

impl SealedMemorySessionHandler {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        metrics: Arc<metrics::Metrics>,
        persistence: PersistenceQueue,
        db_client: Arc<SharedDbClient>,
        clock: Arc<dyn Clock>,
        max_database_size_bytes: usize,
        blanket_ttl_seconds: i64,
        max_memory_ttl_seconds: i64,
        enable_int8_embedding: bool,
        allowed_memory_sources: Vec<String>,
    ) -> Self {
        Self {
            session_context: Default::default(),
            db_client,
            metrics,
            persistence,
            clock,
            max_database_size_bytes,
            blanket_ttl_seconds,
            max_memory_ttl_seconds,
            enable_int8_embedding,
            allowed_memory_sources,
            session_terminated: AtomicBool::new(false),
            session_guard: None,
            admission: None,
            drain: None,
        }
    }

    /// Attaches the admission-control guard for this session. It is released
    /// when the handler is dropped, or, if the session is persisted on close,
    /// when the persistence worker drops the session context.
    pub fn with_session_guard(mut self, session_guard: ActiveSessionGuard) -> Self {
        self.session_guard = Some(session_guard);
        self
    }

    /// Attaches the admission controller so follow-up RPCs on this session are
    /// gated by the memory threshold before executing.
    pub fn with_admission(mut self, admission: Arc<AdmissionController>) -> Self {
        self.admission = Some(admission);
        self
    }

    /// Registers this session with `drain`, which refuses its requests once a
    /// shutdown drain has started and takes its context out to persist it.
    pub fn with_drain_controller(mut self, drain: Arc<DrainController>) -> Self {
        drain.register(&self.session_context);
        self.drain = Some(drain);
        self
    }

    fn admit_request(&self) -> tonic::Result<()> {
        if let Some(drain) = &self.drain {
            drain.refuse_if_draining()?;
        }
        match &self.admission {
            Some(admission) => admission.admit_request(),
            None => Ok(()),
        }
    }

    pub async fn session_context(&self) -> RwLockWriteGuard<'_, Option<UserSessionContext>> {
        self.session_context.write().await
    }

    async fn session_context_read(&self) -> RwLockReadGuard<'_, Option<UserSessionContext>> {
        self.session_context.read().await
    }

    pub fn deserialize_request(&self, request_bytes: &[u8]) -> anyhow::Result<SealedMemoryRequest> {
        Ok(SealedMemoryRequest::decode(request_bytes)?)
    }

    pub fn serialize_response(&self, response: &SealedMemoryResponse) -> anyhow::Result<Vec<u8>> {
        Ok(response.encode_to_vec())
    }

    fn validate_expiration_timestamp(
        &self,
        expiration_timestamp: Option<&prost_types::Timestamp>,
    ) -> tonic::Result<()> {
        let expiration =
            expiration_timestamp.into_invalid_argument("expiration_timestamp must be set")?;

        let now_ts = oak_private_memory_database::clock::system_time_to_timestamp(self.clock.now());

        // Validate that the expiration timestamp is strictly in the future.
        if expiration.seconds < now_ts.seconds
            || (expiration.seconds == now_ts.seconds && expiration.nanos < now_ts.nanos)
        {
            return Err(tonic::Status::invalid_argument(
                "expiration_timestamp must be in the future",
            ));
        }

        // Add a consolidated buffer to accommodate potential clock drift.
        let clock_drift_buffer_seconds =
            oak_private_memory_database::clock::CLOCK_DRIFT_BUFFER_SECONDS;
        let max_expiration_seconds =
            now_ts.seconds + self.max_memory_ttl_seconds + clock_drift_buffer_seconds;

        if expiration.seconds > max_expiration_seconds
            || (expiration.seconds == max_expiration_seconds && expiration.nanos > now_ts.nanos)
        {
            let error_msg = if self.max_memory_ttl_seconds == crate::MAX_MEMORY_TTL_SECONDS {
                "expiration_timestamp cannot be more than 2 years in the future".to_string()
            } else {
                format!(
                    "expiration_timestamp cannot be more than {} seconds in the future",
                    self.max_memory_ttl_seconds
                )
            };
            return Err(tonic::Status::invalid_argument(error_msg));
        }

        Ok(())
    }

    /// Validates the memory's source.
    ///
    /// A `source` with a non-empty `source_id` is required when
    /// `memory.text_views` is non-empty or when `allowed_memory_sources` is
    /// configured. When `allowed_memory_sources` is non-empty, `source_id`
    /// must also appear in the allowlist. Returns `InvalidArgument` on failure.
    fn validate_memory_source(&self, memory: &Memory) -> tonic::Result<()> {
        if memory.text_views.as_ref().is_some_and(|tv| !tv.text_views.is_empty()) {
            let source = memory.source.as_ref().ok_or_else(|| {
                tonic::Status::invalid_argument(
                    "memory source is required when text_views is non-empty",
                )
            })?;

            if source.source_id.is_empty() {
                return Err(tonic::Status::invalid_argument("memory source_id must not be empty"));
            }
        }

        if self.allowed_memory_sources.is_empty() {
            return Ok(());
        }

        let source = memory.source.as_ref().ok_or_else(|| {
            tonic::Status::invalid_argument(
                "memory source is required when source allowlist is configured",
            )
        })?;

        if source.source_id.is_empty() {
            return Err(tonic::Status::invalid_argument("memory source_id must not be empty"));
        }

        if !self.allowed_memory_sources.contains(&source.source_id) {
            return Err(tonic::Status::invalid_argument(format!(
                "memory source_id '{}' is not in the allowed sources list",
                source.source_id
            )));
        }

        Ok(())
    }

    fn is_valid_key(key: &[u8]) -> bool {
        // Only support 256-bit key for now.
        key.len() == 32
    }

    // Memory related handlers

    pub async fn add_memory_handler(
        &self,
        request: AddMemoryRequest,
    ) -> tonic::Result<AddMemoryResponse> {
        let mut mutex_guard = self.session_context().await;
        let database =
            &mut mutex_guard.as_mut().into_failed_precondition("call key sync first")?.database;
        let memory = request.memory.into_invalid_argument("memory not set in AddMemoryRequest")?;

        if let Err(err) = self.validate_single_memory(&memory, database).await {
            let result = Err(err);
            self.discard_session_on_data_loss(&mut mutex_guard, &result);
            return result;
        }

        let result = database
            .add_memory(memory)
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to add memory"));
        self.discard_session_on_data_loss(&mut mutex_guard, &result);
        let memory_id = result?;
        Ok(AddMemoryResponse { id: memory_id.to_string() })
    }

    pub async fn add_memories_handler(
        &self,
        request: AddMemoriesRequest,
    ) -> tonic::Result<AddMemoriesResponse> {
        let mut mutex_guard = self.session_context().await;
        let database =
            &mut mutex_guard.as_mut().into_failed_precondition("call key sync first")?.database;

        // Pre-validate each memory; track per-item validation errors.
        let mut validated_memories: Vec<Option<Memory>> =
            Vec::with_capacity(request.memories.len());
        let mut validation_errors: Vec<Option<tonic::Status>> =
            Vec::with_capacity(request.memories.len());
        // Names claimed by earlier memories in this same batch, mapped to the
        // ID that claimed them. Nothing is written until the whole batch has
        // been validated, so `validate_single_memory` cannot see these.
        let mut claimed_names: HashMap<String, String> = HashMap::new();

        for memory in request.memories {
            let validation = match self.validate_single_memory(&memory, database).await {
                Ok(()) => Self::claim_memory_name(&memory, &mut claimed_names),
                Err(status) => Err(status),
            };
            match validation {
                Ok(()) => {
                    validated_memories.push(Some(memory));
                    validation_errors.push(None);
                }
                Err(status) if status.code() == tonic::Code::DataLoss => {
                    let result = Err(status);
                    self.discard_session_on_data_loss(&mut mutex_guard, &result);
                    return result;
                }
                Err(status) => {
                    validated_memories.push(None);
                    validation_errors.push(Some(status));
                }
            }
        }

        // Collect only validated memories for the batch call.
        let batch_memories: Vec<Memory> =
            validated_memories.iter().filter_map(|m| m.clone()).collect();

        let batch_results = database.add_memories(batch_memories).await;
        if database.is_corrupted() {
            let detail = batch_results
                .iter()
                .find_map(|r| {
                    r.as_ref()
                        .err()
                        .and_then(|e| e.chain().find_map(|c| c.downcast_ref::<IndexCorrupted>()))
                })
                .map(ToString::to_string)
                .unwrap_or_else(|| "icing index corrupted".to_string());
            let result = Err(tonic::Status::data_loss(format!("failed to add memories: {detail}")));
            self.discard_session_on_data_loss(&mut mutex_guard, &result);
            return result;
        }

        // Merge validation errors and batch results into final response.
        let mut batch_iter = batch_results.into_iter();
        let mut results = Vec::with_capacity(validated_memories.len());

        for (_validated, validation_err) in validated_memories.iter().zip(validation_errors) {
            if let Some(status) = validation_err {
                results.push(Self::make_add_memory_error_result(
                    status.code() as i32,
                    status.message(),
                ));
            } else {
                // validated is Some, so batch_iter must have a result.
                let batch_result = batch_iter.next().unwrap();
                match batch_result {
                    Ok(id) => {
                        results.push(add_memories_response::AddMemoryResult {
                            result: Some(add_memories_response::add_memory_result::Result::Id(id)),
                        });
                    }
                    Err(e) => {
                        let code = Self::anyhow_to_tonic_code(&e);
                        results
                            .push(Self::make_add_memory_error_result(code as i32, &e.to_string()));
                    }
                }
            }
        }

        Ok(AddMemoriesResponse { results })
    }

    fn make_add_memory_error_result(
        code: i32,
        message: &str,
    ) -> add_memories_response::AddMemoryResult {
        add_memories_response::AddMemoryResult {
            result: Some(add_memories_response::add_memory_result::Result::Error(
                sealed_memory_rust_proto::google::rpc::Status {
                    code,
                    message: message.to_string(),
                    details: vec![],
                },
            )),
        }
    }

    /// Maps an anyhow::Error to a tonic::Code by inspecting the error chain.
    fn anyhow_to_tonic_code(err: &anyhow::Error) -> tonic::Code {
        // Try downcasting to tonic::Status first.
        if let Some(status) = err.downcast_ref::<tonic::Status>() {
            return status.code();
        }
        let msg = err.to_string().to_lowercase();
        if msg.contains("not found") {
            tonic::Code::NotFound
        } else if msg.contains("size limit exceeded") {
            tonic::Code::ResourceExhausted
        } else {
            tonic::Code::Internal
        }
    }

    /// Validates a single memory for add_memories_handler.
    async fn validate_single_memory(
        &self,
        memory: &Memory,
        database: &Database,
    ) -> Result<(), tonic::Status> {
        self.validate_memory_source(memory)?;
        self.validate_expiration_timestamp(memory.expiration_timestamp.as_ref())?;

        if !memory.id.is_empty() {
            let existing_memory =
                database.get_memory_by_id(memory.id.clone(), &None).await.map_err(|e| {
                    self.db_error_to_status(e, "failed to check for existing memory by id")
                })?;
            if existing_memory.is_none() {
                return Err(tonic::Status::not_found(format!(
                    "memory id {} was not found. Memory id may only be set for update operations, not for new memories",
                    memory.id
                )));
            }
        }

        if !memory.name.is_empty() {
            let existing_memory =
                database.get_memory_by_name(&memory.name, &None).await.map_err(|e| {
                    self.latch_if_data_loss(Self::name_lookup_status(
                        e,
                        "failed to check for existing named memory",
                    ))
                })?;
            if let Some(existing_memory) = existing_memory
                && existing_memory.id != memory.id
            {
                return Err(tonic::Status::invalid_argument(format!(
                    "Existing memory with name {}, existing {} -> new {}",
                    memory.name, existing_memory.id, memory.id
                )));
            }
        }
        Ok(())
    }

    /// Reserves `memory`'s name for this batch, rejecting it if an earlier
    /// memory in the same batch already claimed that name.
    ///
    /// [`Self::validate_single_memory`] can only compare against memories that
    /// are already committed. Every memory in an `AddMemories` request is
    /// validated before any of them is written, so on its own that check lets a
    /// single request insert exactly the duplicates that the uniqueness rule
    /// exists to prevent.
    ///
    /// Two entries sharing a name *and* a non-empty ID are one document written
    /// twice rather than two memories competing for a name: indexing is keyed
    /// by memory ID, so the second write replaces the first and the name still
    /// resolves to a single memory. That mirrors the ID exemption in
    /// [`Self::validate_single_memory`]. An empty ID is always treated as
    /// distinct, because a fresh random ID is assigned per memory at insertion
    /// time, which would yield two documents rather than one.
    fn claim_memory_name(
        memory: &Memory,
        claimed_names: &mut HashMap<String, String>,
    ) -> Result<(), tonic::Status> {
        if memory.name.is_empty() {
            return Ok(());
        }
        match claimed_names.entry(memory.name.clone()) {
            hash_map::Entry::Occupied(claim) => {
                if memory.id.is_empty() || *claim.get() != memory.id {
                    return Err(tonic::Status::invalid_argument(format!(
                        "duplicate memory name {} in the same request, existing {} -> new {}",
                        memory.name,
                        claim.get(),
                        memory.id
                    )));
                }
                Ok(())
            }
            hash_map::Entry::Vacant(slot) => {
                slot.insert(memory.id.clone());
                Ok(())
            }
        }
    }

    pub async fn get_memories_handler(
        &self,
        request: GetMemoriesRequest,
    ) -> tonic::Result<GetMemoriesResponse> {
        let guard = self.session_context_read().await;
        let database = &guard.as_ref().into_failed_precondition("call key sync first")?.database;

        let page_token =
            PageToken::try_from(request.page_token).into_invalid_argument("invalid page token")?;
        let (memories, next_page_token) = database
            .get_memories_by_tag(&request.tag, &request.result_mask, request.page_size, page_token)
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to get memories by tag"))?;
        Ok(GetMemoriesResponse { memories, next_page_token: next_page_token.into() })
    }

    pub async fn get_memory_by_id_handler(
        &self,
        request: GetMemoryByIdRequest,
    ) -> tonic::Result<GetMemoryByIdResponse> {
        let guard = self.session_context_read().await;
        let database = &guard.as_ref().into_failed_precondition("call key sync first")?.database;

        let memory = database
            .get_memory_by_id(request.id, &request.result_mask)
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to get memory by id"))?;
        let success = memory.is_some();
        Ok(GetMemoryByIdResponse { memory, success })
    }

    pub async fn get_memories_by_id_handler(
        &self,
        request: GetMemoriesByIdRequest,
    ) -> tonic::Result<GetMemoriesByIdResponse> {
        let guard = self.session_context_read().await;
        let database = &guard.as_ref().into_failed_precondition("call key sync first")?.database;
        let (memories, not_found_ids) = database
            .get_memories_by_id(request.ids, &request.result_mask)
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to get memories by id"))?;
        Ok(GetMemoriesByIdResponse { memories, not_found_ids })
    }

    pub async fn get_memory_by_name_handler(
        &self,
        request: GetMemoryByNameRequest,
    ) -> tonic::Result<GetMemoryByNameResponse> {
        let guard = self.session_context_read().await;
        let database = &guard.as_ref().into_failed_precondition("call key sync first")?.database;
        let memory = database
            .get_memory_by_name(&request.name, &request.result_mask)
            .await
            .map_err(|e| {
                self.latch_if_data_loss(Self::name_lookup_status(e, "failed to get memory by name"))
            })?;
        let success = memory.is_some();
        Ok(GetMemoryByNameResponse { memory, success })
    }

    /// Converts a name-lookup failure into a `tonic::Status`.
    ///
    /// A duplicated name is not a server fault: the database is in a state the
    /// caller has to repair, and no retry will clear it. Reporting it as
    /// `Internal` invites clients to retry forever, so it is surfaced as
    /// `FailedPrecondition` with the conflicting ids in the message. The caller
    /// can delete all but one of them — `SearchMemories` with a name filter
    /// returns the same set with full contents. Everything else delegates to
    /// [`map_db_error`].
    fn name_lookup_status(err: anyhow::Error, context: &str) -> tonic::Status {
        match err.downcast_ref::<DuplicateMemoryName>() {
            Some(duplicate) => tonic::Status::failed_precondition(duplicate.to_string()),
            None => map_db_error(err, context),
        }
    }

    pub async fn reset_memory_handler(
        &self,
        _request: ResetMemoryRequest,
    ) -> tonic::Result<ResetMemoryResponse> {
        let mut mutex_guard = self.session_context().await;
        let database =
            &mut mutex_guard.as_mut().into_failed_precondition("call key sync first")?.database;

        let result = database
            .reset_memory()
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to reset memory"));
        self.discard_session_on_data_loss(&mut mutex_guard, &result);
        result?;
        Ok(ResetMemoryResponse { success: true, ..Default::default() })
    }

    async fn setup_user_session_context(
        &self,
        uid: String,
        mut dek: Zeroizing<Vec<u8>>,
        kek: Zeroizing<Vec<u8>>,
        key_derivation_info: KeyDerivationInfo,
        mut db_client: SealedMemoryDatabaseServiceClient<Channel>,
        disable_persistence_on_close: bool,
    ) -> tonic::Result<()> {
        let mut dek_switches = 0;
        let (database, database_version, initial_size) = loop {
            let decrypt_error = match get_or_create_db(
                &self.metrics,
                &mut db_client,
                &uid,
                &dek,
                self.clock.clone(),
                self.blanket_ttl_seconds,
                self.enable_int8_embedding,
            )
            .await
            {
                Ok(loaded) => break loaded,
                Err(LoadDbError::Status(status)) => return Err(status),
                Err(LoadDbError::Undecryptable(decrypt_error)) => decrypt_error,
            };
            // A concurrent rotation may have committed between KeySync's DEK
            // and metadata reads; re-read the stored DEK before counting a
            // failure.
            let rotated_dek = if dek_switches < MAX_KEY_SYNC_DEK_SWITCHES {
                let stored_dek = crate::dek::read_stored_dek(&mut db_client, &uid, &kek)
                    .await
                    .inspect_err(|e| {
                        error!(
                            "Failed to decrypt database ({decrypt_error:?}) and to re-read the \
                             stored DEK: {e:?}"
                        )
                    })
                    .into_internal_error("failed to re-read the stored DEK")?;
                (*stored_dek != *dek).then_some(stored_dek)
            } else {
                None
            };
            let Some(stored_dek) = rotated_dek else {
                error!(
                    "Failed to decrypt database after {dek_switches} DEK switches: \
                     {decrypt_error:?}"
                );
                self.metrics.inc_db_decryption_failures();
                return Err(decrypt_error).into_internal_error("failed to decrypt database");
            };
            info!("DEK rotated during key sync; retrying with the stored DEK");
            dek = stored_dek;
            dek_switches += 1;
        };

        let mut mutex_guard = self.session_context().await;
        if self.session_terminated.load(Ordering::Acquire) {
            return Err(Self::terminated_status());
        }
        let database = Database::new(
            database,
            dek.clone(),
            db_client.clone(),
            key_derivation_info,
            initial_size,
            self.blanket_ttl_seconds,
        )
        .with_max_size(self.max_database_size_bytes)
        .with_clock(self.clock.clone());

        *mutex_guard = Some(UserSessionContext {
            dek,
            kek,
            uid,
            database_service_client: db_client,
            database_version,
            database,
            disable_persistence_on_close,
            // Set by `Drop` when handed to the persistence worker; while the
            // handler is alive, the handler's guard covers this context.
            session_guard: None,
            persist_ticket: None,
        });
        Ok(())
    }

    pub async fn user_registration_handler(
        &self,
        request: UserRegistrationRequest,
    ) -> tonic::Result<UserRegistrationResponse> {
        if request.key_encryption_key.is_empty() {
            return Err(tonic::Status::invalid_argument(
                "key_encryption_key not set in UserRegistrationRequest",
            ));
        }
        if request.pm_uid.is_empty() {
            return Err(tonic::Status::invalid_argument(
                "pm_uid not set in UserRegistrationRequest",
            ));
        }
        let boot_strap_info = request.boot_strap_info.into_invalid_argument(
            "boot_strap_info (KeyDerivationInfo) not set in UserRegistrationRequest",
        )?;

        let key = Zeroizing::new(request.key_encryption_key);
        let uid = request.pm_uid;

        if !Self::is_valid_key(&key) {
            return Err(tonic::Status::invalid_argument(
                "Invalid key length in key_encryption_key: only 256-bit key is supported",
            ));
        }

        let mut db_client = self
            .db_client
            .get_or_connect()
            .await
            .into_internal_error("Failed to get DB client for bootstrap operation")?;

        if let Some(data_blob) = db_client
            .get_unencrypted_blob(&uid, true)
            .await
            .into_internal_error("Failed to get unencrypted blob")?
        {
            return self.decode_existing_user_registration(&data_blob);
        }

        // User does not exist.
        info!("registering new user");

        let (_dek, user_info_blob) =
            crate::dek::generate_wrapped_dek_blob(&uid, &key, boot_strap_info.clone())
                .into_internal_error("failed to encrypt data blob")?;

        if let Err(err) = db_client.add_unencrypted_blob(user_info_blob, None).await {
            // Another concurrent UserRegistration may have inserted the row
            // between our initial read and this insert-only write (returning
            // ALREADY_EXISTS, or ABORTED if the row was subsequently locked).
            // Re-read the winning row instead of failing or overwriting its
            // DEK.
            let raced_with_another_writer = err.downcast_ref::<tonic::Status>().is_some_and(|s| {
                matches!(s.code(), tonic::Code::AlreadyExists | tonic::Code::Aborted)
            });
            if raced_with_another_writer {
                let data_blob = db_client
                    .get_unencrypted_blob(&uid, true)
                    .await
                    .into_internal_error(
                        "Failed to get unencrypted blob after concurrent registration",
                    )?
                    .into_internal_error(
                        "Unencrypted blob missing after concurrent registration",
                    )?;
                return self.decode_existing_user_registration(&data_blob);
            }
            return Err(err).into_internal_error("Failed to write blobs");
        }

        info!("registered new user");
        // Registration deliberately does NOT establish a session context. The
        // client must call `KeySync` (which unwraps the DEK from the stored
        // blob) before issuing any memory operations. This keeps registration
        // and session establishment as separate, explicit steps.
        Ok(UserRegistrationResponse {
            status: user_registration_response::Status::Success.into(),
            key_derivation_info: Some(boot_strap_info),
        })
    }

    fn decode_existing_user_registration(
        &self,
        data_blob: &DataBlob,
    ) -> tonic::Result<UserRegistrationResponse> {
        let plain_text_info = PlainTextUserInfo::decode(&*data_blob.blob)
            .inspect_err(|_| self.metrics.inc_user_info_deserialization_failures())
            .into_internal_error("Failed to decode PlainTextUserInfo")?;
        let key_derivation_info = plain_text_info
            .key_derivation_info
            .clone()
            .into_internal_error("Empty key derivation info")?;

        info!("user is already registered");
        Ok(UserRegistrationResponse {
            status: user_registration_response::Status::UserAlreadyExists.into(),
            key_derivation_info: Some(key_derivation_info),
        })
    }

    pub async fn key_sync_handler(
        &self,
        request: KeySyncRequest,
    ) -> tonic::Result<KeySyncResponse> {
        if request.key_encryption_key.is_empty() || request.pm_uid.is_empty() {
            return Ok(KeySyncResponse { status: key_sync_response::Status::InvalidPmUid.into() });
        }
        let key = Zeroizing::new(request.key_encryption_key);
        let uid = request.pm_uid;
        if !Self::is_valid_key(&key) {
            return Ok(KeySyncResponse { status: key_sync_response::Status::InvalidKey.into() });
        }

        let disable_persistence_on_close =
            request.session_config.map(|c| c.disable_persistence_on_close).unwrap_or(false);

        let mut db_client = self
            .db_client
            .get_or_connect()
            .await
            .into_internal_error("Failed to get DB client for key sync")?;
        let key_derivation_info;
        let dek: Zeroizing<Vec<u8>>;

        if let Some(data_blob) = db_client
            .get_unencrypted_blob(&uid, true)
            .await
            .into_internal_error("Failed to get unencrypted blob")?
        {
            let plain_text_info = PlainTextUserInfo::decode(&*data_blob.blob)
                .inspect_err(|_| self.metrics.inc_user_info_deserialization_failures())
                .into_internal_error("Failed to decode PlainTextUserInfo")?;
            key_derivation_info = plain_text_info
                .key_derivation_info
                .clone()
                .into_internal_error("Empty key derivation info")?;
            let wrapped_dek = crate::dek::wrapped_dek(&plain_text_info)
                .into_internal_error("Empty wrapped dek")?;
            dek = match crate::dek::unwrap_dek(wrapped_dek, &key) {
                Ok(dek) => dek,
                Err(_) => {
                    self.metrics.inc_decrypt_dek_failures();
                    return Ok(KeySyncResponse {
                        status: key_sync_response::Status::InvalidKey.into(),
                    });
                }
            };
        } else {
            return Ok(KeySyncResponse { status: key_sync_response::Status::InvalidPmUid.into() });
        }

        self.setup_user_session_context(
            uid,
            dek,
            key,
            key_derivation_info,
            db_client,
            disable_persistence_on_close,
        )
        .await
        .map_err(|e| {
            if e.code() == tonic::Code::DataLoss {
                e
            } else {
                tonic::Status::internal(format!("Failed to setup user session context: {e:?}"))
            }
        })?;

        let cleanup_start_time = Instant::now();
        if let Err(e) = self.clean_expired_memories().await {
            // TODO: b/571198870 - not covered by a metric test: cleanup only
            // fails if icing fails to delete/search, and there is no icing
            // fault-injection hook to trigger that from a test.
            self.metrics.inc_db_cleanup_failures();
            if e.code() == tonic::Code::DataLoss {
                return Err(e);
            }
            warn!("Failed to clean expired memories during key sync: {}", e);
        }
        let elapsed = cleanup_start_time.elapsed();
        self.metrics.record_db_cleanup_latency(elapsed.as_millis() as u64);

        Ok(KeySyncResponse { status: key_sync_response::Status::Success.into() })
    }

    async fn clean_expired_memories(&self) -> tonic::Result<()> {
        info!("Cleaning up expired memories.");
        let mut mutex_guard = self.session_context().await;
        let database =
            &mut mutex_guard.as_mut().into_failed_precondition("failed to get database")?.database;

        let result = database
            .clean_expired_memories()
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to clean memories"));
        self.discard_session_on_data_loss(&mut mutex_guard, &result);
        let num_cleaned_memories = result?;
        self.metrics.record_db_cleanup_count(num_cleaned_memories);
        Ok(())
    }

    pub async fn search_memories_handler(
        &self,
        request: SearchMemoriesRequest,
    ) -> tonic::Result<SearchMemoriesResponse> {
        let guard = self.session_context_read().await;
        let database = &guard.as_ref().into_failed_precondition("call key sync first")?.database;

        let (memories, next_page_token) = database
            .search_memories(request)
            .await
            .map_err(|e| self.db_error_to_status(e, "searching memories"))?;
        let results =
            memories.into_iter().map(|m| SearchMemoriesResultItem { memory: Some(m) }).collect();
        Ok(SearchMemoriesResponse { results, next_page_token: next_page_token.into() })
    }

    pub async fn delete_memory_handler(
        &self,
        request: DeleteMemoryRequest,
    ) -> tonic::Result<DeleteMemoryResponse> {
        let mut mutex_guard = self.session_context().await;
        let database =
            &mut mutex_guard.as_mut().into_failed_precondition("call key sync first")?.database;

        let memory_ids: Vec<MemoryId> = request.ids.into_iter().collect();
        let result = database
            .delete_memories(memory_ids)
            .await
            .map_err(|e| self.db_error_to_status(e, "failed to delete memories"));
        self.discard_session_on_data_loss(&mut mutex_guard, &result);
        let not_found_ids = result?;
        Ok(DeleteMemoryResponse { success: true, not_found_ids, ..Default::default() })
    }

    pub async fn get_database_metrics_handler(
        &self,
        _request: GetDatabaseMetricsRequest,
    ) -> tonic::Result<GetDatabaseMetricsResponse> {
        let guard = self.session_context_read().await;
        let database = &guard.as_ref().into_failed_precondition("call key sync first")?.database;

        database
            .get_database_metrics()
            .map_err(|e| self.db_error_to_status(e, "failed to get database metrics"))
    }

    /// Handles a `SyncDatabaseRequest`.
    ///
    /// `FailOnWriteConflict` applies only to this RPC (background
    /// persist-on-close always uses `ConflictPolicy::Rebase`, so callers that
    /// cannot tolerate rebase-on-close across disconnects or sync failures
    /// should set `SessionConfig.disable_persistence_on_close = true`).
    pub async fn sync_database_handler(
        &self,
        request: SyncDatabaseRequest,
    ) -> tonic::Result<SyncDatabaseResponse> {
        let mut mutex_guard = self.session_context().await;
        let context = mutex_guard.as_mut().into_failed_precondition("call key sync first")?;
        let conflict_policy =
            match sync_database_request::ConflictHandling::try_from(request.conflict_handling) {
                Ok(sync_database_request::ConflictHandling::FailOnWriteConflict) => {
                    ConflictPolicy::FailOnWriteConflict
                }
                Ok(
                    sync_database_request::ConflictHandling::Unspecified
                    | sync_database_request::ConflictHandling::Rebase,
                ) => ConflictPolicy::Rebase,
                Err(_) => {
                    return Err(tonic::Status::invalid_argument(format!(
                        "unknown conflict_handling: {}",
                        request.conflict_handling
                    )));
                }
            };

        let result =
            persistence_worker::sync_persist_database(context, &self.metrics, conflict_policy)
                .await
                .map_err(sync_error_to_status);
        self.discard_session_on_data_loss(&mut mutex_guard, &result);
        result
    }

    /// Rotates the session's DEK. Drops the session without persisting it if
    /// the rotation fails with `DATA_LOSS`.
    pub async fn rotate_dek_handler(
        &self,
        _request: RotateDekRequest,
    ) -> tonic::Result<RotateDekResponse> {
        let mut mutex_guard = self.session_context().await;
        let result = dek_rotation::rotate_dek(mutex_guard.as_mut(), &self.metrics).await;
        self.discard_session_on_data_loss(&mut mutex_guard, &result);
        result
    }

    fn terminated_status() -> tonic::Status {
        tonic::Status::data_loss("session terminated after unrecoverable DATA_LOSS failure")
    }

    fn terminate_session(&self, session: &mut Option<UserSessionContext>) {
        self.session_terminated.store(true, Ordering::Release);
        if session.take().is_some() {
            warn!("Discarding session after unrecoverable DATA_LOSS failure");
        }
    }

    /// Latches termination and drops the session without persisting if `result`
    /// is `DATA_LOSS` (which indicates a corrupted or partially repointed index
    /// that must not be written to storage).
    fn discard_session_on_data_loss<T>(
        &self,
        session: &mut Option<UserSessionContext>,
        result: &tonic::Result<T>,
    ) {
        if matches!(result, Err(status) if status.code() == tonic::Code::DataLoss) {
            self.terminate_session(session);
        }
    }

    fn latch_if_data_loss(&self, status: tonic::Status) -> tonic::Status {
        if status.code() == tonic::Code::DataLoss {
            self.session_terminated.store(true, Ordering::Release);
        }
        status
    }

    /// Maps a database error to `tonic::Status`, immediately latching
    /// `session_terminated` on [`IndexCorrupted`] while the caller still holds
    /// its session lock guard.
    fn db_error_to_status(&self, err: anyhow::Error, context: &str) -> tonic::Status {
        self.latch_if_data_loss(map_db_error(err, context))
    }
}

fn map_db_error(err: anyhow::Error, context: &str) -> tonic::Status {
    if let Some(corrupted) = err.chain().find_map(|cause| cause.downcast_ref::<IndexCorrupted>()) {
        return tonic::Status::data_loss(format!("{context}: {corrupted}"));
    }
    if let Some(invalid) = err.chain().find_map(|cause| cause.downcast_ref::<InvalidSearchQuery>())
    {
        return tonic::Status::invalid_argument(format!("{context}: {invalid}"));
    }
    tonic::Status::internal(format!("{context}: {err:?}"))
}

const ERROR_DOMAIN: &str = "oak.private_memory";
const WRITE_CONFLICT_REASON: &str = "WRITE_CONFLICT";
const ROW_LOCKED_REASON: &str = "ROW_LOCKED";

/// Builds an `ABORTED` `tonic::Status` carrying a `google.rpc.ErrorInfo`
/// detail.
///
/// `tonic::Status` only exposes opaque `details: Bytes`, whereas
/// `make_error_response` populates `SealedMemoryResponse.error`
/// (`google.rpc.Status`). Packing `ErrorInfo` into a serialized
/// `google.rpc.Status` lets `sync_error_to_status` preserve structured reasons
/// across that boundary so clients can distinguish `WRITE_CONFLICT` (session
/// reset to head; safe to re-read on the same stream) from `ROW_LOCKED`
/// (uncommitted writes remain in session memory; must not be treated as head).
fn aborted_with_error_info(message: String, reason: &str) -> tonic::Status {
    let error_info = sealed_memory_rust_proto::google::rpc::ErrorInfo {
        reason: reason.to_string(),
        domain: ERROR_DOMAIN.to_string(),
        metadata: Default::default(),
    };
    let details = match prost_types::Any::from_msg(&error_info) {
        Ok(any) => vec![any],
        Err(e) => {
            warn!("failed to pack ErrorInfo into Any: {e}");
            vec![]
        }
    };
    let rpc_status = sealed_memory_rust_proto::google::rpc::Status {
        code: tonic::Code::Aborted as i32,
        message: message.clone(),
        details,
    };
    tonic::Status::with_details(tonic::Code::Aborted, message, rpc_status.encode_to_vec().into())
}

fn sync_error_to_status(error: anyhow::Error) -> tonic::Status {
    if let Some(corrupted) = error.chain().find_map(|cause| cause.downcast_ref::<IndexCorrupted>())
    {
        return tonic::Status::data_loss(format!("syncing database: {corrupted}"));
    }
    if let Some(conflict) = error.downcast_ref::<WriteConflict>() {
        return aborted_with_error_info(conflict.to_string(), WRITE_CONFLICT_REASON);
    }
    if error.is::<persistence_worker::RowLocked>() {
        return aborted_with_error_info(format!("syncing database: {error}"), ROW_LOCKED_REASON);
    }
    tonic::Status::internal(format!(
        "failed to sync all memories with the persistent database: {error:?}"
    ))
}

impl SealedMemorySessionHandler {
    /// Handles a serialized `SealedMemoryRequest` and returns the serialized
    /// `SealedMemoryResponse`.
    ///
    /// Follow-up requests are rejected in-band with `RESOURCE_EXHAUSTED` while
    /// the enclave is critically low on memory (see
    /// [`AdmissionController::admit_request`]), without closing the session.
    ///
    /// Unrecoverable `DATA_LOSS` failures discard the session without
    /// persisting, reject any further requests on this handler, and return
    /// `Err(status)` directly so callers terminate the gRPC stream instead of
    /// leaving the connection open.
    ///
    /// Records each failed request once in `rpc_failure_count`, so callers
    /// must not record the errors returned from here again.
    pub async fn handle(&self, request_bytes: &[u8]) -> tonic::Result<Vec<u8>> {
        let request = self.deserialize_request(request_bytes).map_err(|e| {
            let name = RequestMetricName::deserialization_failure();
            let status = tonic::Status::internal(format!("failed to deserialize request: {e}"));
            self.metrics.inc_requests(name.clone());
            self.metrics.record_failure(name, status.code());
            status
        })?;

        let request_id = request.request_id;

        let request_variant = match request.request {
            Some(v) => v,
            None => {
                let name = RequestMetricName::empty_request();
                self.metrics.inc_requests(name.clone());
                let status = tonic::Status::invalid_argument("The request is empty.");
                let code = status.code();
                let resp = Self::make_error_response(status, request_id);
                return self.serialize_and_record_outcome(name, &resp, Some(code));
            }
        };

        let metric_name = RequestMetricName::new_sealed_memory_request(&request_variant);
        self.metrics.inc_requests(metric_name.clone());

        let start_time = Instant::now();

        let result = if self.session_terminated.load(Ordering::Acquire) {
            drop(request_variant);
            Err(Self::terminated_status())
        } else {
            match self.admit_request() {
                Ok(()) => self.handle_request_variant(request_variant).await,
                Err(status) => {
                    // Free the decoded request right away: memory is critically
                    // low.
                    drop(request_variant);
                    Err(status)
                }
            }
        };

        let elapsed_time = start_time.elapsed().as_millis() as u64;
        self.metrics.record_latency(elapsed_time, metric_name.clone());

        let (mut response, error_code) = match result {
            Ok(resp) => (resp, None),
            Err(status) if status.code() == tonic::Code::DataLoss => {
                self.session_terminated.store(true, Ordering::Release);
                let mut mutex_guard = self.session_context().await;
                self.terminate_session(&mut mutex_guard);
                self.metrics.record_failure(metric_name, tonic::Code::DataLoss);
                return Err(status);
            }
            Err(status) => {
                let code = status.code();
                (Self::make_error_response(status, request_id), Some(code))
            }
        };

        response.request_id = request_id;

        self.serialize_and_record_outcome(metric_name, &response, error_code)
    }

    /// Serializes the `response` to a request counted under `name`, and
    /// records the request's failure, if any, exactly once: the serialization
    /// error if serialization fails, or else `error_code`, the code of the
    /// error that `response` carries.
    fn serialize_and_record_outcome(
        &self,
        name: RequestMetricName,
        response: &SealedMemoryResponse,
        error_code: Option<tonic::Code>,
    ) -> tonic::Result<Vec<u8>> {
        let result =
            self.serialize_response(response).into_internal_error("failed to serialize response");
        // Record the serialization error if serializing failed, otherwise the
        // error `response` carries, if any.
        if let Some(code) = result.as_ref().err().map(|status| status.code()).or(error_code) {
            self.metrics.record_failure(name, code);
        }
        result
    }

    async fn handle_request_variant(
        &self,
        request_variant: sealed_memory_request::Request,
    ) -> tonic::Result<SealedMemoryResponse> {
        let response = match request_variant {
            sealed_memory_request::Request::UserRegistrationRequest(request) => {
                self.user_registration_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::KeySyncRequest(request) => {
                self.key_sync_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::AddMemoryRequest(request) => {
                self.add_memory_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::AddMemoriesRequest(request) => {
                self.add_memories_handler(request).await?.into_response()
            }
            #[allow(deprecated)]
            sealed_memory_request::Request::GetMemoriesRequest(request) => {
                self.get_memories_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::ResetMemoryRequest(request) => {
                self.reset_memory_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::GetMemoryByIdRequest(request) => {
                self.get_memory_by_id_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::GetMemoryByNameRequest(request) => {
                self.get_memory_by_name_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::DeleteMemoryRequest(request) => {
                self.delete_memory_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::GetMemoriesByIdRequest(request) => {
                self.get_memories_by_id_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::SearchMemoriesRequest(request) => {
                self.search_memories_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::GetDatabaseMetricsRequest(request) => {
                self.get_database_metrics_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::SyncDatabaseRequest(request) => {
                self.sync_database_handler(request).await?.into_response()
            }
            sealed_memory_request::Request::RotateDekRequest(request) => {
                self.rotate_dek_handler(request).await?.into_response()
            }
        };
        Ok(response)
    }

    /// Wraps a non-fatal failed request as a `SealedMemoryResponse` carrying
    /// the error.
    ///
    /// Application errors other than `DATA_LOSS` are reported this way: the
    /// `error` arm of the response oneof holds a `google.rpc.Status`, and the
    /// gRPC stream stays open so the session survives. Note that the oneof
    /// means the request-specific response arm is *not* populated, so a client
    /// has to check for `error` rather than inspecting a per-response success
    /// flag.
    fn make_error_response(status: tonic::Status, request_id: i32) -> SealedMemoryResponse {
        let details = if status.details().is_empty() {
            vec![]
        } else {
            match sealed_memory_rust_proto::google::rpc::Status::decode(status.details()) {
                Ok(rpc_status) => rpc_status.details,
                Err(e) => {
                    warn!("failed to decode tonic::Status details as google.rpc.Status: {e}");
                    vec![]
                }
            }
        };
        SealedMemoryResponse {
            response: Some(sealed_memory_response::Response::Error(
                sealed_memory_rust_proto::google::rpc::Status {
                    code: status.code() as i32,
                    message: status.message().to_string(),
                    details,
                },
            )),
            request_id,
        }
    }
}

async fn get_or_create_db(
    metrics: &Arc<metrics::Metrics>,
    db_client: &mut SealedMemoryDatabaseServiceClient<Channel>,
    uid: &BlobId,
    dek: &[u8],
    clock: Arc<dyn Clock>,
    blanket_ttl_seconds: i64,
    enable_int8_embedding: bool,
) -> Result<(IcingMetaDatabase, String, usize), LoadDbError> {
    let fetch_start = clock.now();
    let coarsened_expiration_timestamp =
        oak_private_memory_database::clock::calculate_coarsened_blanket_ttl(
            clock.as_ref(),
            blanket_ttl_seconds,
        );
    let metadata_blob = match db_client
        .get_metadata_blob_stream(
            uid,
            coarsened_expiration_timestamp,
            /* known_version= */ None,
        )
        .await
        .into_internal_error("Failed to get metadata blob")?
    {
        MetadataBlobRead::Blob(blob) => Some(blob),
        MetadataBlobRead::NotFound => None,
        MetadataBlobRead::NotModified => {
            return Err(
                tonic::Status::internal("unexpected not_modified without a known version").into()
            );
        }
    };
    let fetch_elapsed = fetch_start.elapsed().unwrap_or_default();
    metrics.record_key_sync_db_fetch_latency(fetch_elapsed.as_millis() as u64);

    if let Some(EncryptedMetadataBlob { encrypted_data_blob: Some(encrypted_data_blob), version }) =
        metadata_blob
    {
        info!("Loaded database from blob: Length: {}", encrypted_data_blob.data.len());
        metrics.record_db_load_speed(metrics::transfer_speed_kb_per_ms(
            encrypted_data_blob.encoded_len(),
            fetch_elapsed,
        ));
        metrics.record_db_size(encrypted_data_blob.data.len() as u64);

        let decrypt_start = clock.now();
        let encrypted_info =
            decrypt_database(&encrypted_data_blob, dek).map_err(LoadDbError::Undecryptable)?;
        metrics.record_key_sync_decrypt_latency(
            decrypt_start.elapsed().unwrap_or_default().as_millis() as u64,
        );

        if let Some(icing_db) = encrypted_info.icing_db {
            info!("Loaded database successfully!!");
            let encoded_db = icing_db.encode_to_vec();
            let initial_size = encoded_db.len();
            let config = IcingDatabaseConfig {
                base_dir: IcingTempDir::new("sm-server-icing-"),
                enable_int8_embedding,
            };
            let db = IcingMetaDatabase::import_with_metrics(encoded_db.as_slice(), config, metrics)
                .map_err(|e| map_db_error(e, "failed to import database"))?;
            return Ok((db, version, initial_size));
        }
    } else {
        debug!("no metadata blob for user");
    }

    // This case can happen if the user is just registered, or the metadata
    // database somehow did not exist.
    // The version is empty, indicating that we can unconditionally write the
    // database.
    let config = IcingDatabaseConfig {
        base_dir: IcingTempDir::new("sm-server-icing-"),
        enable_int8_embedding,
    };
    let db = IcingMetaDatabase::new_with_metrics(config, metrics)
        .map_err(|e| map_db_error(e, "failed to create database"))?;
    let initial_db = db.export().map_err(|e| map_db_error(e, "failed to export database"))?;
    let initial_size = initial_db.encoded_len();
    Ok((db, String::new(), initial_size))
}

#[cfg(test)]
mod tests {
    use std::{
        collections::{BTreeMap, BTreeSet},
        net::SocketAddr,
        sync::{Arc, atomic::Ordering},
        time::{Duration, SystemTime},
    };

    use encryption::generate_nonce;
    use metrics_testing::{Attrs, attrs};
    use oak_private_memory_database::clock::system_time_to_timestamp;
    use private_memory_test_database_server_lib::service::{
        CLOCK_SKEW_MARGIN, SealedMemoryDatabaseServiceTestImpl,
    };
    use sealed_memory_rust_proto::oak::private_memory::{
        MetadataBlobNotModified, ReadMetadataBlobStreamResponse, SessionConfig,
        read_metadata_blob_stream_response,
    };
    use tokio::{
        sync::{mpsc, oneshot},
        task::JoinHandle,
    };

    use super::*;
    use crate::{dek::FAIL_UNDO_REPOINT, test_util::*};

    fn extract_error_info(
        details: &[prost_types::Any],
    ) -> Option<sealed_memory_rust_proto::google::rpc::ErrorInfo> {
        details.iter().find_map(|any| {
            if any.type_url != "type.googleapis.com/google.rpc.ErrorInfo" {
                return None;
            }
            any.to_msg::<sealed_memory_rust_proto::google::rpc::ErrorInfo>().ok()
        })
    }

    #[test]
    fn sync_error_to_status_maps_row_locked_to_aborted() {
        let locked = persistence_worker::RowLocked::for_test();
        let locked_status = sync_error_to_status(locked.into());
        assert_eq!(locked_status.code(), tonic::Code::Aborted);
        let locked_rpc =
            sealed_memory_rust_proto::google::rpc::Status::decode(locked_status.details()).unwrap();
        let locked_info = extract_error_info(&locked_rpc.details).unwrap();
        assert_eq!(locked_info.domain, ERROR_DOMAIN);
        assert_eq!(locked_info.reason, ROW_LOCKED_REASON);

        let conflict = WriteConflict::new("a memory named foo was concurrently created");
        let conflict_status = sync_error_to_status(conflict.into());
        assert_eq!(conflict_status.code(), tonic::Code::Aborted);
        assert!(conflict_status.message().starts_with("write conflict:"));
        let conflict_rpc =
            sealed_memory_rust_proto::google::rpc::Status::decode(conflict_status.details())
                .unwrap();
        let conflict_info = extract_error_info(&conflict_rpc.details).unwrap();
        assert_eq!(conflict_info.domain, ERROR_DOMAIN);
        assert_eq!(conflict_info.reason, WRITE_CONFLICT_REASON);

        let internal_status = sync_error_to_status(anyhow::anyhow!("boom"));
        assert_eq!(internal_status.code(), tonic::Code::Internal);
        assert!(internal_status.details().is_empty());
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_waits_for_row_lock_and_records_metrics() {
        let lock_state = private_memory_test_database_server_lib::service::LockState::new();
        let db_addr = start_test_db_with_lock_state(lock_state.clone()).await;
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let pm_uid = "sync_lock_wait_metrics_user";
        start_session_with_changes(&handler, pm_uid).await;

        lock_state.lock(pm_uid).await;
        let releaser = {
            let lock_state = lock_state.clone();
            let pm_uid = pm_uid.to_string();
            tokio::spawn(async move {
                while lock_state.rejections() == 0 {
                    tokio::time::sleep(Duration::from_millis(1)).await;
                }
                lock_state.unlock(&pm_uid).await;
            })
        };

        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        releaser.await.unwrap();

        assert_eq!(unlabeled_counter(&harness, "db_persist_lock_conflict_count"), 1);
        let (count, waited_ms) =
            histogram_count_and_sum(&harness, "db_persist_lock_wait_latency", &[]);
        assert_eq!(count, 1);
        // The first retry comes after half to all of SyncDatabase's 500ms first
        // delay.
        assert!(waited_ms >= 250, "recorded wait {waited_ms}ms");
    }

    /// Registering the same `pm_uid` (with the same KEK) twice returns
    /// `UserAlreadyExists` on the second call, echoing back the stored key
    /// derivation info. Neither call establishes a session (key sync is
    /// required for that).
    #[tokio::test(flavor = "multi_thread")]
    async fn user_registration_twice_returns_already_exists() {
        let (handler, _persistence_rx) = setup_handler().await;
        let pm_uid = "registration_twice_user";
        let boot = boot_strap_info();

        // First registration creates the user but does not establish a session.
        let first = handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        assert_eq!(first.status(), user_registration_response::Status::Success);
        assert_eq!(first.key_derivation_info, Some(boot.clone()));
        assert!(handler.session_context().await.is_none());

        // Second registration reports the user already exists and returns the
        // previously stored key derivation info.
        let second = handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        assert_eq!(second.status(), user_registration_response::Status::UserAlreadyExists);
        assert_eq!(second.key_derivation_info, Some(boot));

        // Still no session after the second (early-returning) call.
        assert!(handler.session_context().await.is_none());
    }

    fn memory_expiring_in_an_hour() -> Memory {
        Memory {
            expiration_timestamp: Some(system_time_to_timestamp(
                SystemTime::now() + Duration::from_secs(3600),
            )),
            ..Default::default()
        }
    }

    async fn add_memory(handler: &SealedMemorySessionHandler) -> String {
        let request = AddMemoryRequest { memory: Some(memory_expiring_in_an_hour()) };
        handler.add_memory_handler(request).await.unwrap().id
    }

    async fn memory_is_readable(handler: &SealedMemorySessionHandler, id: &str) -> bool {
        let request = GetMemoryByIdRequest { id: id.to_string(), result_mask: None };
        handler.get_memory_by_id_handler(request).await.unwrap().success
    }

    async fn start_held_registration(
        service: &private_memory_test_database_server_lib::service::SealedMemoryDatabaseServiceTestImpl,
        db_addr: SocketAddr,
        pm_uid: &str,
    ) -> (JoinHandle<tonic::Result<UserRegistrationResponse>>, oneshot::Sender<()>) {
        let (arrived, release) = service.hold_next_unencrypted_write().await;
        let (handler, persistence_rx) = connect_handler(db_addr);
        let request = UserRegistrationRequest {
            pm_uid: pm_uid.to_string(),
            key_encryption_key: TEST_KEK.to_vec(),
            boot_strap_info: Some(KeyDerivationInfo {
                kek_salt: b"other_salt".to_vec(),
                kek_version: 2,
            }),
        };
        let task = tokio::spawn(async move {
            let _persistence_rx = persistence_rx;
            handler.user_registration_handler(request).await
        });
        arrived.await.expect("held registration never reached its write");
        (task, release)
    }

    /// Regression test for b/568024827. Two `UserRegistration`s for the same
    /// new user race: registration B reads "no such user", then registration
    /// A completes and its client key-syncs, adds a memory and persists it,
    /// all under A's DEK. Only then does B's write land.
    ///
    /// Before the fix, B's write overwrote A's wrapped DEK with its own, so
    /// every later KeySync unwrapped B's DEK and could not decrypt the
    /// metadata blob A had persisted: the user's memories were lost. Now B's
    /// write is refused, and B reports `UserAlreadyExists` with A's key
    /// derivation info.
    #[tokio::test(flavor = "multi_thread")]
    async fn concurrent_registration_does_not_overwrite_dek() {
        let service = Arc::new(
            private_memory_test_database_server_lib::service::SealedMemoryDatabaseServiceTestImpl::default(),
        );
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "concurrent_registration_user";

        let (racing, release) = start_held_registration(&service, db_addr, pm_uid).await;

        let (winner, _winner_rx) = connect_handler(db_addr);
        let first = winner.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        assert_eq!(first.status(), user_registration_response::Status::Success);
        winner.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let winner_dek = winner.session_context().await.as_ref().unwrap().dek.clone();
        let memory_id = add_memory(&winner).await;
        winner.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        release.send(()).unwrap();
        let racing = racing.await.unwrap();

        // The user's data must still be reachable from a new connection.
        let (fresh, _fresh_rx) = connect_handler(db_addr);
        let key_sync = fresh.key_sync_handler(key_sync_request(pm_uid, None)).await;
        assert!(
            key_sync.as_ref().is_ok_and(|r| r.status() == key_sync_response::Status::Success),
            "KeySync after the concurrent registration failed: {key_sync:?}"
        );
        assert!(
            fresh.session_context().await.as_ref().unwrap().dek == winner_dek,
            "the stored DEK was replaced by the concurrent registration"
        );
        assert!(memory_is_readable(&fresh, &memory_id).await);

        let racing = racing.expect("concurrent registration failed");
        assert_eq!(racing.status(), user_registration_response::Status::UserAlreadyExists);
        assert_eq!(racing.key_derivation_info, Some(boot_strap_info()));
    }

    fn rebase_request() -> SyncDatabaseRequest {
        SyncDatabaseRequest {
            conflict_handling: sync_database_request::ConflictHandling::Rebase.into(),
        }
    }

    async fn add_named_memory(handler: &SealedMemorySessionHandler, name: &str) -> String {
        let mut memory = memory_expiring_in_an_hour();
        memory.name = name.to_string();
        handler.add_memory_handler(AddMemoryRequest { memory: Some(memory) }).await.unwrap().id
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_rebase_modes_merge_conflicting_named_memory() {
        for (pm_uid, request) in [
            ("default_unset_rebase_user", SyncDatabaseRequest::default()),
            ("explicit_rebase_user", rebase_request()),
        ] {
            let db_addr = start_test_db().await;
            let (session_a, _rx_a) = connect_handler(db_addr);
            session_a.user_registration_handler(registration_request(pm_uid)).await.unwrap();
            session_a.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

            let (session_b, _rx_b) = connect_handler(db_addr);
            session_b.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

            let convo_a = add_memory(&session_a).await;
            let meta_a = add_named_memory(&session_a, "shared.metadata").await;
            session_a.sync_database_handler(request).await.unwrap();

            let convo_b = add_memory(&session_b).await;
            let meta_b = add_named_memory(&session_b, "shared.metadata").await;
            session_b.sync_database_handler(request).await.unwrap();

            let (verify, _rx_v) = connect_handler(db_addr);
            verify.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
            assert!(memory_is_readable(&verify, &convo_a).await);
            assert!(memory_is_readable(&verify, &convo_b).await);
            assert!(!memory_is_readable(&verify, &meta_a).await);
            assert!(memory_is_readable(&verify, &meta_b).await);
        }
    }

    fn fail_on_conflict_request() -> SyncDatabaseRequest {
        SyncDatabaseRequest {
            conflict_handling: sync_database_request::ConflictHandling::FailOnWriteConflict.into(),
        }
    }

    async fn update_memory(handler: &SealedMemorySessionHandler, id: &str, name: &str) {
        let mut memory = memory_expiring_in_an_hour();
        memory.id = id.to_string();
        memory.name = name.to_string();
        handler.add_memory_handler(AddMemoryRequest { memory: Some(memory) }).await.unwrap();
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_fail_on_write_conflict_aborts_and_resets_session_to_head() {
        let db_addr = start_test_db().await;
        let pm_uid = "fail_on_write_conflict_named_user";

        let (session_a, _rx_a) = connect_handler(db_addr);
        session_a.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        session_a.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        let (session_b, mut rx_b) = connect_handler(db_addr);
        session_b.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        let convo_a = add_memory(&session_a).await;
        let meta_a = add_named_memory(&session_a, "shared.metadata").await;
        session_a.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        let convo_b = add_memory(&session_b).await;
        let _meta_b = add_named_memory(&session_b, "shared.metadata").await;
        let sync_envelope = SealedMemoryRequest {
            request: Some(sealed_memory_request::Request::SyncDatabaseRequest(
                fail_on_conflict_request(),
            )),
            request_id: 42,
        };
        let encoded_resp = session_b.handle(&sync_envelope.encode_to_vec()).await.unwrap();
        let decoded_resp = SealedMemoryResponse::decode(encoded_resp.as_slice()).unwrap();
        assert_eq!(decoded_resp.request_id, 42);
        match decoded_resp.response {
            Some(sealed_memory_response::Response::Error(status)) => {
                assert_eq!(tonic::Code::from(status.code), tonic::Code::Aborted);
                assert!(status.message.starts_with("write conflict:"), "got: {}", status.message);
                let error_info = extract_error_info(&status.details).unwrap();
                assert_eq!(error_info.domain, ERROR_DOMAIN);
                assert_eq!(error_info.reason, WRITE_CONFLICT_REASON);
            }
            other => panic!("expected ABORTED error response, got {other:?}"),
        }

        // Session B remains open and reads see head (v1).
        assert!(memory_is_readable(&session_b, &convo_a).await);
        assert!(memory_is_readable(&session_b, &meta_a).await);
        assert!(!memory_is_readable(&session_b, &convo_b).await);

        // Closing after an aborted sync leaves no uncommitted changes to
        // persist.
        drop(session_b);
        assert!(!rx_b.try_recv().unwrap().database.changed());

        // Subsequent non-conflicting writes on an open session after abort
        // succeed (using a second overlapping session to keep `session_b`'s
        // immediate-drop check above).
        let (session_c, _rx_c) = connect_handler(db_addr);
        session_c.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let (session_d, _rx_d) = connect_handler(db_addr);
        session_d.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let meta_c = add_named_memory(&session_c, "shared.metadata.2").await;
        session_c.sync_database_handler(fail_on_conflict_request()).await.unwrap();
        let _meta_d = add_named_memory(&session_d, "shared.metadata.2").await;
        let err = session_d.sync_database_handler(fail_on_conflict_request()).await.unwrap_err();
        assert_eq!(err.code(), tonic::Code::Aborted);

        let retry_convo = add_memory(&session_d).await;
        session_d.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        let (verify, _rx_v) = connect_handler(db_addr);
        verify.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&verify, &convo_a).await);
        assert!(memory_is_readable(&verify, &meta_a).await);
        assert!(memory_is_readable(&verify, &meta_c).await);
        assert!(memory_is_readable(&verify, &retry_convo).await);
        assert!(!memory_is_readable(&verify, &convo_b).await);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_fail_on_write_conflict_aborts_on_cas_retry_conflict() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "cas_retry_conflict_user";

        let (session_a, _rx_a) = connect_handler(db_addr);
        session_a.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        session_a.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let (session_b, mut rx_b) = connect_handler(db_addr);
        session_b.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        // Nothing is stored yet, so Session B's sync has nothing to pull, and
        // its push is held.
        let _meta_b = add_named_memory(&session_b, "shared.metadata").await;
        let (arrived, release) = service.hold_next_metadata_write().await;
        let sync_b = tokio::spawn(async move {
            let result = session_b.sync_database_handler(fail_on_conflict_request()).await;
            (session_b, result)
        });
        arrived.await.unwrap();

        // Session A commits v1 while Session B's push is held, so the push is
        // rejected, and Session B finds the conflict when it rebases to retry.
        let meta_a = add_named_memory(&session_a, "shared.metadata").await;
        session_a.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        release.send(()).unwrap();
        let (session_b, sync_result) = sync_b.await.unwrap();
        let err = sync_result.unwrap_err();
        assert_eq!(err.code(), tonic::Code::Aborted);
        assert!(err.message().starts_with("write conflict:"), "got: {}", err.message());
        assert_eq!(service.metadata_write_conflicts.load(Ordering::SeqCst), 1);
        assert!(memory_is_readable(&session_b, &meta_a).await);
        drop(session_b);
        assert!(!rx_b.try_recv().unwrap().database.changed());

        let (verify, _rx_v) = connect_handler(db_addr);
        verify.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&verify, &meta_a).await);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_fail_on_write_conflict_aborts_on_id_conflict_after_clean_rebase() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "cas_retry_id_conflict_user";

        let (seed, _rx_seed) = connect_handler(db_addr);
        seed.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        seed.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let shared_id = add_memory(&seed).await;
        seed.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let (session_a, _rx_a) = connect_handler(db_addr);
        session_a.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let (session_b, _rx_b) = connect_handler(db_addr);
        session_b.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let (session_c, _rx_c) = connect_handler(db_addr);
        session_c.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        // Both Session B and Session C stage updates to `shared_id` from v0.
        update_memory(&session_b, &shared_id, "").await;
        update_memory(&session_c, &shared_id, "").await;

        // Session A commits a disjoint memory in v1 so Session B's initial pull
        // rebases cleanly, preserving `old_blob_id` across the rebase.
        let disjoint_a = add_memory(&session_a).await;
        session_a.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        let (arrived, release) = service.hold_next_metadata_write().await;
        let sync_b = tokio::spawn(async move {
            session_b.sync_database_handler(fail_on_conflict_request()).await
        });
        arrived.await.unwrap();

        // Session C commits its update to `shared_id` (v2) while Session B's
        // push is paused, forcing a conflict on CAS retry.
        session_c.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        release.send(()).unwrap();
        let err = sync_b.await.unwrap().unwrap_err();
        assert_eq!(err.code(), tonic::Code::Aborted);
        assert!(err.message().starts_with("write conflict:"), "got: {}", err.message());
        assert_eq!(service.metadata_write_conflicts.load(Ordering::SeqCst), 1);

        let (verify, _rx_v) = connect_handler(db_addr);
        verify.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&verify, &disjoint_a).await);
        assert!(memory_is_readable(&verify, &shared_id).await);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_fail_on_write_conflict_aborts_reset_after_concurrent_create() {
        let db_addr = start_test_db().await;
        let pm_uid = "reset_conflict_user";

        let (seed, _rx_seed) = connect_handler(db_addr);
        seed.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        seed.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let pre_existing = add_memory(&seed).await;
        seed.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let (reset_session, _rx_reset) = connect_handler(db_addr);
        reset_session.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        reset_session.reset_memory_handler(ResetMemoryRequest::default()).await.unwrap();

        let (writer, _rx_writer) = connect_handler(db_addr);
        writer.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let concurrent_new = add_memory(&writer).await;
        writer.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        let reset_err =
            reset_session.sync_database_handler(fail_on_conflict_request()).await.unwrap_err();
        assert_eq!(reset_err.code(), tonic::Code::Aborted);
        assert!(reset_err.message().starts_with("write conflict:"), "got: {}", reset_err.message());
        assert!(memory_is_readable(&reset_session, &concurrent_new).await);
        assert!(memory_is_readable(&reset_session, &pre_existing).await);

        // Commit a follow-up write on `reset_session` so
        // `flush_pending_blob_deletes` runs and proves the rolled-back
        // `ResetMemory` left no stale blob deletes.
        let follow_up = add_memory(&reset_session).await;
        reset_session.sync_database_handler(fail_on_conflict_request()).await.unwrap();

        let (verify, _rx_v) = connect_handler(db_addr);
        verify.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&verify, &pre_existing).await);
        assert!(memory_is_readable(&verify, &concurrent_new).await);
        assert!(memory_is_readable(&verify, &follow_up).await);
    }

    type TestMetrics = metrics_testing::TestMetrics<metrics::Metrics>;

    /// Returns [`metrics::Metrics`] wired to a private in-memory meter
    /// provider, so a test can read back what the code under test recorded.
    fn test_metrics() -> TestMetrics {
        TestMetrics::new(metrics::Metrics::new)
    }

    /// Returns `(count, sum)` of the histogram series `name{pairs}`.
    ///
    /// Note that `Metrics::new` records one startup sample into the `test`
    /// series of each histogram with attributes, but none into the others.
    fn histogram_count_and_sum(
        harness: &TestMetrics,
        name: &str,
        pairs: &[(&str, &str)],
    ) -> (u64, u64) {
        let snapshot = harness.collect();
        let point = snapshot.histogram(name, pairs);
        (point.count, point.sum)
    }

    /// Returns the sample count of the attribute-less histogram `name`, which
    /// is only exported once recorded (see [`histogram_count_and_sum`]).
    fn histogram_count(harness: &TestMetrics, name: &str) -> u64 {
        histogram_count_and_sum(harness, name, &[]).0
    }

    /// Returns every series of histogram `name` with its sample count, so a
    /// test can check which series a sample was recorded under and that no
    /// other series got one.
    fn histogram_series_counts(harness: &TestMetrics, name: &str) -> Vec<(Attrs, u64)> {
        harness
            .collect()
            .histogram_points(name)
            .iter()
            .map(|(series, point)| (series.clone(), point.count))
            .collect()
    }

    /// Registers and key-syncs `pm_uid` on `handler`, then adds one memory so
    /// that the session's database has changes to persist. Returns the
    /// memory's ID.
    async fn start_session_with_changes(
        handler: &SealedMemorySessionHandler,
        pm_uid: &str,
    ) -> String {
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        add_memory(handler).await
    }

    /// A sync with changes persists the database and records its size, save
    /// speed, the persist latency and the number of attempts. A sync without
    /// changes finds the stored database unchanged, so it neither loads it nor
    /// writes.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_records_persist_metrics() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        start_session_with_changes(&handler, "persist_metrics_user").await;
        // With no stored database, key sync created a new one, whose exported
        // Icing ground truth is over 100KB (`100KB-10MB`). The `test` series
        // holds the startup sample.
        assert_eq!(
            histogram_series_counts(&harness, "db_init_latency"),
            [
                (attrs(&[("db_size_bucket", "100KB-10MB")]), 1),
                (attrs(&[("db_size_bucket", "test")]), 1),
            ]
        );

        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        // The sync persisted the database on the first attempt, recording its
        // size and save speed once. There was nothing to load.
        let (count, persisted_size) = histogram_count_and_sum(&harness, "db_size", &[]);
        assert_eq!(count, 1);
        assert!(persisted_size > 0);
        assert_eq!(histogram_count(&harness, "db_persist_latency"), 1);
        assert_eq!(histogram_count(&harness, "db_persist_latency_with_retries"), 1);
        assert_eq!(histogram_count_and_sum(&harness, "db_persist_attempts", &[]), (1, 1));
        assert_eq!(histogram_count(&harness, "db_save_speed"), 1);
        assert!(!harness.collect().names().contains("db_load_speed"));

        // A second sync with no changes sees that the stored database is the
        // one this session wrote, so it skips loading it. The write is skipped
        // too, so it isn't recorded as a persist.
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert!(!harness.collect().names().contains("db_load_speed"));
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 1);
        assert_eq!(histogram_count(&harness, "db_size"), 1);
        assert_eq!(histogram_count(&harness, "db_persist_latency"), 1);
        assert_eq!(histogram_count(&harness, "db_persist_latency_with_retries"), 1);
        assert_eq!(histogram_count_and_sum(&harness, "db_persist_attempts", &[]), (1, 1));
        assert_eq!(histogram_count(&harness, "db_save_speed"), 1);
    }

    /// Returns the value of the attribute-less counter `name`.
    fn unlabeled_counter(harness: &TestMetrics, name: &str) -> u64 {
        harness.collect().counter(name, &[])
    }

    /// Number of metadata blob reads for which `service` sent the blob.
    fn downloads(service: &SealedMemoryDatabaseServiceTestImpl) -> usize {
        service.metadata_blob_downloads.load(Ordering::SeqCst)
    }

    /// Number of metadata blob reads that `service` answered with
    /// `not_modified`.
    fn not_modified_replies(service: &SealedMemoryDatabaseServiceTestImpl) -> usize {
        service.metadata_not_modified_replies.load(Ordering::SeqCst)
    }

    /// The `known_version` of every metadata blob read `service` got.
    async fn known_versions(service: &SealedMemoryDatabaseServiceTestImpl) -> Vec<String> {
        service.metadata_stream_known_versions.lock().await.clone()
    }

    /// The metadata version that `handler`'s session last read or wrote.
    async fn session_version(handler: &SealedMemorySessionHandler) -> String {
        handler.session_context().await.as_ref().unwrap().database_version.clone()
    }

    /// A sync tracks the version of its own write and sends it as the known
    /// version, so later syncs without a remote change get `not_modified`:
    /// they neither download nor rebase onto the database, and a later write
    /// doesn't conflict. Key sync sends no known version.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_without_remote_change_skips_download() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let harness = test_metrics();
        let (handler, _persistence_rx) = connect_handler_with_metrics(
            start_test_db_with_service(service.clone()).await,
            harness.metrics.clone(),
        );
        start_session_with_changes(&handler, "skip_download_user").await;

        // Nothing is stored yet, so there is nothing to pull. The push commits
        // version "1", which the session now tracks.
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(session_version(&handler).await, "1");

        // Without remote changes, a sync skips the download.
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 1);

        // A sync with local changes skips the download and pushes on the first
        // attempt; the sync after it skips the download again.
        add_memory(&handler).await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(session_version(&handler).await, "11");
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 3);
        assert_eq!(not_modified_replies(&service), 3);
        assert_eq!(downloads(&service), 0);
        assert!(!harness.collect().names().contains("db_load_speed"));
        assert_eq!(service.metadata_write_conflicts.load(Ordering::SeqCst), 0);
        assert_eq!(histogram_count_and_sum(&harness, "db_persist_attempts", &[]), (2, 2));
        // Key sync, then the 4 syncs.
        assert_eq!(known_versions(&service).await, ["", "", "1", "1", "11"]);
    }

    /// A sync still pulls and rebases onto a database that another session
    /// changed, in both directions.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_pulls_remote_change() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "remote_change_user";
        let harness = test_metrics();
        let (writer, _writer_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let (reader, _reader_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let writer_memory = start_session_with_changes(&writer, pm_uid).await;
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        writer.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        reader.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert!(memory_is_readable(&reader, &writer_memory).await);
        assert_eq!(session_version(&reader).await, "1");
        assert_eq!(downloads(&service), 1);

        let reader_memory = add_memory(&reader).await;
        // The reader is now up to date, so its sync skips the download.
        reader.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 1);
        writer.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert!(memory_is_readable(&writer, &reader_memory).await);
        assert_eq!(session_version(&writer).await, "11");
        assert_eq!(downloads(&service), 2);
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 1);
    }

    /// A host that ignores the known version makes every sync download the
    /// database, as before, and remote changes are still pulled.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_downloads_when_host_ignores_known_version() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        service.ignore_known_version.store(true, Ordering::SeqCst);
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "ignores_known_version_user";
        let harness = test_metrics();
        let (writer, _writer_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let (reader, _reader_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let memory_id = start_session_with_changes(&writer, pm_uid).await;
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        writer.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        writer.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(session_version(&writer).await, "1");
        assert_eq!(downloads(&service), 1);
        reader.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        assert!(memory_is_readable(&reader, &memory_id).await);
        assert_eq!(downloads(&service), 2);
        assert_eq!(not_modified_replies(&service), 0);
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 0);
    }

    /// A host that doesn't report the committed version leaves the session's
    /// version unchanged, so the next sync pulls the session's own write back,
    /// as before. The sync after that skips the download.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_without_committed_version_pulls_own_write() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        service.omit_committed_version.store(true, Ordering::SeqCst);
        let harness = test_metrics();
        let (handler, _persistence_rx) = connect_handler_with_metrics(
            start_test_db_with_service(service.clone()).await,
            harness.metrics.clone(),
        );
        start_session_with_changes(&handler, "no_committed_version_user").await;

        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(session_version(&handler).await, "");

        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(session_version(&handler).await, "1");
        assert_eq!(downloads(&service), 1);
        assert_eq!(histogram_count(&harness, "db_load_speed"), 1);

        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(downloads(&service), 1);
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 1);
    }

    /// Persisting a session when it closes, after it already pushed with a
    /// sync, writes on top of its own write without a version conflict.
    #[tokio::test(flavor = "multi_thread")]
    async fn session_close_after_sync_persists_on_first_attempt() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "close_after_sync_user";
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let synced_memory = start_session_with_changes(&handler, pm_uid).await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        let unsynced_memory = add_memory(&handler).await;

        let (persistence_tx, persistence_rx) = mpsc::unbounded_channel();
        persistence_tx.send(handler.session_context().await.take().unwrap()).unwrap();
        drop(persistence_tx);
        persistence_worker::run_persistence_service(persistence_rx, harness.metrics.clone()).await;

        // Both the sync and the close persisted on their first attempt,
        // without a conflict, so without reading the database to rebase.
        assert_eq!(histogram_count_and_sum(&harness, "db_persist_attempts", &[]), (2, 2));
        assert_eq!(service.metadata_write_conflicts.load(Ordering::SeqCst), 0);
        assert_eq!(known_versions(&service).await.len(), 2);
        assert_eq!(service.get_metdata_blob_inner(pm_uid).await.unwrap().version, "11");

        let (fresh, _fresh_rx) = connect_handler(db_addr);
        fresh.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&fresh, &synced_memory).await);
        assert!(memory_is_readable(&fresh, &unsynced_memory).await);
    }

    /// A `not_modified` reply when the session has no version yet is a
    /// protocol violation: it fails the sync, and the changes stay in the
    /// session.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_fails_on_unsolicited_not_modified() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let harness = test_metrics();
        let (handler, _persistence_rx) = connect_handler_with_metrics(
            start_test_db_with_service(service.clone()).await,
            harness.metrics.clone(),
        );
        let pm_uid = "unsolicited_not_modified_user";
        start_session_with_changes(&handler, pm_uid).await;
        let not_modified =
            read_metadata_blob_stream_response::Response::NotModified(MetadataBlobNotModified {});
        *service.next_metadata_stream_reply.lock().await =
            Some(vec![ReadMetadataBlobStreamResponse { response: Some(not_modified) }]);

        let error =
            handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap_err();
        assert_eq!(error.code(), tonic::Code::Internal);
        assert_eq!(unlabeled_counter(&harness, "db_pull_skipped_count"), 0);
        assert!(service.get_metdata_blob_inner(pm_uid).await.is_none());
        assert!(handler.session_context().await.as_ref().unwrap().database.changed());
    }

    /// A write that loses the version check downloads the latest database to
    /// rebase onto without sending a known version: it is known to have
    /// changed.
    #[tokio::test(flavor = "multi_thread")]
    async fn conflicting_write_retries_without_known_version() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "conflict_retry_user";
        let harness = test_metrics();
        let (first, _first_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let (second, _second_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let first_memory = start_session_with_changes(&first, pm_uid).await;
        second.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let second_memory = add_memory(&second).await;
        first.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        let reads_before = known_versions(&service).await.len();

        // The session-close persist of `second` still holds the version from
        // its key sync, so its first write conflicts.
        let (persistence_tx, persistence_rx) = mpsc::unbounded_channel();
        persistence_tx.send(second.session_context().await.take().unwrap()).unwrap();
        drop(persistence_tx);
        persistence_worker::run_persistence_service(persistence_rx, harness.metrics.clone()).await;

        assert_eq!(service.metadata_write_conflicts.load(Ordering::SeqCst), 1);
        assert_eq!(known_versions(&service).await[reads_before..], [""]);
        assert_eq!(downloads(&service), 1);
        let (fresh, _fresh_rx) = connect_handler(db_addr);
        fresh.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&fresh, &first_memory).await);
        assert!(memory_is_readable(&fresh, &second_memory).await);
        // Key syncs send no known version either.
        assert!(known_versions(&service).await.iter().all(String::is_empty));
    }

    /// A key sync that finds a persisted database fetches, loads, decrypts
    /// and imports it, and records each step.
    #[tokio::test(flavor = "multi_thread")]
    async fn key_sync_of_persisted_database_records_import_metrics() {
        let db_addr = start_test_db().await;
        let pm_uid = "persisted_database_import_user";
        // The writer's metrics capture the size the database is persisted with.
        let writer_harness = test_metrics();
        let (writer, _writer_rx) =
            connect_handler_with_metrics(db_addr, writer_harness.metrics.clone());
        let memory_id = start_session_with_changes(&writer, pm_uid).await;
        writer.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        let (_, persisted_size) = histogram_count_and_sum(&writer_harness, "db_size", &[]);

        let harness = test_metrics();
        let (reader, _reader_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let key_sync = reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(key_sync.status(), key_sync_response::Status::Success);

        // The key sync recorded the size the database was persisted with.
        assert_eq!(histogram_count(&harness, "key_sync_db_fetch_latency"), 1);
        assert_eq!(histogram_count(&harness, "db_load_speed"), 1);
        assert_eq!(histogram_count_and_sum(&harness, "db_size", &[]), (1, persisted_size));
        assert_eq!(histogram_count(&harness, "key_sync_decrypt_latency"), 1);
        assert_eq!(unlabeled_counter(&harness, "db_decryption_failures"), 0);
        // Besides the startup sample in the `test` series, `db_init_latency`
        // has the import.
        assert_eq!(
            histogram_series_counts(&harness, "db_init_latency"),
            [
                (attrs(&[("db_size_bucket", "100KB-10MB")]), 1),
                (attrs(&[("db_size_bucket", "test")]), 1),
            ]
        );

        // Reading a memory's blob is not a load of the database.
        assert!(memory_is_readable(&reader, &memory_id).await);
        assert_eq!(histogram_count(&harness, "db_load_speed"), 1);
    }

    /// Two consecutive key syncs for a registered user (same `pm_uid` + KEK)
    /// both succeed; each one rebuilds the session context and unwraps the same
    /// stable DEK.
    #[tokio::test(flavor = "multi_thread")]
    async fn key_sync_twice_succeeds() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let pm_uid = "key_sync_twice_user";

        // A wrapped DEK must exist before key sync can succeed.
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();

        let first = handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(first.status(), key_sync_response::Status::Success);
        let dek_after_first = handler.session_context().await.as_ref().unwrap().dek.clone();

        let second = handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(second.status(), key_sync_response::Status::Success);
        let dek_after_second = handler.session_context().await.as_ref().unwrap().dek.clone();

        // The unwrapped DEK is stable across repeated key syncs.
        assert_eq!(dek_after_first, dek_after_second);

        // Each key sync fetches the (absent) metadata blob and then cleans up
        // expired memories, of which there are none.
        assert_eq!(histogram_count(&harness, "key_sync_db_fetch_latency"), 2);
        assert_eq!(histogram_count(&harness, "db_cleanup_latency"), 2);
        assert_eq!(histogram_count_and_sum(&harness, "db_cleanup_count", &[]), (2, 0));
        // With no stored database, each key sync creates a new one, recorded
        // under its exported size bucket (`100KB-10MB`). Nothing is loaded.
        assert_eq!(
            histogram_series_counts(&harness, "db_init_latency"),
            [
                (attrs(&[("db_size_bucket", "100KB-10MB")]), 2),
                (attrs(&[("db_size_bucket", "test")]), 1),
            ]
        );
        for name in ["db_load_speed", "db_size", "key_sync_decrypt_latency"] {
            assert!(!harness.collect().names().contains(name), "{name}");
        }
    }

    /// Calling key sync twice with different `SessionConfig`s both succeed, and
    /// the most recent config wins: the session context reflects the config
    /// supplied by the latest key sync.
    #[tokio::test(flavor = "multi_thread")]
    async fn key_sync_twice_with_different_config_applies_latest() {
        let (handler, _persistence_rx) = setup_handler().await;
        let pm_uid = "key_sync_config_user";

        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();

        // First key sync keeps persistence-on-close enabled (the default).
        let first = handler
            .key_sync_handler(key_sync_request(
                pm_uid,
                Some(SessionConfig { disable_persistence_on_close: false }),
            ))
            .await
            .unwrap();
        assert_eq!(first.status(), key_sync_response::Status::Success);
        assert!(!handler.session_context().await.as_ref().unwrap().disable_persistence_on_close);

        // Second key sync flips the flag; the new config overrides the session.
        let second = handler
            .key_sync_handler(key_sync_request(
                pm_uid,
                Some(SessionConfig { disable_persistence_on_close: true }),
            ))
            .await
            .unwrap();
        assert_eq!(second.status(), key_sync_response::Status::Success);
        assert!(handler.session_context().await.as_ref().unwrap().disable_persistence_on_close);
    }

    /// Registration no longer establishes a session, so `KeySync` is mandatory
    /// before any memory operation. `add_memory` is rejected with
    /// `FailedPrecondition` after registration alone, and only succeeds once an
    /// explicit key sync has run.
    #[tokio::test(flavor = "multi_thread")]
    async fn add_memory_requires_key_sync_after_registration() {
        let (handler, _persistence_rx) = setup_handler().await;
        let pm_uid = "add_memory_requires_key_sync_user";

        let registration =
            handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        assert_eq!(registration.status(), user_registration_response::Status::Success);

        let memory = || Memory {
            expiration_timestamp: Some(system_time_to_timestamp(
                SystemTime::now() + Duration::from_secs(3600),
            )),
            ..Default::default()
        };

        // Registration alone leaves the session uninitialized: add_memory
        // fails.
        let error = handler
            .add_memory_handler(AddMemoryRequest { memory: Some(memory()) })
            .await
            .unwrap_err();
        assert_eq!(error.code(), tonic::Code::FailedPrecondition);

        // After an explicit key sync, the session exists and add_memory
        // succeeds.
        let key_sync = handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(key_sync.status(), key_sync_response::Status::Success);
        let response =
            handler.add_memory_handler(AddMemoryRequest { memory: Some(memory()) }).await.unwrap();
        assert!(!response.id.is_empty());
    }

    /// The realistic flow after enforcing key sync: register on one connection,
    /// disconnect (drop the handler), then reconnect with a *new* handler and
    /// key sync. This must succeed even though registration never established a
    /// session nor persisted a metadata database blob — `get_or_create_db`
    /// creates a fresh empty database when no metadata blob exists yet.
    #[tokio::test(flavor = "multi_thread")]
    async fn key_sync_on_new_connection_after_registration_succeeds() {
        let db_addr = start_test_db().await;
        let pm_uid = "reconnect_user";

        // Connection 1: register, then drop the handler to simulate closing the
        // connection. No session was created, so nothing beyond the wrapped-DEK
        // blob is written to the DB.
        {
            let (handler, _persistence_rx) = connect_handler(db_addr);
            let registration =
                handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
            assert_eq!(registration.status(), user_registration_response::Status::Success);
            assert!(handler.session_context().await.is_none());
        }

        // Connection 2: a brand-new handler against the same DB service.
        let (handler, _persistence_rx) = connect_handler(db_addr);
        let key_sync = handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(key_sync.status(), key_sync_response::Status::Success);

        // The re-established session is fully usable.
        let memory = Memory {
            expiration_timestamp: Some(system_time_to_timestamp(
                SystemTime::now() + Duration::from_secs(3600),
            )),
            ..Default::default()
        };
        let response =
            handler.add_memory_handler(AddMemoryRequest { memory: Some(memory) }).await.unwrap();
        assert!(!response.id.is_empty());
    }

    /// A stored `PlainTextUserInfo` that cannot be decoded fails both
    /// registration and key sync, and each failure is counted.
    #[tokio::test(flavor = "multi_thread")]
    async fn corrupt_user_info_counts_deserialization_failures() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let pm_uid = "corrupt_user_info_user";
        let mut db_client = handler.db_client.get_or_connect().await.unwrap();
        db_client
            .add_unencrypted_blob(DataBlob { id: pm_uid.to_string(), blob: vec![0xFF; 4] }, None)
            .await
            .unwrap();

        let error =
            handler.user_registration_handler(registration_request(pm_uid)).await.unwrap_err();
        assert_eq!(error.code(), tonic::Code::Internal);
        assert_eq!(unlabeled_counter(&harness, "user_info_deserialization_failures"), 1);

        let error = handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap_err();
        assert_eq!(error.code(), tonic::Code::Internal);
        assert_eq!(unlabeled_counter(&harness, "user_info_deserialization_failures"), 2);
    }

    /// Length of the arbitrary ciphertext that tests store where no DEK can
    /// decrypt it, e.g. in [`store_undecryptable_metadata_blob`].
    const UNDECRYPTABLE_DATA_LEN: usize = 64;

    /// Stores a metadata blob for `pm_uid` that decodes fine but cannot be
    /// decrypted with any user's DEK, under a version no session has seen.
    async fn store_undecryptable_metadata_blob(
        service: &SealedMemoryDatabaseServiceTestImpl,
        pm_uid: &str,
    ) {
        // The ciphertext bytes are arbitrary: they won't authenticate under
        // any DEK, so decryption always fails.
        let blob =
            EncryptedDataBlob { data: vec![0xAB; UNDECRYPTABLE_DATA_LEN], nonce: generate_nonce() };
        service.metadata_database.lock().await.insert(
            pm_uid.to_string(),
            sealed_memory_rust_proto::oak::private_memory::MetadataBlob {
                data_blob: Some(DataBlob { id: pm_uid.to_string(), blob: blob.encode_to_vec() }),
                version: "undecryptable".to_string(),
            },
        );
    }

    /// A stored database that cannot be decrypted with the user's DEK fails
    /// key sync and is counted, since the stored DEK has not changed either.
    #[tokio::test(flavor = "multi_thread")]
    async fn undecryptable_database_counts_decryption_failure() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let harness = test_metrics();
        let (handler, _persistence_rx) = connect_handler_with_metrics(
            start_test_db_with_service(service.clone()).await,
            harness.metrics.clone(),
        );
        let pm_uid = "undecryptable_database_user";
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        store_undecryptable_metadata_blob(&service, pm_uid).await;

        let error = handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap_err();
        assert_eq!(error.code(), tonic::Code::Internal);
        assert_eq!(unlabeled_counter(&harness, "db_decryption_failures"), 1);
        // The database was loaded, so its encrypted size and load speed are
        // recorded. The failed decryption is not timed.
        assert_eq!(
            histogram_count_and_sum(&harness, "db_size", &[]),
            (1, UNDECRYPTABLE_DATA_LEN as u64)
        );
        assert_eq!(histogram_count(&harness, "db_load_speed"), 1);
        assert!(!harness.collect().names().contains("key_sync_decrypt_latency"));
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn key_sync_follows_a_rotation_between_its_reads() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "key_sync_rotation_race_user";
        let (rotator, _rotator_rx) = connect_handler(db_addr);
        rotator.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        rotator.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let memory_id = add_tagged(&rotator, "rotated").await;

        let harness = test_metrics();
        let (syncer, _syncer_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        let (dek_read, release_dek_read) = service.hold_next_unencrypted_read().await;
        let rotate_between_reads = async {
            dek_read.await.unwrap();
            let mut guard = rotator.session_context().await;
            crate::dek_rotation::rotate_dek(guard.as_mut(), &metrics::get_global_metrics())
                .await
                .unwrap();
            release_dek_read.send(()).unwrap();
        };
        let (response, ()) = tokio::time::timeout(Duration::from_secs(10), async {
            tokio::join!(
                syncer.key_sync_handler(key_sync_request(pm_uid, None)),
                rotate_between_reads
            )
        })
        .await
        .expect("key sync racing a DEK rotation did not finish within 10s");

        assert_eq!(response.unwrap().status, key_sync_response::Status::Success as i32);
        assert_eq!(tags_of(&syncer, &memory_id).await, Some(vec!["rotated".to_string()]));
        assert_eq!(unlabeled_counter(&harness, "db_decryption_failures"), 0);
    }

    /// If the persistence worker is gone when a session ends, the session
    /// cannot be handed over for persisting, and that is counted.
    #[tokio::test(flavor = "multi_thread")]
    async fn closed_persistence_channel_counts_enqueue_failure() {
        let harness = test_metrics();
        let (handler, persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let pm_uid = "closed_persistence_channel_user";
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        drop(persistence_rx);
        drop(handler);

        assert_eq!(unlabeled_counter(&harness, "persistence_enqueue_failures"), 1);
        // The session was counted in the queue size before the send, and
        // uncounted when the send failed.
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 0);
    }

    /// The `rpc_count` series for `request_type`.
    fn request_series(request_type: &str) -> Attrs {
        attrs(&[("request_type", request_type)])
    }

    /// The `rpc_failure_count` series for `request_type` and `status_code`.
    fn failure_series(request_type: &str, status_code: &str) -> Attrs {
        attrs(&[("request_type", request_type), ("status_code", status_code)])
    }

    /// A request that cannot be decoded fails the call, and is counted under
    /// its own request type and the total.
    #[tokio::test(flavor = "multi_thread")]
    async fn handle_counts_undecodable_request() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let before = harness.collect();

        let error = handler.handle(&[0xFF; 4]).await.unwrap_err();

        assert_eq!(error.code(), tonic::Code::Internal);
        let snapshot = harness.collect();
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_count"),
            BTreeMap::from([(request_series("DeserializationFailure"), 1)])
        );
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_failure_count"),
            BTreeMap::from([
                (failure_series("DeserializationFailure", "INTERNAL"), 1),
                (failure_series("total", "INTERNAL"), 1),
            ])
        );
    }

    /// Handles `request`, which must fail in-band, and returns the code of the
    /// error in the response.
    async fn handle_expecting_error(
        handler: &SealedMemorySessionHandler,
        request: SealedMemoryRequest,
    ) -> tonic::Code {
        let request_id = request.request_id;
        let response = handler.handle(&request.encode_to_vec()).await.unwrap();
        let response = SealedMemoryResponse::decode(response.as_slice()).unwrap();
        assert_eq!(response.request_id, request_id);
        match response.response {
            Some(sealed_memory_response::Response::Error(status)) => tonic::Code::from(status.code),
            other => panic!("expected an error response, got {other:?}"),
        }
    }

    /// A request without a request variant gets an in-band error, and is
    /// counted under its own request type and the total.
    #[tokio::test(flavor = "multi_thread")]
    async fn handle_counts_empty_request() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let before = harness.collect();

        let request = SealedMemoryRequest { request: None, request_id: 7 };
        assert_eq!(handle_expecting_error(&handler, request).await, tonic::Code::InvalidArgument);

        let snapshot = harness.collect();
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_count"),
            BTreeMap::from([(request_series("EmptyRequest"), 1)])
        );
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_failure_count"),
            BTreeMap::from([
                (failure_series("EmptyRequest", "INVALID_ARGUMENT"), 1),
                (failure_series("total", "INVALID_ARGUMENT"), 1),
            ])
        );
    }

    /// A failed request of any variant gets an in-band error, and is counted
    /// once under its variant and once under the total, with the error's code.
    ///
    /// A failure to serialize the response would be counted the same way, but
    /// isn't tested: encoding a response into a `Vec` cannot fail.
    #[tokio::test(flavor = "multi_thread")]
    async fn handle_counts_failed_requests_of_every_variant() {
        use sealed_memory_request::Request as RequestVariant;
        const INVALID_ARGUMENT: (tonic::Code, &str) =
            (tonic::Code::InvalidArgument, "INVALID_ARGUMENT");
        const INTERNAL: (tonic::Code, &str) = (tonic::Code::Internal, "INTERNAL");
        const FAILED_PRECONDITION: (tonic::Code, &str) =
            (tonic::Code::FailedPrecondition, "FAILED_PRECONDITION");

        let db_addr = start_test_db().await;
        // Key sync fails for a user whose stored info can't be decoded.
        let corrupt_pm_uid = "corrupt_user_info_user";
        let (handler, _persistence_rx) = connect_handler(db_addr);
        let mut db_client = handler.db_client.get_or_connect().await.unwrap();
        db_client
            .add_unencrypted_blob(
                DataBlob { id: corrupt_pm_uid.to_string(), blob: vec![0xFF; 4] },
                None,
            )
            .await
            .unwrap();

        #[allow(deprecated)]
        let cases: Vec<(&str, RequestVariant, (tonic::Code, &str))> = vec![
            // Registration requires a key encryption key.
            (
                "UserRegistrationRequest",
                RequestVariant::UserRegistrationRequest(Default::default()),
                INVALID_ARGUMENT,
            ),
            (
                "KeySyncRequest",
                RequestVariant::KeySyncRequest(key_sync_request(corrupt_pm_uid, None)),
                INTERNAL,
            ),
            // Everything else requires a key sync first.
            (
                "AddMemoryRequest",
                RequestVariant::AddMemoryRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "AddMemoriesRequest",
                RequestVariant::AddMemoriesRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "GetMemoriesRequest",
                RequestVariant::GetMemoriesRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "ResetMemoryRequest",
                RequestVariant::ResetMemoryRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "GetMemoryByIdRequest",
                RequestVariant::GetMemoryByIdRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "GetMemoryByNameRequest",
                RequestVariant::GetMemoryByNameRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "DeleteMemoryRequest",
                RequestVariant::DeleteMemoryRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "GetMemoriesByIdRequest",
                RequestVariant::GetMemoriesByIdRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "SearchMemoriesRequest",
                RequestVariant::SearchMemoriesRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "GetDatabaseMetricsRequest",
                RequestVariant::GetDatabaseMetricsRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "SyncDatabaseRequest",
                RequestVariant::SyncDatabaseRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
            (
                "RotateDekRequest",
                RequestVariant::RotateDekRequest(Default::default()),
                FAILED_PRECONDITION,
            ),
        ];

        // The cases cover every variant: every request type that failures are
        // recorded under, other than those that aren't request variants.
        let not_variants = [
            "total",
            "Handshake",
            "DecryptionFailure",
            "DeserializationFailure",
            "EmptyRequest",
            "SessionStart",
        ];
        let variants: BTreeSet<String> = test_metrics()
            .collect()
            .counter_points("rpc_failure_count")
            .keys()
            .flatten()
            .filter(|(key, value)| key == "request_type" && !not_variants.contains(&value.as_str()))
            .map(|(_, value)| value.clone())
            .collect();
        let tested: BTreeSet<String> = cases.iter().map(|(name, _, _)| name.to_string()).collect();
        assert_eq!(tested, variants);

        for (name, request, (code, code_name)) in cases {
            let harness = test_metrics();
            let (handler, _persistence_rx) =
                connect_handler_with_metrics(db_addr, harness.metrics.clone());
            let before = harness.collect();

            let request = SealedMemoryRequest { request: Some(request), request_id: 7 };
            assert_eq!(handle_expecting_error(&handler, request).await, code, "{name}");

            let snapshot = harness.collect();
            assert_eq!(
                snapshot.counter_increments(&before, "rpc_count"),
                BTreeMap::from([(request_series(name), 1)]),
                "{name}"
            );
            assert_eq!(
                snapshot.counter_increments(&before, "rpc_failure_count"),
                BTreeMap::from([
                    (failure_series(name, code_name), 1),
                    (failure_series("total", code_name), 1)
                ]),
                "{name}"
            );
        }
    }

    /// A request that succeeds is not counted as failed, even if its response
    /// reports an unsuccessful status.
    #[tokio::test(flavor = "multi_thread")]
    async fn handle_does_not_count_successful_request_as_failed() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let before = harness.collect();

        let request = SealedMemoryRequest {
            request: Some(sealed_memory_request::Request::KeySyncRequest(key_sync_request(
                "unregistered_user",
                None,
            ))),
            request_id: 7,
        };
        let response = handler.handle(&request.encode_to_vec()).await.unwrap();

        match SealedMemoryResponse::decode(response.as_slice()).unwrap().response {
            Some(sealed_memory_response::Response::KeySyncResponse(response)) => {
                assert_eq!(response.status(), key_sync_response::Status::InvalidPmUid)
            }
            other => panic!("expected a key sync response, got {other:?}"),
        }
        let snapshot = harness.collect();
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_count"),
            BTreeMap::from([(request_series("KeySyncRequest"), 1)])
        );
        assert_eq!(snapshot.counter_increments(&before, "rpc_failure_count"), BTreeMap::new());
    }

    /// Enough deleted memories make a sync optimize the database first.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_optimizes_after_many_deletes() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let pm_uid = "optimize_user";
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        // Optimizing needs strictly more than `OPTIMIZE_DOC_THRESHOLD` deleted
        // documents, so add and delete one more than that.
        let memories = (0..=persistence_worker::OPTIMIZE_DOC_THRESHOLD)
            .map(|_| memory_expiring_in_an_hour())
            .collect();
        let added = handler.add_memories_handler(AddMemoriesRequest { memories }).await.unwrap();
        let ids = added
            .results
            .into_iter()
            .map(|add_result| match add_result.result {
                Some(add_memories_response::add_memory_result::Result::Id(id)) => id,
                other => panic!("failed to add memory: {other:?}"),
            })
            .collect();
        handler.delete_memory_handler(DeleteMemoryRequest { ids }).await.unwrap();
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        assert_eq!(histogram_count(&harness, "db_optimize_latency"), 1);
    }

    /// If deleting the blobs of deleted memories fails after a successful
    /// persist, the blobs that are left behind are counted.
    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_counts_orphaned_blob_deletes() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let harness = test_metrics();
        let (handler, _persistence_rx) = connect_handler_with_metrics(
            start_test_db_with_service(service.clone()).await,
            harness.metrics.clone(),
        );
        let pm_uid = "orphaned_blob_user";
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let id = add_memory(&handler).await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        handler.delete_memory_handler(DeleteMemoryRequest { ids: vec![id] }).await.unwrap();
        // Inject a host DeleteBlobs failure so the deferred blob delete fails.
        service.fail_next_delete_blobs(tonic::Code::Unavailable, 1).await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        assert_eq!(unlabeled_counter(&harness, "orphaned_blob_deletes"), 1);
    }

    /// Ending a session counts it in the persist queue size as soon as it is
    /// queued, and the gauge returns to 0 once the worker drains the queue.
    /// Recording the remaining queue size when the worker picks up a session
    /// is covered by
    /// `persistence_service_queues_session_when_at_max_concurrency`.
    #[tokio::test(flavor = "multi_thread")]
    async fn persist_queue_size_counts_queued_sessions() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let harness = test_metrics();
        let queue_size = || harness.collect().gauge("db_persist_queue_size", &[]);
        let (persistence, persistence_rx) = PersistenceQueue::new();
        let tracker = persistence.tracker().clone();
        for pm_uid in ["queue_size_user_1", "queue_size_user_2"] {
            let handler = connect_handler_with_persistence(
                db_addr,
                harness.metrics.clone(),
                persistence.clone(),
            );
            start_session_with_changes(&handler, pm_uid).await;
            drop(handler);
        }
        drop(persistence);
        // Both sessions are queued before the worker runs.
        assert_eq!(queue_size(), 2);
        assert_eq!(tracker.pending(), 2);

        persistence_worker::run_persistence_service(persistence_rx, harness.metrics.clone()).await;
        assert_eq!(queue_size(), 0);
        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 0);
        assert_eq!((tracker.pending(), tracker.saved(), tracker.failed()), (0, 2, 0));
    }

    /// A session that cannot be persisted is counted by the persistence
    /// worker.
    #[tokio::test(flavor = "multi_thread")]
    async fn persistence_service_counts_persist_failures() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let harness = test_metrics();
        let (handler, _persistence_rx) = connect_handler_with_metrics(
            start_test_db_with_service(service.clone()).await,
            harness.metrics.clone(),
        );
        let pm_uid = "persist_failure_user";
        start_session_with_changes(&handler, pm_uid).await;
        // Another writer stored a database this session cannot rebase onto.
        store_undecryptable_metadata_blob(&service, pm_uid).await;

        let before = harness.collect();
        let sync = SealedMemoryRequest {
            request: Some(sealed_memory_request::Request::SyncDatabaseRequest(
                SyncDatabaseRequest::default(),
            )),
            request_id: 7,
        };
        assert_eq!(handle_expecting_error(&handler, sync).await, tonic::Code::Internal);
        // A failed SyncDatabase is not a lost database: the error goes back to
        // the client, and the changes stay in the session for the persistence
        // worker. So it is counted as a failed SyncDatabaseRequest, not in
        // `db_persist_failures`.
        assert_eq!(
            harness.collect().counter_increments(&before, "rpc_failure_count"),
            BTreeMap::from([
                (failure_series("SyncDatabaseRequest", "INTERNAL"), 1),
                (failure_series("total", "INTERNAL"), 1),
            ])
        );
        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 0);
        // The sync failed to decrypt the stored database when rebasing onto it.
        assert_eq!(unlabeled_counter(&harness, "db_decryption_failures"), 1);

        let (persistence, persistence_rx) = PersistenceQueue::new();
        let tracker = persistence.tracker().clone();
        persistence.enqueue(handler.session_context().await.take().unwrap()).unwrap();
        drop(persistence);
        persistence_worker::run_persistence_service(persistence_rx, harness.metrics.clone()).await;

        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 1);
        assert_eq!((tracker.pending(), tracker.saved(), tracker.failed()), (0, 0, 1));
        // The worker's write hit a version conflict, and it failed to decrypt
        // the stored database when rebasing onto it.
        assert_eq!(unlabeled_counter(&harness, "db_decryption_failures"), 2);
        // Nothing was persisted, so no persist (or database size) is recorded.
        for name in [
            "db_size",
            "db_save_speed",
            "db_persist_latency",
            "db_persist_latency_with_retries",
            "db_persist_attempts",
        ] {
            assert!(!harness.collect().names().contains(name), "{name}");
        }
    }

    /// Up to `MAX_CONCURRENT_PERSISTS` (8) distinct-user sessions persist
    /// concurrently and all succeed.
    #[tokio::test(flavor = "multi_thread")]
    async fn persistence_service_persists_max_concurrent_sessions() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let harness = test_metrics();
        let mut contexts = Vec::new();
        for i in 0..persistence_worker::MAX_CONCURRENT_PERSISTS {
            let pm_uid = format!("concurrent_user_{i}");
            let (handler, _persistence_rx) =
                connect_handler_with_metrics(db_addr, harness.metrics.clone());
            start_session_with_changes(&handler, &pm_uid).await;
            contexts.push(handler.session_context().await.take().unwrap());
        }

        let (persistence_tx, persistence_rx) = mpsc::unbounded_channel();
        let worker = tokio::spawn(persistence_worker::run_persistence_service(
            persistence_rx,
            harness.metrics.clone(),
        ));

        // Hold each of the 8 writes inside `write_metadata_blob_stream` before
        // sending the next one, proving all 8 tasks execute concurrently.
        let mut releases = Vec::with_capacity(persistence_worker::MAX_CONCURRENT_PERSISTS);
        for (i, context) in contexts.into_iter().enumerate() {
            let (arrived, release) = service.hold_next_metadata_write().await;
            persistence_tx.send(context).unwrap();
            tokio::time::timeout(Duration::from_secs(30), arrived)
                .await
                .unwrap_or_else(|_| panic!("concurrent session {i} never reached write"))
                .unwrap();
            releases.push(release);
        }
        drop(persistence_tx);

        for release in releases {
            release.send(()).unwrap();
        }
        worker.await.unwrap();

        for i in 0..persistence_worker::MAX_CONCURRENT_PERSISTS {
            let pm_uid = format!("concurrent_user_{i}");
            assert_eq!(service.get_metdata_blob_inner(&pm_uid).await.unwrap().version, "1");
        }
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 0);
        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 0);
    }

    /// When `MAX_CONCURRENT_PERSISTS` (8) tasks are already persisting, an
    /// additional session stays queued in the channel rather than being
    /// dropped or writing immediately, and is persisted as soon as a slot frees
    /// up.
    #[tokio::test(flavor = "multi_thread")]
    async fn persistence_service_queues_session_when_at_max_concurrency() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let harness = test_metrics();
        let total_sessions = persistence_worker::MAX_CONCURRENT_PERSISTS + 1;
        let mut contexts = Vec::new();
        for i in 0..total_sessions {
            let pm_uid = format!("overflow_user_{i}");
            let (handler, _persistence_rx) =
                connect_handler_with_metrics(db_addr, harness.metrics.clone());
            start_session_with_changes(&handler, &pm_uid).await;
            contexts.push(handler.session_context().await.take().unwrap());
        }

        let (persistence_tx, persistence_rx) = mpsc::unbounded_channel();
        let worker = tokio::spawn(persistence_worker::run_persistence_service(
            persistence_rx,
            harness.metrics.clone(),
        ));

        let mut context_iter = contexts.into_iter();
        let mut releases = Vec::with_capacity(persistence_worker::MAX_CONCURRENT_PERSISTS);
        for i in 0..persistence_worker::MAX_CONCURRENT_PERSISTS {
            let (arrived, release) = service.hold_next_metadata_write().await;
            persistence_tx.send(context_iter.next().unwrap()).unwrap();
            tokio::time::timeout(Duration::from_secs(30), arrived)
                .await
                .unwrap_or_else(|_| panic!("persisting session {i} never reached write"))
                .unwrap();
            releases.push(release);
        }

        // All 8 worker slots are now occupied. Arm a hold for the 9th write
        // and send the 9th session, counting it in the queue size as
        // `SealedMemorySessionHandler::drop` does.
        let (mut arrived_9th, release_9th) = service.hold_next_metadata_write().await;
        harness.metrics.inc_db_persist_queue_size();
        persistence_tx.send(context_iter.next().unwrap()).unwrap();
        drop(persistence_tx);
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 1);

        // Because all 8 slots are still held, the worker must leave the 9th
        // session in the channel, so it must not reach
        // `write_metadata_blob_stream`.
        tokio::time::sleep(Duration::from_millis(200)).await;
        assert!(arrived_9th.try_recv().is_err());
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 1);

        // Free one slot; the worker must now take the 9th session off the
        // channel and persist it.
        releases.remove(0).send(()).unwrap();
        tokio::time::timeout(Duration::from_secs(30), arrived_9th)
            .await
            .expect("queued 9th session never started after a slot opened")
            .unwrap();
        // The worker recorded the remaining queue size when the 9th session
        // picked up the freed slot.
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 0);

        release_9th.send(()).unwrap();
        for release in releases {
            release.send(()).unwrap();
        }
        worker.await.unwrap();

        for i in 0..total_sessions {
            let pm_uid = format!("overflow_user_{i}");
            assert_eq!(service.get_metdata_blob_inner(&pm_uid).await.unwrap().version, "1");
        }
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 0);
        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 0);
    }

    /// `MAX_CONCURRENT_PERSISTS` (8) sessions for the same `uid` persist
    /// concurrently: each one starts writing while the earlier ones' writes
    /// are still held. Once released, every write that loses the version
    /// check rebases onto the latest persisted database and retries, so all
    /// memories survive and no persist fails.
    #[tokio::test(flavor = "multi_thread")]
    async fn persistence_service_persists_same_uid_concurrently() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let harness = test_metrics();
        let pm_uid = "same_uid_concurrent_user";

        let mut memories = Vec::new();
        let mut contexts = Vec::new();
        for i in 0..persistence_worker::MAX_CONCURRENT_PERSISTS {
            let (handler, _rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
            if i == 0 {
                handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
            }
            handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
            memories.push(add_memory(&handler).await);
            contexts.push(handler.session_context().await.take().unwrap());
        }

        let (persistence_tx, persistence_rx) = mpsc::unbounded_channel();
        let worker = tokio::spawn(persistence_worker::run_persistence_service(
            persistence_rx,
            harness.metrics.clone(),
        ));

        // Each session for the same uid must reach its write while the writes
        // of the sessions sent before it are still held.
        let mut releases = Vec::with_capacity(persistence_worker::MAX_CONCURRENT_PERSISTS);
        for (i, context) in contexts.into_iter().enumerate() {
            let (arrived, release) = service.hold_next_metadata_write().await;
            persistence_tx.send(context).unwrap();
            tokio::time::timeout(Duration::from_secs(30), arrived)
                .await
                .unwrap_or_else(|_| {
                    panic!(
                        "same-uid session {i} never reached write while earlier writes were held"
                    )
                })
                .unwrap();
            releases.push(release);
        }
        drop(persistence_tx);

        // Release all writes. Exactly one write commits per version, and each
        // commit appends a "1" to the version.
        for release in releases {
            release.send(()).unwrap();
        }
        worker.await.unwrap();

        assert_eq!(
            service.get_metdata_blob_inner(pm_uid).await.unwrap().version,
            "1".repeat(persistence_worker::MAX_CONCURRENT_PERSISTS)
        );
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 0);
        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 0);

        let (fresh, _fresh_rx) = connect_handler(db_addr);
        fresh.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        for memory in &memories {
            assert!(memory_is_readable(&fresh, memory).await, "memory {memory} was lost");
        }
    }

    /// If a spawned persistence task panics, the coordinator records a failure,
    /// reaping the panicked task frees its worker slot, and other
    /// sessions (including another session for the same `uid`) continue
    /// persisting normally.
    #[tokio::test(flavor = "multi_thread")]
    async fn persistence_service_recovers_from_task_panic() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let harness = test_metrics();
        let panic_uid = "panic_recovery_user";
        let healthy_uid = "healthy_neighbor_user";

        let (bad_handler, _bad_rx) = connect_handler_with_metrics(db_addr, harness.metrics.clone());
        start_session_with_changes(&bad_handler, panic_uid).await;
        let mut bad_context = bad_handler.session_context().await.take().unwrap();
        // AES-GCM key initialization panics when the DEK length is not 32
        // bytes.
        *bad_context.dek = vec![0u8; 7];

        let (retry_handler, _retry_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        retry_handler.key_sync_handler(key_sync_request(panic_uid, None)).await.unwrap();
        add_memory(&retry_handler).await;
        let retry_context = retry_handler.session_context().await.take().unwrap();

        let (healthy_handler, _healthy_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        start_session_with_changes(&healthy_handler, healthy_uid).await;
        let healthy_context = healthy_handler.session_context().await.take().unwrap();

        let (persistence_tx, persistence_rx) = mpsc::unbounded_channel();
        persistence_tx.send(bad_context).unwrap();
        persistence_tx.send(retry_context).unwrap();
        persistence_tx.send(healthy_context).unwrap();
        drop(persistence_tx);

        persistence_worker::run_persistence_service(persistence_rx, harness.metrics.clone()).await;

        assert_eq!(unlabeled_counter(&harness, "db_persist_failures"), 1);
        assert_eq!(service.get_metdata_blob_inner(panic_uid).await.unwrap().version, "1");
        assert_eq!(service.get_metdata_blob_inner(healthy_uid).await.unwrap().version, "1");
        assert_eq!(harness.collect().gauge("db_persist_queue_size", &[]), 0);
    }

    /// A session that is persisted on close stays counted in `active_sessions`
    /// while its context waits in the persistence queue, and stops being
    /// counted only once the persistence worker drops the context.
    #[tokio::test(flavor = "multi_thread")]
    async fn session_guard_follows_context_into_persistence_queue() {
        let counter = crate::admission::SessionCounter::new(metrics::get_global_metrics());
        let (handler, mut persistence_rx) = setup_handler().await;
        let handler = handler.with_session_guard(counter.try_acquire(1).unwrap());
        assert_eq!(counter.active(), 1);

        let pm_uid = "session_guard_persist_user";
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        drop(handler);
        // Handler gone, but the context (and its Icing instance) is queued.
        assert_eq!(counter.active(), 1);
        let context = persistence_rx.recv().await.expect("context should be queued");
        assert!(context.session_guard.is_some());
        assert_eq!(counter.active(), 1);
        drop(context);
        assert_eq!(counter.active(), 0);
    }

    /// Without a session context (no key sync) or with persistence disabled,
    /// it stops being counted as soon as the handler is dropped.
    #[tokio::test(flavor = "multi_thread")]
    async fn session_guard_released_on_handler_drop_without_persistence() {
        let counter = crate::admission::SessionCounter::new(metrics::get_global_metrics());

        let (handler, _persistence_rx) = setup_handler().await;
        let handler = handler.with_session_guard(counter.try_acquire(1).unwrap());
        assert_eq!(counter.active(), 1);
        drop(handler);
        assert_eq!(counter.active(), 0);

        let (handler, mut persistence_rx) = setup_handler().await;
        let handler = handler.with_session_guard(counter.try_acquire(1).unwrap());
        let pm_uid = "session_guard_no_persist_user";
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler
            .key_sync_handler(key_sync_request(
                pm_uid,
                Some(SessionConfig { disable_persistence_on_close: true }),
            ))
            .await
            .unwrap();
        drop(handler);
        assert_eq!(counter.active(), 0);
        assert!(persistence_rx.try_recv().is_err());
    }

    /// A duplicated name is a state the caller has to repair, not a server
    /// fault. It must not be reported as `Internal`, which reads as "retry" and
    /// would have a client spinning forever on a condition no retry can clear.
    #[tokio::test]
    async fn duplicate_name_maps_to_failed_precondition() {
        let err = anyhow::Error::from(DuplicateMemoryName {
            name: "shared.name".to_string(),
            ids: vec!["mem_a".to_string(), "mem_b".to_string()],
        })
        .context("looking up memory by name");

        let status = SealedMemorySessionHandler::name_lookup_status(err, "unused");

        assert_eq!(status.code(), tonic::Code::FailedPrecondition);
        // The ids are the client's only handle on which memories to delete, so
        // they have to survive into the message.
        assert!(status.message().contains("mem_a"), "message was: {}", status.message());
        assert!(status.message().contains("mem_b"), "message was: {}", status.message());
        assert!(status.message().contains("shared.name"), "message was: {}", status.message());
    }

    /// Anything that is not a name conflict keeps the old behaviour, so a real
    /// infrastructure failure is not mistaken for a caller problem.
    #[tokio::test]
    async fn other_name_lookup_errors_stay_internal() {
        let err = anyhow::anyhow!("icing exploded");

        let status = SealedMemorySessionHandler::name_lookup_status(err, "getting memory by name");

        assert_eq!(status.code(), tonic::Code::Internal);
        assert!(status.message().contains("icing exploded"), "message was: {}", status.message());
    }

    /// New sessions are rejected past 80% RAM utilization while follow-up RPCs
    /// on an already-open session continue to succeed until RAM utilization
    /// exceeds 90%, at which point follow-up RPCs are rejected with
    /// `RESOURCE_EXHAUSTED`.
    #[tokio::test(flavor = "multi_thread")]
    async fn handle_rejects_followup_requests_when_memory_exceeds_90_pct() {
        use std::{
            path::Path,
            sync::atomic::{AtomicU64, Ordering},
        };

        use crate::admission::{
            DEFAULT_MAX_ACTIVE_SESSIONS, DEFAULT_MAX_MAP_COUNT_RATIO, MapCountMonitor,
        };

        let harness = test_metrics();
        let available = Arc::new(AtomicU64::new(500));
        let available_for_reader = available.clone();
        let monitor = MapCountMonitor::new(
            Path::new("/nonexistent/maps"),
            Path::new("/nonexistent/max_map_count"),
            Duration::ZERO,
        );
        let admission = Arc::new(
            AdmissionController::new(
                DEFAULT_MAX_ACTIVE_SESSIONS,
                DEFAULT_MAX_MAP_COUNT_RATIO,
                crate::meminfo::DEFAULT_MIN_AVAILABLE_MEMORY_RATIO,
                crate::meminfo::DEFAULT_REQUEST_MIN_AVAILABLE_MEMORY_RATIO,
                monitor,
                harness.metrics.clone(),
            )
            .with_meminfo_reader(Arc::new(move || {
                Ok(crate::meminfo::MemoryInfo {
                    total_bytes: 1000,
                    available_bytes: available_for_reader.load(Ordering::Acquire),
                })
            })),
        );

        let guard = admission.admit().unwrap();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let handler = handler.with_session_guard(guard).with_admission(admission.clone());

        // Push RAM utilization to 85% (15% available): new sessions are now
        // rejected at the 80% threshold, while follow-up RPCs on the
        // already-open session still succeed.
        available.store(150, Ordering::Release);
        assert_eq!(admission.admit().unwrap_err().code(), tonic::Code::ResourceExhausted);

        let pm_uid = "followup_low_memory_user";
        handler
            .handle(
                &SealedMemoryRequest {
                    request: Some(sealed_memory_request::Request::UserRegistrationRequest(
                        registration_request(pm_uid),
                    )),
                    request_id: 1,
                }
                .encode_to_vec(),
            )
            .await
            .unwrap();
        handler
            .handle(
                &SealedMemoryRequest {
                    request: Some(sealed_memory_request::Request::KeySyncRequest(
                        key_sync_request(pm_uid, None),
                    )),
                    request_id: 2,
                }
                .encode_to_vec(),
            )
            .await
            .unwrap();

        // Push RAM utilization over 90% (9% available < 10% threshold).
        available.store(90, Ordering::Release);
        let before = harness.collect();

        let add_req = SealedMemoryRequest {
            request: Some(sealed_memory_request::Request::AddMemoryRequest(AddMemoryRequest {
                memory: Some(memory_expiring_in_an_hour()),
            })),
            request_id: 3,
        };
        assert_eq!(handle_expecting_error(&handler, add_req).await, tonic::Code::ResourceExhausted);

        let snapshot = harness.collect();
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_count"),
            BTreeMap::from([(request_series("AddMemoryRequest"), 1)])
        );
        assert_eq!(
            snapshot.counter_increments(&before, "rpc_failure_count"),
            BTreeMap::from([
                (failure_series("AddMemoryRequest", "RESOURCE_EXHAUSTED"), 1),
                (failure_series("total", "RESOURCE_EXHAUSTED"), 1),
            ])
        );
        // `session_rejected` counts only new session rejections, not follow-up
        // RPCs.
        assert_eq!(snapshot.counter_increments(&before, "session_rejected"), BTreeMap::new());

        // Once RAM drops back into the 80%..=90% band (85% used), the open
        // session can execute RPCs again while new sessions remain blocked.
        available.store(150, Ordering::Release);
        assert_eq!(admission.admit().unwrap_err().code(), tonic::Code::ResourceExhausted);
        let id = add_memory(&handler).await;
        assert!(memory_is_readable(&handler, &id).await);
    }

    /// Once a drain has started, every request on an open session, reads
    /// included, is refused so that the client retries on another server.
    #[tokio::test(flavor = "multi_thread")]
    async fn requests_are_refused_once_draining() {
        let drain = Arc::new(DrainController::default());
        let (handler, _persistence_rx) = connect_draining_handler(start_test_db().await, &drain);
        start_session_with_changes(&handler, "draining_user").await;
        let read = SealedMemoryRequest {
            request: Some(sealed_memory_request::Request::GetDatabaseMetricsRequest(
                GetDatabaseMetricsRequest {},
            )),
            ..Default::default()
        };
        assert!(handler.handle(&read.encode_to_vec()).await.is_ok());

        drain.start_draining();

        let response = SealedMemoryResponse::decode(
            handler.handle(&read.encode_to_vec()).await.unwrap().as_slice(),
        )
        .unwrap();
        let Some(sealed_memory_response::Response::Error(error)) = response.response else {
            panic!("expected an error response, got {response:?}");
        };
        assert_eq!(error.code, tonic::Code::Unavailable as i32);
    }

    /// The drain controller sees a handler's session while the handler is
    /// alive and forgets it once the handler is dropped.
    #[tokio::test(flavor = "multi_thread")]
    async fn drain_controller_tracks_handler_lifetime() {
        let drain = Arc::new(DrainController::default());
        let (handler, _persistence_rx) = connect_draining_handler(start_test_db().await, &drain);
        start_session_with_changes(&handler, "tracked_user").await;

        let live = drain.live_sessions();
        assert_eq!(live.len(), 1);
        assert!(live[0].read().await.is_some());
        drop(live);

        drop(handler);
        assert!(drain.live_sessions().is_empty());
    }

    /// A handler dropped while a drain holds its session lock still persists
    /// whatever the drain left behind, once the lock is free.
    #[tokio::test(flavor = "multi_thread")]
    async fn handler_dropped_while_session_is_locked_persists_afterwards() {
        let drain = Arc::new(DrainController::default());
        let (handler, mut persistence_rx) = connect_draining_handler(start_test_db().await, &drain);
        start_session_with_changes(&handler, "locked_user").await;
        let slot = drain.live_sessions().pop().unwrap();

        let guard = slot.write().await;
        drop(handler);
        assert!(persistence_rx.try_recv().is_err(), "persisted while the slot was locked");
        drop(guard);

        let context =
            tokio::time::timeout(Duration::from_secs(5), persistence_rx.recv()).await.unwrap();
        assert!(context.is_some(), "the session was never queued for persistence");
    }

    mod drain {
        use sealed_memory_rust_proto::oak::private_memory::DrainResponse;

        use super::*;

        const DRAIN_TIMEOUT: Duration = Duration::from_secs(30);

        /// A persistence queue with a worker consuming it.
        fn start_persistence_worker() -> PersistenceQueue {
            let (persistence, persistence_rx) = PersistenceQueue::new();
            tokio::spawn(persistence_worker::run_persistence_service(
                persistence_rx,
                metrics::get_global_metrics(),
            ));
            persistence
        }

        async fn key_synced_handler(
            db_addr: SocketAddr,
            drain: &Arc<DrainController>,
            pm_uid: &str,
            session_config: Option<SessionConfig>,
        ) -> (SealedMemorySessionHandler, mpsc::UnboundedReceiver<UserSessionContext>) {
            let (handler, persistence_rx) = connect_draining_handler(db_addr, drain);
            handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
            handler.key_sync_handler(key_sync_request(pm_uid, session_config)).await.unwrap();
            (handler, persistence_rx)
        }

        /// Whether `id` is persisted for `pm_uid`, as seen from a new session.
        async fn is_persisted(db_addr: SocketAddr, pm_uid: &str, id: &str) -> bool {
            let (handler, _persistence_rx) = connect_handler(db_addr);
            handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
            memory_is_readable(&handler, id).await
        }

        /// The breaking case: an acknowledged write on a session that is still
        /// open survives a stop, and every open session lands in exactly one
        /// bucket of the response.
        #[tokio::test(flavor = "multi_thread")]
        async fn drain_persists_open_sessions_and_reports_each_bucket() {
            let db_addr = start_test_db().await;
            let drain = Arc::new(DrainController::default());
            let (dirty, mut rx_dirty) =
                key_synced_handler(db_addr, &drain, "drain_dirty", None).await;
            let id = add_memory(&dirty).await;
            let opted_out = Some(SessionConfig { disable_persistence_on_close: true });
            let (skipped, mut rx_skipped) =
                key_synced_handler(db_addr, &drain, "drain_skipped", opted_out).await;
            add_memory(&skipped).await;
            // A new user's database counts as changed until its first persist,
            // so a clean session is one that has synced.
            let (clean, _rx3) = key_synced_handler(db_addr, &drain, "drain_clean", None).await;
            clean.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
            let (_not_synced, _rx4) = connect_draining_handler(db_addr, &drain);
            assert!(!is_persisted(db_addr, "drain_dirty", &id).await);

            let response = drain.drain(DRAIN_TIMEOUT, &start_persistence_worker()).await.unwrap();

            assert_eq!(
                response,
                DrainResponse {
                    sessions_saved: 1,
                    sessions_skipped: 1,
                    sessions_clean: 1,
                    ..Default::default()
                }
            );
            assert!(is_persisted(db_addr, "drain_dirty", &id).await);
            // The drain took the contexts; dropping the handlers persists
            // nothing more.
            drop((dirty, skipped));
            assert!(rx_dirty.try_recv().is_err() && rx_skipped.try_recv().is_err());
        }

        /// A persist that fails is reported as failed, never as done.
        #[tokio::test(flavor = "multi_thread")]
        async fn drain_counts_failed_persists() {
            let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
            let db_addr = start_test_db_with_service(service.clone()).await;
            let drain = Arc::new(DrainController::default());
            let (handler, _rx) = key_synced_handler(db_addr, &drain, "drain_failing", None).await;
            add_memory(&handler).await;
            store_undecryptable_metadata_blob(&service, "drain_failing").await;

            let response = drain.drain(DRAIN_TIMEOUT, &start_persistence_worker()).await.unwrap();

            assert_eq!(response, DrainResponse { sessions_failed: 1, ..Default::default() });
        }

        /// A persist still running at the deadline is reported as left over,
        /// and keeps running: the enclave may still have time before it stops.
        #[tokio::test(flavor = "multi_thread")]
        async fn drain_reports_persists_that_outlive_the_timeout_as_left_over() {
            let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
            let db_addr = start_test_db_with_service(service.clone()).await;
            let drain = Arc::new(DrainController::default());
            let (handler, _rx) = key_synced_handler(db_addr, &drain, "drain_slow", None).await;
            let id = add_memory(&handler).await;
            let (arrived, release) = service.hold_next_metadata_write().await;
            let persistence = start_persistence_worker();

            let response = drain.drain(Duration::from_millis(500), &persistence).await.unwrap();

            assert_eq!(response, DrainResponse { sessions_left_over: 1, ..Default::default() });
            arrived.await.unwrap();
            release.send(()).unwrap();
            persistence.tracker().wait_idle(Instant::now() + DRAIN_TIMEOUT).await;
            assert!(is_persisted(db_addr, "drain_slow", &id).await);
        }

        /// A drain persists a session once the request running on it is done.
        /// (The session lock already stops it from taking a busy session.)
        #[tokio::test(flavor = "multi_thread")]
        async fn drain_waits_for_the_request_running_on_a_session() {
            let db_addr = start_test_db().await;
            let drain = Arc::new(DrainController::default());
            let (handler, _rx) = key_synced_handler(db_addr, &drain, "drain_busy", None).await;
            add_memory(&handler).await;
            // Stands in for a request holding the session while it runs.
            let in_flight = drain.live_sessions().pop().unwrap();
            let guard = in_flight.write().await;

            let draining = {
                let drain = drain.clone();
                tokio::spawn(async move {
                    drain.drain(DRAIN_TIMEOUT, &start_persistence_worker()).await.unwrap()
                })
            };
            drop(guard);

            let response = draining.await.unwrap();
            assert_eq!(response, DrainResponse { sessions_saved: 1, ..Default::default() });
        }

        /// A session still running a request at the deadline is reported as
        /// left over.
        #[tokio::test(flavor = "multi_thread")]
        async fn drain_reports_sessions_busy_at_the_deadline_as_left_over() {
            let db_addr = start_test_db().await;
            let drain = Arc::new(DrainController::default());
            let (handler, _rx) =
                key_synced_handler(db_addr, &drain, "drain_busy_deadline", None).await;
            add_memory(&handler).await;
            // Stands in for a request that outlives the drain.
            let in_flight = drain.live_sessions().pop().unwrap();
            let _guard = in_flight.write().await;

            let response =
                drain.drain(Duration::from_millis(100), &start_persistence_worker()).await.unwrap();

            assert_eq!(response, DrainResponse { sessions_left_over: 1, ..Default::default() });
        }

        /// Only one drain runs; a concurrent one is refused and the session is
        /// persisted exactly once.
        #[tokio::test(flavor = "multi_thread")]
        async fn concurrent_drain_is_refused() {
            let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
            let db_addr = start_test_db_with_service(service.clone()).await;
            let drain = Arc::new(DrainController::default());
            let (handler, _rx) = key_synced_handler(db_addr, &drain, "drain_twice", None).await;
            add_memory(&handler).await;
            let persistence = start_persistence_worker();

            let (first, second) = tokio::join!(
                drain.drain(DRAIN_TIMEOUT, &persistence),
                drain.drain(DRAIN_TIMEOUT, &persistence)
            );

            let (ok, refused) = if first.is_ok() { (first, second) } else { (second, first) };
            assert_eq!(ok.unwrap().sessions_saved, 1);
            assert_eq!(refused.unwrap_err().code(), tonic::Code::FailedPrecondition);
            // The test database appends one character to the version per write.
            let stored = service.metadata_database.lock().await;
            assert_eq!(stored["drain_twice"].version.len(), 1);
        }
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn rotation_that_cannot_restore_the_session_discards_it() {
        let service = Arc::new(SealedMemoryDatabaseServiceTestImpl::default());
        let db_addr = start_test_db_with_service(service.clone()).await;
        let pm_uid = "data_loss_user";
        let (handler, mut persistence_rx) = connect_handler(db_addr);
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let memory_id = add_tagged(&handler, "kept").await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        let stored_blobs_before = sorted_stored_blob_ids(&service).await;
        // Let the lock lapse while the commit is in flight, so the host refuses
        // it and the rotation has to roll back, which then fails.
        let (arrived, release) = service.hold_next_metadata_write().await;
        let lose_the_lock = async {
            arrived.await.unwrap();
            let lapsed = dek_rotation::DEFAULT_LOCK_LEASE + CLOCK_SKEW_MARGIN;
            service.lock_state.advance(lapsed + Duration::from_secs(1));
            release.send(()).unwrap();
        };

        let (result, ()) = FAIL_UNDO_REPOINT
            .scope((), async {
                tokio::join!(handler.rotate_dek_handler(RotateDekRequest {}), lose_the_lock)
            })
            .await;

        assert_eq!(result.unwrap_err().code(), tonic::Code::DataLoss);
        assert!(handler.session_context().await.is_none());
        assert_eq!(sorted_stored_blob_ids(&service).await, stored_blobs_before);
        drop(handler);
        assert!(persistence_rx.try_recv().is_err(), "discarded session was persisted");
        let (reader, _reader_rx) = connect_handler(db_addr);
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(tags_of(&reader, &memory_id).await, Some(vec!["kept".to_string()]));
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn rotate_dek_without_key_sync_is_a_failed_precondition() {
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(start_test_db().await, harness.metrics.clone());
        let status = handler.rotate_dek_handler(RotateDekRequest {}).await.unwrap_err();
        assert_eq!(status.code(), tonic::Code::FailedPrecondition);
        let snapshot = harness.collect();
        assert_eq!(
            snapshot.counter("dek_rotation_count", &[("response_type", "unauthenticated")]),
            1
        );
        let latency = snapshot.histogram(
            "dek_rotation_latency_ms",
            &[("status", "failure"), ("bytes_tier", "unknown"), ("blobs_tier", "unknown")],
        );
        assert_eq!(latency.count, 1);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn rotate_dek_keeps_memories_readable() {
        let db_addr = start_test_db().await;
        let pm_uid = "rotate_dek_user";
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let ids = [add_memory(&handler).await, add_memory(&handler).await];
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        let old_dek = handler.session_context().await.as_ref().unwrap().dek.clone();

        let response = handler.rotate_dek_handler(RotateDekRequest {}).await.unwrap();

        assert_eq!(response.reencrypted_memories_count, 2);
        assert!(response.reencrypted_bytes > 0);
        assert_eq!(harness.collect().counter("dek_rotation_count", &[("response_type", "ok")]), 1);
        assert_ne!(handler.session_context().await.as_ref().unwrap().dek, old_dek);
        for id in &ids {
            assert!(memory_is_readable(&handler, id).await);
        }

        let (fresh, _persistence_rx) = connect_handler(db_addr);
        let key_sync = fresh.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(key_sync.status(), key_sync_response::Status::Success);
        assert_ne!(fresh.session_context().await.as_ref().unwrap().dek, old_dek);
        for id in &ids {
            assert!(memory_is_readable(&fresh, id).await);
        }
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn persist_after_concurrent_rotation_switches_dek() {
        let db_addr = start_test_db().await;
        let pm_uid = "rebase_across_rotation_user";
        let (rotator, _rotator_rx) = connect_handler(db_addr);
        rotator.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        rotator.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let persisted_id = add_memory(&rotator).await;
        rotator.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let (writer, _writer_rx) = connect_handler(db_addr);
        writer.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let pending_id = add_memory(&writer).await;
        let deleted_id = add_memory(&writer).await;
        writer
            .delete_memory_handler(DeleteMemoryRequest { ids: vec![deleted_id.clone()] })
            .await
            .unwrap();

        rotator.rotate_dek_handler(RotateDekRequest {}).await.unwrap();
        let dek_new = rotator.session_context().await.as_ref().unwrap().dek.clone();

        writer.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        assert_eq!(writer.session_context().await.as_ref().unwrap().dek, dek_new);
        assert!(memory_is_readable(&writer, &pending_id).await);

        let (fresh, _fresh_rx) = connect_handler(db_addr);
        fresh.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert!(memory_is_readable(&fresh, &persisted_id).await);
        assert!(memory_is_readable(&fresh, &pending_id).await);
        assert!(!memory_is_readable(&fresh, &deleted_id).await);
    }

    fn memory_with_large_unique_tags(prefix: &str, index: usize) -> Memory {
        let padding = "x".repeat(3880);
        Memory {
            tags: (0..12).map(|t| format!("{index:04}_{t:02}_{prefix}_{padding}")).collect(),
            expiration_timestamp: Some(system_time_to_timestamp(
                SystemTime::now() + Duration::from_secs(3600),
            )),
            ..Default::default()
        }
    }

    fn is_lite_index_full_message(msg: &str) -> bool {
        msg.contains("Icing status code Some(8)")
    }

    #[test]
    fn sync_error_to_status_preserves_wrapped_index_corrupted() {
        let err = anyhow::Error::from(IndexCorrupted {
            detail: "put view returned WARNING_DATA_LOSS".into(),
        })
        .context("optimizing database");
        let status = sync_error_to_status(err);
        assert_eq!(status.code(), tonic::Code::DataLoss);
        assert!(status.message().contains("put view returned WARNING_DATA_LOSS"));
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn add_memory_discards_session_without_persisting_on_data_loss() {
        let db_addr = start_test_db().await;
        let pm_uid = "icing_data_loss_single_user";
        let (handler, mut persistence_rx) = connect_handler(db_addr);
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let kept_id = add_tagged(&handler, "kept").await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let mut failure = None;
        for i in 0..500 {
            let req = AddMemoryRequest { memory: Some(memory_with_large_unique_tags("s", i)) };
            if let Err(err) = handler.add_memory_handler(req).await {
                if is_lite_index_full_message(err.message()) {
                    assert!(handler.session_context().await.is_some());
                    continue;
                }
                failure = Some(err);
                break;
            }
        }
        assert_eq!(failure.expect("expected DATA_LOSS").code(), tonic::Code::DataLoss);
        assert!(handler.session_context().await.is_none());
        drop(handler);
        assert!(persistence_rx.try_recv().is_err(), "discarded session was persisted");

        let (reader, _reader_rx) = connect_handler(db_addr);
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(tags_of(&reader, &kept_id).await, Some(vec!["kept".to_string()]));
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn add_memories_discards_session_without_persisting_on_data_loss() {
        let db_addr = start_test_db().await;
        let pm_uid = "icing_data_loss_batch_user";
        let (handler, mut persistence_rx) = connect_handler(db_addr);
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let kept_id = add_tagged(&handler, "kept").await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let mut failure = None;
        for batch_idx in 0..50 {
            let memories = (0..10)
                .map(|offset| memory_with_large_unique_tags("b", batch_idx * 10 + offset))
                .collect();
            match handler.add_memories_handler(AddMemoriesRequest { memories }).await {
                Ok(resp) => {
                    for item in resp.results {
                        match item.result {
                            Some(add_memories_response::add_memory_result::Result::Id(_)) => {}
                            Some(add_memories_response::add_memory_result::Result::Error(
                                ref s,
                            )) if is_lite_index_full_message(&s.message) => {}
                            other => {
                                panic!(
                                    "unexpected per-item batch error before DATA_LOSS: {other:?}"
                                )
                            }
                        }
                    }
                }
                Err(err) => {
                    failure = Some(err);
                    break;
                }
            }
        }
        assert_eq!(failure.expect("expected DATA_LOSS").code(), tonic::Code::DataLoss);
        assert!(handler.session_context().await.is_none());
        drop(handler);
        assert!(persistence_rx.try_recv().is_err(), "discarded session was persisted");

        let (reader, _reader_rx) = connect_handler(db_addr);
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(tags_of(&reader, &kept_id).await, Some(vec!["kept".to_string()]));
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn sync_database_discards_session_without_persisting_on_rebase_data_loss() {
        let db_addr = start_test_db().await;
        let probe_uid = "icing_data_loss_probe_user";
        let (probe, _probe_rx) = connect_handler(db_addr);
        probe.user_registration_handler(registration_request(probe_uid)).await.unwrap();
        probe.key_sync_handler(key_sync_request(probe_uid, None)).await.unwrap();
        let overflow_at = {
            let mut accepted = 0;
            let mut count = None;
            for i in 0..500 {
                let req = AddMemoryRequest { memory: Some(memory_with_large_unique_tags("p", i)) };
                match probe.add_memory_handler(req).await {
                    Ok(_) => accepted += 1,
                    Err(err) if is_lite_index_full_message(err.message()) => {}
                    Err(err) => {
                        assert_eq!(err.code(), tonic::Code::DataLoss);
                        count = Some(accepted);
                        break;
                    }
                }
            }
            count.expect("expected DATA_LOSS while probing overflow threshold")
        };
        let per_branch = (overflow_at * 2) / 3;

        let pm_uid = "icing_data_loss_rebase_user";
        let (remote, _remote_rx) = connect_handler(db_addr);
        remote.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        remote.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let kept_id = add_tagged(&remote, "kept").await;
        remote.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let (local, mut local_rx) = connect_handler(db_addr);
        local.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();

        for (target, prefix) in [(&remote, "r"), (&local, "l")] {
            for start in (0..per_branch).step_by(20) {
                let end = (start + 20).min(per_branch);
                let memories =
                    (start..end).map(|i| memory_with_large_unique_tags(prefix, i)).collect();
                let resp =
                    target.add_memories_handler(AddMemoriesRequest { memories }).await.unwrap();
                for item in resp.results {
                    match item.result {
                        Some(add_memories_response::add_memory_result::Result::Id(_)) => {}
                        Some(add_memories_response::add_memory_result::Result::Error(ref s))
                            if is_lite_index_full_message(&s.message) => {}
                        other => panic!("unexpected per-item batch error: {other:?}"),
                    }
                }
            }
        }
        remote.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();

        let err = local.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap_err();
        assert_eq!(err.code(), tonic::Code::DataLoss);
        assert!(local.session_context().await.is_none());
        drop(local);
        assert!(local_rx.try_recv().is_err(), "discarded session was persisted");

        let (reader, _reader_rx) = connect_handler(db_addr);
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(tags_of(&reader, &kept_id).await, Some(vec!["kept".to_string()]));
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn handle_terminates_stream_and_rejects_follow_up_key_sync_on_data_loss() {
        let db_addr = start_test_db().await;
        let pm_uid = "icing_data_loss_stream_user";
        let harness = test_metrics();
        let (handler, mut persistence_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let kept_id = add_tagged(&handler, "kept").await;
        handler.sync_database_handler(SyncDatabaseRequest::default()).await.unwrap();
        let before = harness.collect();

        let mut stream_err = None;
        for batch_idx in 0..50 {
            let memories = (0..10)
                .map(|offset| memory_with_large_unique_tags("s", batch_idx * 10 + offset))
                .collect();
            let encoded = SealedMemoryRequest {
                request_id: batch_idx as i32 + 1,
                request: Some(sealed_memory_request::Request::AddMemoriesRequest(
                    AddMemoriesRequest { memories },
                )),
            }
            .encode_to_vec();
            match handler.handle(&encoded).await {
                Ok(resp_bytes) => {
                    let resp = SealedMemoryResponse::decode(resp_bytes.as_slice()).unwrap();
                    assert!(
                        !matches!(
                            resp.response,
                            Some(sealed_memory_response::Response::Error(ref s))
                                if s.code == tonic::Code::DataLoss as i32
                        ),
                        "DATA_LOSS must return Err to close the stream, not an in-band response"
                    );
                }
                Err(err) => {
                    stream_err = Some(err);
                    break;
                }
            }
        }
        assert_eq!(stream_err.expect("expected stream DATA_LOSS").code(), tonic::Code::DataLoss);
        assert!(handler.session_context().await.is_none());
        // The poisoned database is counted once, under the Icing call that
        // reported WARNING_DATA_LOSS.
        let corruptions = harness.collect().counter_increments(&before, "icing_index_corruptions");
        assert_eq!(corruptions.values().sum::<u64>(), 1, "{corruptions:?}");
        assert!(
            corruptions.keys().all(|series| series
                .iter()
                .any(|(key, value)| key == "status_code" && value == "WARNING_DATA_LOSS")),
            "{corruptions:?}"
        );

        let reconnect_bytes = SealedMemoryRequest {
            request_id: 999,
            request: Some(sealed_memory_request::Request::KeySyncRequest(key_sync_request(
                pm_uid, None,
            ))),
        }
        .encode_to_vec();
        let reconnect_err = handler.handle(&reconnect_bytes).await.unwrap_err();
        assert_eq!(reconnect_err.code(), tonic::Code::DataLoss);
        assert!(handler.session_context().await.is_none());

        drop(handler);
        assert!(persistence_rx.try_recv().is_err(), "discarded session was persisted");

        let (reader, _reader_rx) = connect_handler(db_addr);
        reader.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        assert_eq!(tags_of(&reader, &kept_id).await, Some(vec!["kept".to_string()]));
    }

    #[test]
    fn map_db_error_classifies_corrupted_invalid_query_and_internal() {
        let corrupted =
            anyhow::Error::from(IndexCorrupted { detail: "corrupt".into() }).context("searching");
        assert_eq!(map_db_error(corrupted, "searching memories").code(), tonic::Code::DataLoss);

        let invalid = anyhow::Error::from(InvalidSearchQuery { detail: "bad query".into() })
            .context("searching");
        let status = map_db_error(invalid, "searching memories");
        assert_eq!(status.code(), tonic::Code::InvalidArgument);
        assert!(status.message().contains("bad query"));

        let other = anyhow::anyhow!("blobstore read timed out");
        assert_eq!(map_db_error(other, "searching memories").code(), tonic::Code::Internal);
    }

    #[tokio::test(flavor = "multi_thread")]
    async fn search_memories_returns_invalid_argument_for_oversized_or_query() {
        let db_addr = start_test_db().await;
        let pm_uid = "search_invalid_arg_user";
        let harness = test_metrics();
        let (handler, _persistence_rx) =
            connect_handler_with_metrics(db_addr, harness.metrics.clone());
        handler.user_registration_handler(registration_request(pm_uid)).await.unwrap();
        handler.key_sync_handler(key_sync_request(pm_uid, None)).await.unwrap();
        let before = harness.collect();

        let filters = (0..700)
            .map(|i| SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::NameFilter(StringFilter {
                    value: format!("dc.msg_{i:04}"),
                })),
            })
            .collect();
        let encoded = SealedMemoryRequest {
            request_id: 1,
            request: Some(sealed_memory_request::Request::SearchMemoriesRequest(
                SearchMemoriesRequest {
                    filter: Some(SearchMemoriesFilter {
                        value: Some(search_memories_filter::Value::OrOperator(
                            SearchMemoriesFilters { filters },
                        )),
                    }),
                    ..Default::default()
                },
            )),
        }
        .encode_to_vec();

        let resp_bytes = handler.handle(&encoded).await.expect("in-band error response");
        let resp = SealedMemoryResponse::decode(resp_bytes.as_slice()).unwrap();
        match resp.response {
            Some(sealed_memory_response::Response::Error(status)) => {
                assert_eq!(status.code, tonic::Code::InvalidArgument as i32);
            }
            other => panic!("expected InvalidArgument error response, got: {other:?}"),
        }

        let failures = harness.collect().counter_increments(&before, "rpc_failure_count");
        assert_eq!(failures.len(), 2, "{failures:?}");
        assert_eq!(
            failures.get(&vec![
                ("request_type".to_string(), "SearchMemoriesRequest".to_string()),
                ("status_code".to_string(), "INVALID_ARGUMENT".to_string()),
            ]),
            Some(&1),
            "{failures:?}"
        );
        assert_eq!(
            failures.get(&vec![
                ("request_type".to_string(), "total".to_string()),
                ("status_code".to_string(), "INVALID_ARGUMENT".to_string()),
            ]),
            Some(&1),
            "{failures:?}"
        );
        // Client query error must not terminate the session.
        assert!(handler.session_context().await.is_some());
    }
}
