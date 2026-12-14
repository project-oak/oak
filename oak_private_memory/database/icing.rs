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
use std::{
    collections::HashSet,
    sync::{Arc, OnceLock},
    time::SystemTime,
};

use anyhow::{Context, bail, ensure};
use external_db_client::BlobId;
use icing::{DocumentProto, IcingGroundTruthFilesHelper};
use log::{debug, error, info};
use prost::Message;
use rand::Rng;
use sealed_memory_rust_proto::{
    oak::private_memory::{LlmView, TextView, search_memories_filter},
    prelude::v1::*,
};

use crate::{MemoryId, ViewId, clock::system_time_to_timestamp};

/// Configuration for the icing search engine database.
///
/// This struct bundles all icing-level tuning knobs so that adding future
/// options does not require threading additional parameters through the
/// entire call chain.
#[derive(Debug)]
pub struct IcingDatabaseConfig {
    /// The temporary directory for the icing database files.
    pub base_dir: IcingTempDir,
    /// When true, the embedding index uses 8-bit quantization
    /// (`QUANTIZE_8_BIT`), reducing index size with negligible recall loss.
    /// Icing quantizes float embeddings internally; callers still send
    /// float values.
    pub enable_int8_embedding: bool,
}

fn timestamp_to_i64(timestamp: &prost_types::Timestamp) -> i64 {
    timestamp.seconds.saturating_mul(1_000_000_000).saturating_add(timestamp.nanos as i64)
}

// A simple struct to manage the temporary location of the icing database.
//
// The directory will be deleted when the struct is dropped, if possible. If
// deletion fails, an info message will be logged.
#[derive(Debug)]
pub struct IcingTempDir {
    path: String,
}

impl IcingTempDir {
    // Create a new icing temp directory in std::env::temp_dir()
    pub fn new(prefix: &str) -> Self {
        let mut tmp = std::env::temp_dir();
        let random: u64 = rand::rng().random::<u64>();
        tmp.push(format!("{prefix}{random}"));
        Self { path: tmp.as_path().to_string_lossy().into() }
    }

    pub fn as_str(&self) -> &str {
        self.path.as_str()
    }
}

impl Drop for IcingTempDir {
    fn drop(&mut self) {
        match std::fs::remove_dir_all(&self.path) {
            Ok(()) => debug!("Successfully removed the icing directory at {:?}.", self.path),
            Err(e) => info!("Failed to remove the icing directory {:?}, {}", self.path, e),
        }
    }
}

/// The essential database that stores all the meta information
/// except the raw document content of a user.
///
/// The current schema is
/// {
///   "memory_id": string, indexable
///   "tags": repeated string, indexable
///   "blob_id": string
/// }
/// Indexable fields are the ones that can be searched against.
pub struct IcingMetaDatabase {
    // Note: icing_search_engine must come before config.base_dir, so that it is
    // dropped before the temp dir is dropped and deleted.
    icing_search_engine: cxx::UniquePtr<icing::IcingSearchEngine>,
    applied_operations: Vec<MutationOperation>,
    config: IcingDatabaseConfig,
    /// Set once Icing reports `WARNING_DATA_LOSS` or `INTERNAL` on an engine
    /// call (which indicates Icing reset its index or left internal state
    /// inconsistent, e.g. on main-lexicon overflow). Latched permanently so
    /// the corrupted index can never be read, mutated further, optimized,
    /// rebased, or exported back to durable storage.
    corrupted_detail: OnceLock<String>,
    /// Counts the first corruption that latches `corrupted_detail`.
    metrics: Arc<metrics::Metrics>,
}

// Safety: `IcingMetaDatabase` wraps `cxx::UniquePtr<IcingSearchEngine>` which
// is `!Send` and `!Sync` by default. We manually implement both because:
//
// - **Send**: The `UniquePtr` provides exclusive ownership, so it is safe to
//   move to another thread.
// - **Sync**: The C++ `IcingSearchEngine` uses an internal `shared_mutex`
//   (`absl_ports::shared_mutex`) that protects all public methods. Read
//   operations (Search, Get, etc.) acquire a shared lock, and write operations
//   (Put, Delete, etc.) acquire an exclusive lock. This makes concurrent
//   `&IcingSearchEngine` access from multiple threads safe.
//
// See: icing-search-engine.h — all public methods are annotated with
// `ICING_LOCKS_EXCLUDED(mutex_)`, and the mutex is declared as:
//   `absl_ports::shared_mutex mutex_;`  (line 704)
// Source: <https://android.googlesource.com/platform/external/icing/+/refs/heads/main/icing/icing-search-engine.h>
unsafe impl Send for IcingMetaDatabase {}
unsafe impl Sync for IcingMetaDatabase {}

const NAMESPACE_NAME: &str = "namespace";
const SOURCE_NAMESPACE_PREFIX: &str = "source";
const SCHEMA_NAME: &str = "Memory";
const TAG_NAME: &str = "tag";
const NAME_NAME: &str = "name";
const MEMORY_ID_NAME: &str = "memoryId";
const MEMORY_QUALIFIED_ID_NAME: &str = "memoryQualifiedId";
const BLOB_ID_NAME: &str = "blobId";
const EMBEDDING_NAME: &str = "embedding";
const CREATED_TIMESTAMP_NAME: &str = "createdTimestamp";
const EVENT_TIMESTAMP_NAME: &str = "eventTimestamp";
const EXPIRATION_TIMESTAMP_NAME: &str = "expirationTimestamp";

const LLM_VIEW_SCHEMA_NAME: &str = "LlmView";
const VIEW_ID_NAME: &str = "viewId";
const VIEW_TYPE_NAME: &str = "viewType";

const TEXT_VIEW_SCHEMA_NAME: &str = "TextView";
const TEXT_VIEW_TEXT_NAME: &str = "text";

// Limits bounding what reaches Icing's query parser.
//
// That parser is recursive descent with no depth limit of its own, and
// overflowing the native stack aborts the process rather than unwinding, so the
// per-request panic handler cannot contain it. These limits keep query nesting
// and size bounded by construction.

/// Maximum nesting depth of a `SearchMemoriesFilter` tree.
///
/// Each level costs one Rust stack frame during translation and one
/// parenthesis pair in the emitted query. Real filters nest a handful of levels
/// deep at most.
const MAX_FILTER_DEPTH: usize = 32;

/// Maximum length of a query string handed to Icing.
///
/// A backstop rather than a tuned limit: orders of magnitude above any query
/// the filter API can legitimately produce, but well below what is needed to
/// drive the parser into a stack overflow. It bounds inputs that no per-field
/// limit covers, such as a very long `name`, which is otherwise capped only by
/// the gRPC message ceiling.
const MAX_QUERY_LEN: usize = 64 * 1024;

/// Policy governing how uncommitted session mutations are reconciled when
/// durable storage has advanced past the session's base version.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ConflictPolicy {
    /// Default policy. Replays pending mutations onto the newer base,
    /// overwriting colliding memories by ID or name.
    #[default]
    Rebase,
    /// Aborts the sync and discards pending mutations if any pending mutation
    /// collides with concurrent changes in the newer base.
    FailOnWriteConflict,
}

/// Returned when rebasing with [`ConflictPolicy::FailOnWriteConflict`] detects
/// a concurrent change that conflicts with this session's pending changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WriteConflict(String);

impl WriteConflict {
    pub fn new(reason: impl Into<String>) -> Self {
        Self(reason.into())
    }
}

impl core::fmt::Display for WriteConflict {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "write conflict: {}", self.0)
    }
}

impl core::error::Error for WriteConflict {}

/// Why a memory was removed, which determines how the removal is checked and
/// replayed when a session's changes are rebased onto a newer database.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RemovalKind {
    /// Removed by a delete request.
    ExplicitDelete,
    /// The previous version of a memory, removed by an update of that memory.
    UpsertCleanup,
    /// Removed by the cleanup of expired memories, which no client asked for.
    ExpiredCleanup,
}

/// A representation of a mutation operation.
/// These are used to track changes that have been applied to the local
/// in-memory metadata database, but not yet committed to durable storage.
#[allow(dead_code)]
enum MutationOperation {
    // No action for this one, it just indicates that the database was newly
    // created.
    Create,

    // A memory was added (or upserted). The content blob will have been written
    // separately; this operation contains the metadata and associated views
    // that need to be re-written to a new database version on version
    // conflicts.
    AddMemory {
        metadata: PendingMetadata,
        views: Vec<PendingLlmViewMetadata>,
        text_views: Vec<PendingTextViewMetadata>,
        // The blob ID the memory had in the database before this operation, or
        // `None` if the memory did not exist there.
        old_blob_id: Option<BlobId>,
    },

    // The item with the given ID was removed. The associated blob ID is
    // recorded so that the external blob soft-delete can be deferred until
    // after the Icing index has been successfully persisted (crash
    // consistency). Note that exact operation timing is not maintained. So if
    // another session wrote this ID later than the remove occurred, but wrote
    // its metadatabase back earlier, this remove would still result in removing
    // the item.
    Remove {
        memory_id: MemoryId,
        blob_id: BlobId,
        kind: RemovalKind,
    },

    // The entire metadata database was reset.
    // Note that exact operation timing is not maintained.
    Reset,
}

/// The generated metadata for a memory.
/// This contains the information needed to write the metadata to the icing
/// database.
#[derive(Debug, Clone)]
pub struct PendingMetadata {
    icing_document: DocumentProto,
}

impl PendingMetadata {
    #[allow(deprecated)]
    pub fn new(memory: &Memory, blob_id: &BlobId) -> anyhow::Result<Self> {
        let memory_id = &memory.id;
        let name: &String = &memory.name;
        let tags: Vec<&[u8]> = memory.tags.iter().map(|x| x.as_bytes()).collect();
        let document_builder = icing::create_document_builder();
        let document_builder = document_builder
            .set_key(NAMESPACE_NAME.as_bytes(), memory_id.as_bytes())
            .set_schema(SCHEMA_NAME.as_bytes())
            .add_string_property(TAG_NAME.as_bytes(), &tags)
            .add_string_property(MEMORY_ID_NAME.as_bytes(), &[memory_id.as_bytes()])
            .add_string_property(BLOB_ID_NAME.as_bytes(), &[blob_id.as_bytes()]);

        if !name.is_empty() {
            document_builder.add_string_property(NAME_NAME.as_bytes(), &[name.as_bytes()]);
        }

        if let Some(ref created_timestamp) = memory.created_timestamp {
            let timestamp_ms = created_timestamp
                .seconds
                .saturating_mul(1000)
                .saturating_add(i64::from(created_timestamp.nanos) / 1_000_000);
            let timestamp_ms = std::cmp::max(0, timestamp_ms) as u64;
            // Set the document's creation timestamp for Icing's
            // CreationTimestamp ranking
            document_builder.set_creation_timestamp_ms(timestamp_ms);
            document_builder.add_int64_property(
                CREATED_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(created_timestamp),
            );
        }
        if let Some(ref event_timestamp) = memory.event_timestamp {
            document_builder.add_int64_property(
                EVENT_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(event_timestamp),
            );
        }
        if let Some(ref expiration_timestamp) = memory.expiration_timestamp {
            document_builder.add_int64_property(
                EXPIRATION_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(expiration_timestamp),
            );
        }
        let icing_document = document_builder.build()?;
        Ok(Self { icing_document })
    }

    pub fn document(&self) -> &DocumentProto {
        &self.icing_document
    }

    /// Extracts the memory ID from the document's string properties.
    pub fn memory_id(&self) -> Option<&str> {
        self.get_string_property(MEMORY_ID_NAME)
    }

    /// Extracts the memory name from the document's string properties.
    /// Returns `None` if unnamed.
    pub fn name(&self) -> Option<&str> {
        self.get_string_property(NAME_NAME)
    }

    fn get_string_property(&self, property_name: &str) -> Option<&str> {
        self.icing_document
            .properties
            .iter()
            .find(|prop| prop.name.as_deref() == Some(property_name))?
            .string_values
            .first()
            .map(String::as_str)
    }

    fn update_blob_id(&mut self, new_blob_id: &BlobId) -> anyhow::Result<()> {
        ensure!(
            set_blob_id(&mut self.icing_document, new_blob_id),
            "pending memory document has no blobId property"
        );
        Ok(())
    }
}

/// The generated metadata for an LlmView.
/// This contains the information needed to write the metadata to the icing
/// database.
#[derive(Debug, Clone)]
pub struct PendingLlmViewMetadata {
    icing_document: DocumentProto,
}

impl PendingLlmViewMetadata {
    pub fn new(
        memory: &Memory,
        view: &LlmView,
        blob_id: &BlobId,
        enable_int8_embedding: bool,
    ) -> anyhow::Result<Option<Self>> {
        let memory_id = &memory.id;
        let view_id = &view.id;
        let view_type: &String = &view.r#type;
        let name = &memory.name;
        let tags: Vec<&[u8]> = memory.tags.iter().map(|x| x.as_bytes()).collect();
        let qualified_memory_id = format!("{NAMESPACE_NAME}#{memory_id}");

        let embedding = if let Some(e) = view.embedding.as_ref() {
            e
        } else {
            return Ok(None);
        };
        let embeddings = vec![if enable_int8_embedding {
            icing::create_quantized_vector_proto(
                embedding.model_signature.as_str(),
                &embedding.values,
            )
        } else {
            icing::create_vector_proto(embedding.model_signature.as_str(), &embedding.values)
        }];
        let document_builder = icing::create_document_builder();
        let document_builder = document_builder
            .set_key(NAMESPACE_NAME.as_bytes(), view_id.as_bytes())
            .set_schema(LLM_VIEW_SCHEMA_NAME.as_bytes())
            .add_string_property(TAG_NAME.as_bytes(), &tags)
            .add_string_property(MEMORY_ID_NAME.as_bytes(), &[memory_id.as_bytes()])
            .add_string_property(
                MEMORY_QUALIFIED_ID_NAME.as_bytes(),
                &[qualified_memory_id.as_bytes()],
            )
            .add_string_property(VIEW_ID_NAME.as_bytes(), &[view_id.as_bytes()])
            .add_string_property(VIEW_TYPE_NAME.as_bytes(), &[view_type.as_bytes()])
            .add_string_property(BLOB_ID_NAME.as_bytes(), &[blob_id.as_bytes()])
            .add_vector_property(EMBEDDING_NAME.as_bytes(), &embeddings);

        if !name.is_empty() {
            document_builder.add_string_property(NAME_NAME.as_bytes(), &[name.as_bytes()]);
        }

        if let Some(ref created_timestamp) = memory.created_timestamp {
            document_builder.add_int64_property(
                CREATED_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(created_timestamp),
            );
        }
        if let Some(ref event_timestamp) = memory.event_timestamp {
            document_builder.add_int64_property(
                EVENT_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(event_timestamp),
            );
        }
        if let Some(ref expiration_timestamp) = memory.expiration_timestamp {
            document_builder.add_int64_property(
                EXPIRATION_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(expiration_timestamp),
            );
        }
        let icing_document = document_builder.build()?;
        Ok(Some(Self { icing_document }))
    }

    pub fn document(&self) -> &DocumentProto {
        &self.icing_document
    }

    fn update_blob_id(&mut self, new_blob_id: &BlobId) -> anyhow::Result<()> {
        ensure!(
            set_blob_id(&mut self.icing_document, new_blob_id),
            "pending LLM view document has no blobId property"
        );
        Ok(())
    }
}

fn set_blob_id(document: &mut DocumentProto, new_blob_id: &BlobId) -> bool {
    match document.properties.iter_mut().find(|prop| prop.name.as_deref() == Some(BLOB_ID_NAME)) {
        Some(prop) => {
            prop.string_values = vec![new_blob_id.clone()];
            true
        }
        None => false,
    }
}

/// The generated metadata for a TextView.
/// This contains the information needed to write the metadata to the icing
/// database.
#[derive(Debug, Clone)]
pub struct PendingTextViewMetadata {
    icing_document: DocumentProto,
}

impl PendingTextViewMetadata {
    pub fn new(
        memory: &Memory,
        text_view: &TextView,
        blob_id: &BlobId,
    ) -> anyhow::Result<Option<Self>> {
        let memory_id = &memory.id;
        let view_id = &text_view.id;
        let view_type: &String = &text_view.view_type;
        let name = &memory.name;
        let tags: Vec<&[u8]> = memory.tags.iter().map(|x| x.as_bytes()).collect();
        let qualified_memory_id = format!("{NAMESPACE_NAME}#{memory_id}");
        let text_vec: Vec<&[u8]> = text_view.text.iter().map(|x| x.as_bytes()).collect();

        let source = memory.source.as_ref().context("TextView requires a memory source")?;
        let namespace = format!("{}{}", SOURCE_NAMESPACE_PREFIX, source.source_id);

        let document_builder = icing::create_document_builder();
        let document_builder = document_builder
            .set_key(namespace.as_bytes(), view_id.as_bytes())
            .set_schema(TEXT_VIEW_SCHEMA_NAME.as_bytes())
            .add_string_property(TAG_NAME.as_bytes(), &tags)
            .add_string_property(MEMORY_ID_NAME.as_bytes(), &[memory_id.as_bytes()])
            .add_string_property(
                MEMORY_QUALIFIED_ID_NAME.as_bytes(),
                &[qualified_memory_id.as_bytes()],
            )
            .add_string_property(VIEW_ID_NAME.as_bytes(), &[view_id.as_bytes()])
            .add_string_property(VIEW_TYPE_NAME.as_bytes(), &[view_type.as_bytes()])
            .add_string_property(BLOB_ID_NAME.as_bytes(), &[blob_id.as_bytes()])
            .add_string_property(TEXT_VIEW_TEXT_NAME.as_bytes(), &text_vec);

        if !name.is_empty() {
            document_builder.add_string_property(NAME_NAME.as_bytes(), &[name.as_bytes()]);
        }

        if let Some(ref created_timestamp) = memory.created_timestamp {
            document_builder.add_int64_property(
                CREATED_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(created_timestamp),
            );
        }
        if let Some(ref event_timestamp) = memory.event_timestamp {
            document_builder.add_int64_property(
                EVENT_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(event_timestamp),
            );
        }
        if let Some(ref expiration_timestamp) = memory.expiration_timestamp {
            document_builder.add_int64_property(
                EXPIRATION_TIMESTAMP_NAME.as_bytes(),
                timestamp_to_i64(expiration_timestamp),
            );
        }
        let icing_document = document_builder.build()?;
        Ok(Some(Self { icing_document }))
    }

    pub fn document(&self) -> &DocumentProto {
        &self.icing_document
    }

    fn update_blob_id(&mut self, new_blob_id: &BlobId) -> anyhow::Result<()> {
        ensure!(
            set_blob_id(&mut self.icing_document, new_blob_id),
            "pending text view document has no blobId property"
        );
        Ok(())
    }
}

pub fn calculate_memory_icing_size(memory: &Memory) -> anyhow::Result<usize> {
    let dummy_blob_id: BlobId = "0000000000000000".to_string();
    let pending_metadata = crate::icing::PendingMetadata::new(memory, &dummy_blob_id)?;
    let mut total_size = pending_metadata.document().encoded_len();

    if let Some(views) = memory.views.as_ref() {
        for view in &views.llm_views {
            if let Some(pending_view_metadata) =
                crate::icing::PendingLlmViewMetadata::new(memory, view, &dummy_blob_id, false)?
            {
                total_size += pending_view_metadata.document().encoded_len();
            }
        }
    }
    if let Some(text_views) = memory.text_views.as_ref() {
        for text_view in &text_views.text_views {
            if let Some(pending_text_view_metadata) =
                crate::icing::PendingTextViewMetadata::new(memory, text_view, &dummy_blob_id)?
            {
                total_size += pending_text_view_metadata.document().encoded_len();
            }
        }
    }
    Ok(total_size)
}

#[derive(Debug, Default, PartialEq)]
pub struct SearchResultId {
    pub memory_id: MemoryId,
    pub blob_id: BlobId,
    pub view_ids: Vec<ViewId>,
    pub score: f32,
    pub view_scores: Vec<f32>,
}

#[derive(Debug, Default)]
pub struct SearchResultIds {
    pub items: Vec<SearchResultId>,
}

/// A name resolved to more than one memory.
///
/// Memory names are required to be unique, so the point lookups treat a name
/// as identifying a single memory. When that invariant has already been
/// violated there is no correct answer to return, and picking one arbitrarily
/// would hand the caller a memory it did not ask for, so the lookup fails with
/// this error instead.
///
/// It is a distinct type rather than a string so that callers can
/// `downcast_ref` and map it onto a status that says "the caller must repair
/// this", separating it from ordinary infrastructure failures. `ids` lists
/// every memory carrying the name so the caller can resolve the conflict
/// without a second round trip; the same set is available with full memory
/// contents via `SearchMemories` with a name filter.
///
/// Defined by hand rather than with `thiserror`, which is not among this
/// module's dependencies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DuplicateMemoryName {
    pub name: String,
    pub ids: Vec<MemoryId>,
}

impl core::fmt::Display for DuplicateMemoryName {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "name {:?} resolves to {} memories, expected at most one: {}",
            self.name,
            self.ids.len(),
            self.ids.join(", ")
        )
    }
}

impl core::error::Error for DuplicateMemoryName {}

/// Returned when Icing reports `WARNING_DATA_LOSS` or `INTERNAL`, indicating
/// that Icing cleared its index or left internal state inconsistent (for
/// example, when a main-lexicon merge runs out of space).
///
/// Once observed, the owning [`IcingMetaDatabase`] latches the error and
/// rejects subsequent reads, mutations, optimization, rebases, and exports so
/// the corrupted index is not persisted to durable storage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexCorrupted {
    pub detail: String,
}

impl core::fmt::Display for IndexCorrupted {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "icing index corrupted: {}", self.detail)
    }
}

impl core::error::Error for IndexCorrupted {}

/// Returned when a search request violates query validation or Icing's query
/// limits (for example, an oversized query string, excessive filter nesting,
/// unsupported filter or sort combinations, an invalid page token, or an
/// `INVALID_ARGUMENT` status from Icing's search engine).
///
/// Defined by hand rather than with `thiserror`, which is not among this
/// module's dependencies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvalidSearchQuery {
    pub detail: String,
}

impl InvalidSearchQuery {
    fn new(detail: impl Into<String>) -> Self {
        Self { detail: detail.into() }
    }
}

impl core::fmt::Display for InvalidSearchQuery {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(&self.detail)
    }
}

impl core::error::Error for InvalidSearchQuery {}

fn invalid_search_query(detail: impl Into<String>) -> anyhow::Error {
    anyhow::Error::from(InvalidSearchQuery::new(detail))
}

/// Identifies whether an Icing search was constructed from caller input or
/// built internally by the server (for example, expired-memory sweeps and
/// per-memory view lookups). Only `User` queries classify limit/syntax/Icing
/// `INVALID_ARGUMENT` rejections as [`InvalidSearchQuery`]; internal queries
/// surface them as untyped errors (`INTERNAL`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum QueryOrigin {
    User,
    Internal,
}

impl IcingMetaDatabase {
    /// Creates a ResultSpecProto projection to retrieve only the blob ids.
    ///
    /// Only used by tests that issue a raw Icing search to observe documents
    /// the public API deliberately hides; every production read path now goes
    /// through `search_memories`, which builds its own projection.
    #[cfg(test)]
    fn create_blob_id_projection(schema_name: &str) -> icing::TypePropertyMask {
        icing::TypePropertyMask {
            schema_type: Some(schema_name.to_string()),
            paths: vec![BLOB_ID_NAME.to_string()],
        }
    }

    fn create_memory_and_blob_id_projection(schema_name: &str) -> icing::TypePropertyMask {
        icing::TypePropertyMask {
            schema_type: Some(schema_name.to_string()),
            paths: vec![MEMORY_ID_NAME.to_string(), BLOB_ID_NAME.to_string()],
        }
    }

    fn create_search_filter(schema_name: &str, path: &str) -> icing::TypePropertyMask {
        icing::TypePropertyMask {
            schema_type: Some(schema_name.to_string()),
            paths: vec![path.to_string()],
        }
    }

    fn create_schema(config: &IcingDatabaseConfig) -> anyhow::Result<icing::SchemaProto> {
        let schema_type_builder = icing::create_schema_type_config_builder();
        schema_type_builder
            .set_type(SCHEMA_NAME.as_bytes())
            .add_property(
                icing::create_property_config_builder()
                    .set_name(TAG_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Repeated.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(MEMORY_ID_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(NAME_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(BLOB_ID_NAME.as_bytes())
                    // We don't need to index blob id
                    .set_data_type(icing::property_config_proto::data_type::Code::String.into())
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(CREATED_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(EVENT_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    )
                    .set_scorable_type(
                        icing::property_config_proto::scorable_type::Code::Enabled.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(EXPIRATION_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    )
                    .set_scorable_type(
                        icing::property_config_proto::scorable_type::Code::Enabled.into(),
                    ),
            );

        let memory_view_schema_type_builder = icing::create_schema_type_config_builder();
        memory_view_schema_type_builder
            .set_type(LLM_VIEW_SCHEMA_NAME.as_bytes())
            .add_property(
                icing::create_property_config_builder()
                    .set_name(MEMORY_QUALIFIED_ID_NAME.as_bytes())
                    .set_data_type_joinable_string(
                        icing::joinable_config::value_type::Code::QualifiedId.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(TAG_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Repeated.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(MEMORY_ID_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(NAME_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(VIEW_ID_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(VIEW_TYPE_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(BLOB_ID_NAME.as_bytes())
                    // We don't need to index blob id
                    .set_data_type(icing::property_config_proto::data_type::Code::String.into())
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            );

        // Build the embedding property separately so the UniquePtr lives long
        // enough for the `add_property` borrow.
        let embedding_property = icing::create_property_config_builder();
        embedding_property.set_name(EMBEDDING_NAME.as_bytes());
        let quantization_type = if config.enable_int8_embedding {
            icing::embedding_indexing_config::quantization_type::Code::Quantize8Bit
        } else {
            icing::embedding_indexing_config::quantization_type::Code::None
        };
        embedding_property.set_data_type_vector_quantized(
            icing::embedding_indexing_config::embedding_indexing_type::Code::LinearSearch.into(),
            quantization_type.into(),
        );
        embedding_property
            .set_cardinality(icing::property_config_proto::cardinality::Code::Optional.into());
        memory_view_schema_type_builder
            .add_property(&embedding_property)
            .add_property(
                icing::create_property_config_builder()
                    .set_name(CREATED_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(EVENT_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(EXPIRATION_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            );

        let text_view_schema_type_builder = icing::create_schema_type_config_builder();
        text_view_schema_type_builder
            .set_type(TEXT_VIEW_SCHEMA_NAME.as_bytes())
            .add_property(
                icing::create_property_config_builder()
                    .set_name(MEMORY_QUALIFIED_ID_NAME.as_bytes())
                    .set_data_type_joinable_string(
                        icing::joinable_config::value_type::Code::QualifiedId.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(TAG_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Repeated.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(MEMORY_ID_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(NAME_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(VIEW_ID_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(VIEW_TYPE_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::ExactOnly.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Verbatim.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(TEXT_VIEW_TEXT_NAME.as_bytes())
                    .set_data_type_string(
                        icing::term_match_type::Code::Prefix.into(),
                        icing::string_indexing_config::tokenizer_type::Code::Plain.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Repeated.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(BLOB_ID_NAME.as_bytes())
                    // We don't need to index blob id
                    .set_data_type(icing::property_config_proto::data_type::Code::String.into())
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(CREATED_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(EVENT_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            )
            .add_property(
                icing::create_property_config_builder()
                    .set_name(EXPIRATION_TIMESTAMP_NAME.as_bytes())
                    .set_data_type_int64(
                        icing::integer_indexing_config::numeric_match_type::Code::Range.into(),
                    )
                    .set_cardinality(
                        icing::property_config_proto::cardinality::Code::Optional.into(),
                    ),
            );

        let schema_builder = icing::create_schema_builder();
        schema_builder.add_type(&schema_type_builder);
        schema_builder.add_type(&memory_view_schema_type_builder);
        schema_builder.add_type(&text_view_schema_type_builder);
        schema_builder.build()
    }

    /// Create a new icing database. If there is already a icing
    /// db in `config.base_dir`, the old one will be deleted.
    pub fn new(config: IcingDatabaseConfig) -> anyhow::Result<Self> {
        Self::new_with_metrics(config, &metrics::get_global_metrics())
    }

    /// Like [`Self::new`], but records `db_init_latency`, the icing
    /// initialization stats, and index corruption in `metrics`.
    pub fn new_with_metrics(
        config: IcingDatabaseConfig,
        metrics: &Arc<metrics::Metrics>,
    ) -> anyhow::Result<Self> {
        debug!("Creating new icing database in {}", config.base_dir.as_str());
        let start = std::time::Instant::now();
        let icing_search_engine =
            Self::initialize_icing_database_with_metrics(config.base_dir.as_str(), metrics)?;
        let schema = Self::create_schema(&config)?;
        let result_proto = icing_search_engine.set_schema(&schema)?;
        Self::ensure_icing_ok(
            metrics,
            "set_schema",
            result_proto.status.context("set_schema returned no status in new")?.code,
        )?;
        let db = Self {
            icing_search_engine,
            applied_operations: vec![MutationOperation::Create],
            config,
            corrupted_detail: OnceLock::new(),
            metrics: metrics.clone(),
        };
        let elapsed = start.elapsed();
        let initial_size = db.export()?.encoded_len();
        metrics.record_db_init_latency(
            elapsed.as_millis() as u64,
            metrics::bucket_db_size(initial_size),
        );
        Ok(db)
    }

    /// Create a new icing database using the provided import data.
    pub fn import(data: impl bytes::Buf, config: IcingDatabaseConfig) -> anyhow::Result<Self> {
        Self::import_with_metrics(data, config, &metrics::get_global_metrics())
    }

    /// Like [`Self::import`], but records `db_init_latency`, the icing
    /// initialization stats, and index corruption in `metrics`.
    pub fn import_with_metrics(
        data: impl bytes::Buf,
        config: IcingDatabaseConfig,
        metrics: &Arc<metrics::Metrics>,
    ) -> anyhow::Result<Self> {
        debug!("Importing icing database into {}", config.base_dir.as_str());
        let initial_size = data.remaining();
        let start = std::time::Instant::now();
        let ground_truth = icing::IcingGroundTruthFiles::decode(data)?;
        ground_truth.migrate(config.base_dir.as_str())?;

        let icing_search_engine =
            Self::initialize_icing_database_with_metrics(config.base_dir.as_str(), metrics)?;
        // Ensure schema is up-to-date after import (handles schema migrations).
        let schema = Self::create_schema(&config)?;
        let result_proto = icing_search_engine.set_schema(&schema)?;
        Self::ensure_icing_ok(
            metrics,
            "import set_schema",
            result_proto.status.context("set_schema in import failed")?.code,
        )?;
        metrics.record_db_init_latency(
            start.elapsed().as_millis() as u64,
            metrics::bucket_db_size(initial_size),
        );
        Ok(Self {
            icing_search_engine,
            applied_operations: vec![],
            config,
            corrupted_detail: OnceLock::new(),
            metrics: metrics.clone(),
        })
    }

    fn initialize_icing_database_with_metrics(
        base_dir_str: &str,
        metrics: &metrics::Metrics,
    ) -> anyhow::Result<cxx::UniquePtr<icing::IcingSearchEngine>> {
        let options_bytes = icing::get_default_icing_options(base_dir_str).encode_to_vec();
        let icing_search_engine = icing::create_icing_search_engine(&options_bytes);
        let result_proto = icing_search_engine.initialize()?;

        metrics.record_icing_initialization_stats(&result_proto);

        Self::ensure_icing_ok(
            metrics,
            "initialize",
            result_proto.status.context("initialize returned no status")?.code,
        )?;
        Ok(icing_search_engine)
    }

    /// Checks the status `code` of an Icing call made while loading a database,
    /// before any [`IcingMetaDatabase`] exists to latch corruption. Returns
    /// [`IndexCorrupted`] (and counts it in `metrics`) for `WARNING_DATA_LOSS`
    /// or `INTERNAL`, so that a rebase onto a corrupted base still discards the
    /// session with `DATA_LOSS`.
    fn ensure_icing_ok(
        metrics: &metrics::Metrics,
        op: &'static str,
        code: Option<i32>,
    ) -> anyhow::Result<()> {
        if let Some(code_label) = Self::corruption_code_label(code) {
            metrics.inc_icing_index_corruptions(op, code_label);
            let detail = format!("{op} returned {code_label}");
            error!("{detail}; refusing to load corrupted index");
            return Err(IndexCorrupted { detail }.into());
        }
        ensure!(
            code == Some(icing::status_proto::Code::Ok.into()),
            "{op} failed with Icing status code {code:?}"
        );
        Ok(())
    }

    /// Returns true if Icing has reported `WARNING_DATA_LOSS` or `INTERNAL` on
    /// this instance, latching it against further reads, mutations,
    /// optimization, rebases, and export.
    pub fn is_corrupted(&self) -> bool {
        self.corrupted_detail.get().is_some()
    }

    pub(crate) fn ensure_healthy(&self) -> anyhow::Result<()> {
        if let Some(detail) = self.corrupted_detail.get() {
            return Err(IndexCorrupted { detail: detail.clone() }.into());
        }
        Ok(())
    }

    fn corruption_code_label(code: Option<i32>) -> Option<&'static str> {
        if code == Some(icing::status_proto::Code::WarningDataLoss.into()) {
            Some("WARNING_DATA_LOSS")
        } else if code == Some(icing::status_proto::Code::Internal.into()) {
            Some("INTERNAL")
        } else {
            None
        }
    }

    fn latch_corruption(&self, op: &'static str, code_label: &'static str) -> anyhow::Error {
        // Omit Icing's `status.message` because some merge errors embed the
        // offending indexed term, and callers log this error outside the TEE.
        let detail = self
            .corrupted_detail
            .get_or_init(|| {
                self.metrics.inc_icing_index_corruptions(op, code_label);
                let detail = format!("{op} returned {code_label}");
                error!("{detail}; poisoning session index to prevent persisting corrupted state");
                detail
            })
            .clone();
        IndexCorrupted { detail }.into()
    }

    fn check_not_corrupted(&self, op: &'static str, code: Option<i32>) -> anyhow::Result<()> {
        if let Some(code_label) = Self::corruption_code_label(code) {
            return Err(self.latch_corruption(op, code_label));
        }
        Ok(())
    }

    fn put_document(&mut self, doc: &DocumentProto, op: &'static str) -> anyhow::Result<()> {
        self.ensure_healthy()?;
        let result = self.icing_search_engine.put(doc)?;
        let status = result.status.with_context(|| format!("{op} returned no status"))?;
        if status.code == Some(icing::status_proto::Code::Ok.into()) {
            return Ok(());
        }
        self.check_not_corrupted(op, status.code)?;
        bail!("{op} failed with Icing status code {:?}", status.code);
    }

    // Adds a new memory to the cache.
    // The generated metadata is returned so that it can be re-applied if
    // needed.
    pub fn add_memory(&mut self, memory: &Memory, blob_id: BlobId) -> anyhow::Result<()> {
        self.ensure_healthy()?;
        let old_blob_id = self.get_blob_id_by_memory_id_point_lookup(&memory.id)?;
        // Check if the memory already exists.
        if old_blob_id.is_some() {
            // The memory already exists with a different blob id, so we need to
            // delete it to clear the views before adding it again.
            self.delete_memories_with_kind(
                [memory.id.clone()].as_ref(),
                RemovalKind::UpsertCleanup,
            )?;
        }
        let pending_metadata = PendingMetadata::new(memory, &blob_id)?;
        let mut pending_views: Vec<PendingLlmViewMetadata> = Vec::new();
        if let Some(views) = memory.views.as_ref() {
            for view in &views.llm_views {
                // TODO: yongheng - Generate view id if not provided.
                if let Some(pending_view_metadata) = PendingLlmViewMetadata::new(
                    memory,
                    view,
                    &blob_id,
                    self.config.enable_int8_embedding,
                )? {
                    pending_views.push(pending_view_metadata);
                }
            }
        }
        let mut pending_text_views: Vec<PendingTextViewMetadata> = Vec::new();
        if let Some(text_views) = memory.text_views.as_ref() {
            for text_view in &text_views.text_views {
                if let Some(pending_text_view_metadata) =
                    PendingTextViewMetadata::new(memory, text_view, &blob_id)?
                {
                    pending_text_views.push(pending_text_view_metadata);
                }
            }
        }
        self.put_memory_with_views(pending_metadata, pending_views, pending_text_views, old_blob_id)
    }

    /// Puts the memory metadata and its associated views into the Icing index
    /// and records a single `AddMemory` operation in the mutation log.
    fn put_memory_with_views(
        &mut self,
        metadata: PendingMetadata,
        views: Vec<PendingLlmViewMetadata>,
        text_views: Vec<PendingTextViewMetadata>,
        old_blob_id: Option<BlobId>,
    ) -> anyhow::Result<()> {
        self.put_document(metadata.document(), "put memory")?;
        for view in &views {
            self.put_document(view.document(), "put view")?;
        }
        for text_view in &text_views {
            self.put_document(text_view.document(), "put text_view")?;
        }
        self.applied_operations.push(MutationOperation::AddMemory {
            metadata,
            views,
            text_views,
            old_blob_id,
        });
        Ok(())
    }

    /// Lists the blob IDs of non-expired memories carrying `tag`, newest first.
    ///
    /// An empty `tag` matches every memory.
    pub fn get_memories_by_tag(
        &self,
        tag: &str,
        page_size: i32,
        page_token: PageToken,
    ) -> anyhow::Result<(Vec<BlobId>, PageToken)> {
        self.ensure_healthy()?;
        if page_token == PageToken::Invalid {
            return Err(invalid_search_query("Invalid page token provided"));
        }

        // An empty tag means "everything", which is expressed as an absent
        // filter rather than an equality against the empty string.
        let filter = (!tag.is_empty()).then(|| SearchMemoriesFilter {
            value: Some(search_memories_filter::Value::TagsFilter(StringFilter {
                value: tag.to_string(),
            })),
        });

        let request = SearchMemoriesRequest {
            filter,
            page_size,
            page_token: page_token.into(),
            ..Default::default()
        };

        let (results, next_page_token) = self.search_memories(&request)?;
        let blob_ids: Vec<BlobId> = results.items.into_iter().map(|item| item.blob_id).collect();
        if blob_ids.is_empty() {
            return Ok((blob_ids, PageToken::Start));
        }
        Ok((blob_ids, next_page_token))
    }

    /// Resolves a non-expired memory's `(memory_id, blob_id)` from its unique
    /// name.
    ///
    /// Implemented on top of the Search API v2 (`search_memories`) so that name
    /// lookups and client-issued searches share one query-construction path.
    /// `search_memories` ANDs in the not-expired predicate, so a memory whose
    /// expiration has passed is invisible here even if its document has not yet
    /// been swept by `clean_expired_memories()`.
    ///
    /// Returns [`DuplicateMemoryName`] if the name resolves to more than one
    /// memory. A name is supposed to identify exactly one memory, so this
    /// function cannot answer the question, and guessing would hand the caller
    /// an arbitrary memory. See [`Self::find_memories_by_name`] for the
    /// enumerating variant used to repair such a database.
    pub fn get_memory_metadata_by_name(
        &self,
        name: &str,
    ) -> anyhow::Result<Option<(MemoryId, BlobId)>> {
        let mut found = self.find_memories_by_name(name)?;

        if found.len() > 1 {
            return Err(DuplicateMemoryName {
                name: name.to_string(),
                ids: found.into_iter().map(|(memory_id, _)| memory_id).collect(),
            }
            .into());
        }

        Ok(found.pop())
    }

    /// Returns every non-expired memory carrying `name`, as `(memory_id,
    /// blob_id)` pairs ordered by memory id.
    ///
    /// Names are supposed to be unique, so this normally returns zero or one
    /// entry. It returns more only when the uniqueness invariant has already
    /// been violated, which is why the repair paths use it in preference to
    /// [`Self::get_memory_metadata_by_name`]: they need the full list rather
    /// than an error.
    ///
    /// Ordering is by memory id purely so that the result — and therefore any
    /// error message built from it — is deterministic.
    pub fn find_memories_by_name(&self, name: &str) -> anyhow::Result<Vec<(MemoryId, BlobId)>> {
        // A name resolving to many memories is already pathological; page
        // rather than assume a bound, so the repair paths see all of them.
        const NAME_PAGE_SIZE: i32 = 100;

        let mut found = Vec::new();
        let mut page_token = PageToken::Start;
        loop {
            let request = SearchMemoriesRequest {
                filter: Some(SearchMemoriesFilter {
                    value: Some(search_memories_filter::Value::NameFilter(StringFilter {
                        value: name.to_string(),
                    })),
                }),
                page_size: NAME_PAGE_SIZE,
                page_token: page_token.into(),
                ..Default::default()
            };

            let (results, next_page_token) = self.search_memories(&request)?;
            if results.items.is_empty() {
                break;
            }
            found.extend(results.items.into_iter().map(|item| (item.memory_id, item.blob_id)));

            if next_page_token == PageToken::Start {
                break;
            }
            page_token = next_page_token;
        }

        found.sort();
        Ok(found)
    }

    pub fn get_memory_by_name(&self, name: &str) -> anyhow::Result<Option<BlobId>> {
        Ok(self.get_memory_metadata_by_name(name)?.map(|(_, bid)| bid))
    }

    /// Resolves a non-expired memory's blob ID from its memory ID.
    pub fn get_blob_id_by_memory_id(&self, memory_id: MemoryId) -> anyhow::Result<Option<BlobId>> {
        let request = SearchMemoriesRequest {
            filter: Some(SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::IdFilter(StringFilter {
                    value: memory_id,
                })),
            }),
            // Memory IDs are unique, so at most one document can match.
            page_size: 1,
            ..Default::default()
        };

        let (results, _) = self.search_memories(&request)?;
        Ok(results.items.into_iter().next().map(|item| item.blob_id))
    }

    pub fn optimize(&self) -> anyhow::Result<icing::OptimizeResultProto> {
        self.ensure_healthy()?;
        let result = self.icing_search_engine.optimize()?;
        self.check_not_corrupted("optimize", result.status.as_ref().and_then(|s| s.code))?;
        Ok(result)
    }

    pub fn get_optimize_info(&self) -> anyhow::Result<icing::GetOptimizeInfoResultProto> {
        self.ensure_healthy()?;
        let result = self.icing_search_engine.get_optimize_info()?;
        self.check_not_corrupted("get_optimize_info", result.status.as_ref().and_then(|s| s.code))?;
        Ok(result)
    }

    fn create_view_id_projection(schema_name: &str) -> icing::TypePropertyMask {
        icing::TypePropertyMask {
            schema_type: Some(schema_name.to_string()),
            paths: vec![VIEW_ID_NAME.to_string()],
        }
    }

    fn extract_views_from_search_result(
        search_result: &icing::SearchResultProto,
    ) -> Vec<(String, ViewId)> {
        search_result.results.iter().filter_map(Self::extract_view_from_doc).collect::<Vec<_>>()
    }

    fn extract_view_from_doc(
        doc_hit: &icing::search_result_proto::ResultProto,
    ) -> Option<(String, ViewId)> {
        let doc = doc_hit.document.as_ref()?;
        let namespace = doc.namespace.as_ref()?.clone();
        let uri = doc.uri.as_ref()?.clone();
        Some((namespace, uri))
    }

    /// Lists every view (namespace, view ID) belonging to `memory_id`.
    ///
    /// Pages through the whole result set: this backs the delete path, and a
    /// view left behind because it fell outside the first page would be an
    /// orphan that embedding search or text search can still return.
    ///
    /// Deliberately **not** restricted to non-expired documents — expired
    /// views still have to be deleted.
    pub fn get_views_by_memory_id(
        &self,
        memory_id: MemoryId,
    ) -> anyhow::Result<Vec<(String, ViewId)>> {
        /// Views per Icing page. Only affects how many round trips are needed.
        const VIEW_PAGE_SIZE: i32 = 1000;

        let search_spec = icing::SearchSpecProto {
            query: Some(build_property_equals_clause(MEMORY_ID_NAME, &memory_id)),
            term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
            schema_type_filters: vec![
                LLM_VIEW_SCHEMA_NAME.to_string(),
                TEXT_VIEW_SCHEMA_NAME.to_string(),
            ],
            enabled_features: query_features(),
            type_property_filters: vec![
                Self::create_search_filter(LLM_VIEW_SCHEMA_NAME, MEMORY_ID_NAME),
                Self::create_search_filter(TEXT_VIEW_SCHEMA_NAME, MEMORY_ID_NAME),
            ],
            ..Default::default()
        };
        let scoring_spec = icing::get_default_scoring_spec();

        let mut views = Vec::new();
        let mut page_token = PageToken::Start;
        loop {
            let (search_result, next_page_token) = self.execute_search_with_projections(
                &search_spec,
                &scoring_spec,
                VIEW_PAGE_SIZE,
                None,
                page_token,
                vec![
                    Self::create_view_id_projection(LLM_VIEW_SCHEMA_NAME),
                    Self::create_view_id_projection(TEXT_VIEW_SCHEMA_NAME),
                ],
                QueryOrigin::Internal,
            )?;
            let page = Self::extract_views_from_search_result(&search_result);
            let page_was_empty = page.is_empty();
            views.extend(page);

            // Icing signals "no more pages" with an absent or zero token, which
            // `execute_search` maps to `Start`. Guard on an empty page as well
            // so a misbehaving token can never spin forever.
            match next_page_token {
                PageToken::Token(token) if token != 0 && !page_was_empty => {
                    page_token = PageToken::Token(token);
                }
                _ => break,
            }
        }
        Ok(views)
    }

    #[cfg(test)]
    pub fn get_view_ids_by_memory_id(&self, memory_id: MemoryId) -> anyhow::Result<Vec<ViewId>> {
        let views = self.get_views_by_memory_id(memory_id)?;
        Ok(views.into_iter().map(|(_, vid)| vid).collect())
    }

    /// Extract the `blob_id` property from a memory `DocumentProto`.
    fn extract_blob_id_from_document(doc: &icing::DocumentProto) -> Option<BlobId> {
        let blob_id_name = BLOB_ID_NAME.to_string();
        doc.properties
            .iter()
            .find(|prop| prop.name.as_ref() == Some(&blob_id_name))?
            .string_values
            .first()
            .cloned()
    }

    /// Extracts the blob id from a search hit.
    ///
    /// Only used by tests that issue a raw Icing search; production reads go
    /// through `search_memories`, which extracts full metadata per hit.
    #[cfg(test)]
    fn extract_blob_id_from_doc(
        doc_hit: &icing::search_result_proto::ResultProto,
    ) -> Option<BlobId> {
        Self::extract_blob_id_from_document(doc_hit.document.as_ref()?)
    }

    /// Resolve the blob id for `memory_id` with a direct point lookup.
    ///
    /// The memory document's Icing URI is the `memory_id` itself (see the
    /// `set_key(NAMESPACE_NAME, memory_id)` call in `PendingMetadata::new`), so
    /// `Get` fetches it in O(1) without evaluating a query over the corpus.
    /// This is used by the delete path, which must operate on a memory
    /// regardless of its expiration state. Returns `None` if the document does
    /// not exist.
    fn get_blob_id_by_memory_id_point_lookup(
        &self,
        memory_id: &MemoryId,
    ) -> anyhow::Result<Option<BlobId>> {
        self.ensure_healthy()?;
        let get_result = self.icing_search_engine.get(
            NAMESPACE_NAME.as_bytes(),
            memory_id.as_bytes(),
            &icing::GetResultSpecProto::default(),
        )?;
        let code = get_result
            .status
            .as_ref()
            .context("get_blob_id_by_memory_id_point_lookup returned no status")?
            .code;
        if code == Some(icing::status_proto::Code::NotFound.into()) {
            return Ok(None);
        }
        self.check_not_corrupted("get_blob_id_by_memory_id_point_lookup", code)?;
        if code != Some(icing::status_proto::Code::Ok.into()) {
            bail!("icing get failed for memory_id {}: {:?}", memory_id, get_result.status);
        }
        let doc = get_result.document.context("icing get returned ok status but no document")?;
        Ok(Self::extract_blob_id_from_document(&doc))
    }

    fn extract_memory_id_from_doc(
        doc_hit: &icing::search_result_proto::ResultProto,
    ) -> Option<MemoryId> {
        let memory_id_name = MEMORY_ID_NAME.to_string();
        doc_hit
            .document
            .as_ref()?
            .properties
            .iter()
            .find(|prop| prop.name.as_ref() == Some(&memory_id_name))?
            .string_values
            .first()
            .cloned()
    }

    fn extract_metadata_from_doc(
        doc_hit: &icing::search_result_proto::ResultProto,
    ) -> Option<(MemoryId, BlobId)> {
        let doc = doc_hit.document.as_ref()?;
        let mut memory_id = None;
        let mut blob_id = None;

        let memory_id_name = MEMORY_ID_NAME.to_string();
        let blob_id_name = BLOB_ID_NAME.to_string();

        for prop in &doc.properties {
            if prop.name.as_ref() == Some(&memory_id_name) {
                memory_id = prop.string_values.first().cloned();
            } else if prop.name.as_ref() == Some(&blob_id_name) {
                blob_id = prop.string_values.first().cloned();
            }
        }

        match (memory_id, blob_id) {
            (Some(mid), Some(bid)) => Some((mid, bid)),
            _ => None,
        }
    }

    fn extract_memory_ids_from_search_result(
        search_result: icing::SearchResultProto,
    ) -> Vec<MemoryId> {
        search_result
            .results
            .iter()
            .filter_map(Self::extract_memory_id_from_doc)
            .collect::<Vec<_>>()
    }

    fn create_memory_id_projection(schema_name: &str) -> icing::TypePropertyMask {
        icing::TypePropertyMask {
            schema_type: Some(schema_name.to_string()),
            paths: vec![MEMORY_ID_NAME.to_string()],
        }
    }

    /// Lists every memory ID in the database, expired ones included.
    ///
    /// This and the other maintenance scans (`get_expired_memories_ids`,
    /// `count_documents_by_schema`) deliberately do **not** go through
    /// `search_memories`: that path hides expired documents, which is exactly
    /// wrong for a sweep that has to find and delete them. Lookups by name, ID
    /// or tag do go through it.
    pub fn get_all_memory_ids(&self) -> anyhow::Result<Vec<MemoryId>> {
        self.ensure_healthy()?;
        // Search for all memories.
        let mut all_memory_ids = Vec::new();
        let mut page_token = PageToken::Start;
        loop {
            let search_spec = icing::SearchSpecProto {
                query: Some(format!("hasProperty(\"{}\")", BLOB_ID_NAME)),
                enabled_features: vec![
                    icing::HAS_PROPERTY_FUNCTION_FEATURE.to_string(),
                    icing::LIST_FILTER_QUERY_LANGUAGE_FEATURE.to_string(),
                ],
                term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
                schema_type_filters: vec![SCHEMA_NAME.to_string()],
                ..Default::default()
            };
            let result_spec = icing::ResultSpecProto {
                num_per_page: Some(1000), // Max page size
                type_property_masks: vec![Self::create_memory_id_projection(SCHEMA_NAME)],
                ..Default::default()
            };
            let search_result: icing::SearchResultProto = match page_token {
                PageToken::Start => self.icing_search_engine.search(
                    &search_spec,
                    &icing::get_default_scoring_spec(),
                    &result_spec,
                )?,
                PageToken::Token(token) => self.icing_search_engine.get_next_page(token)?,
                PageToken::Invalid => bail!("Invalid page token"),
            };

            let code = search_result
                .status
                .as_ref()
                .context("get_all_memory_ids search returned no status")?
                .code;
            self.check_not_corrupted("get_all_memory_ids", code)?;
            if code != Some(icing::status_proto::Code::Ok.into()) {
                bail!("Icing search failed: {:?}", search_result.status);
            }

            let memory_ids = Self::extract_memory_ids_from_search_result(search_result.clone());
            all_memory_ids.extend(memory_ids);

            let next_page_token =
                search_result.next_page_token.map(PageToken::from).unwrap_or(PageToken::Start);
            if next_page_token == PageToken::Start {
                break;
            }
            page_token = next_page_token;
        }
        Ok(all_memory_ids)
    }

    pub fn get_all_memory_and_blob_ids(&self) -> anyhow::Result<Vec<(MemoryId, BlobId)>> {
        let memory_ids = self.get_all_memory_ids()?;
        let mut pairs = Vec::with_capacity(memory_ids.len());
        for memory_id in memory_ids {
            if let Some(blob_id) = self.get_blob_id_by_memory_id_point_lookup(&memory_id)? {
                pairs.push((memory_id, blob_id));
            }
        }
        Ok(pairs)
    }

    /// Moves a memory and its views from `old_blob_id` to `new_blob_id` in the
    /// index and in matching pending `AddMemory` log entries.
    pub fn repoint_blob(
        &mut self,
        memory_id: &MemoryId,
        old_blob_id: &BlobId,
        new_blob_id: &BlobId,
    ) -> anyhow::Result<()> {
        self.ensure_healthy()?;
        self.set_document_blob_id(NAMESPACE_NAME, memory_id, new_blob_id)?;
        for (namespace, view_id) in self.get_views_by_memory_id(memory_id.clone())? {
            self.set_document_blob_id(&namespace, &view_id, new_blob_id)?;
        }

        for op in &mut self.applied_operations {
            if let MutationOperation::AddMemory { metadata, views, text_views, old_blob_id: _ } = op
                && metadata.memory_id() == Some(memory_id.as_str())
                && Self::extract_blob_id_from_document(metadata.document()).as_ref()
                    == Some(old_blob_id)
            {
                metadata.update_blob_id(new_blob_id)?;
                for view in views.iter_mut() {
                    view.update_blob_id(new_blob_id)?;
                }
                for text_view in text_views.iter_mut() {
                    text_view.update_blob_id(new_blob_id)?;
                }
            }
        }
        Ok(())
    }

    fn set_document_blob_id(
        &mut self,
        namespace: &str,
        id: &str,
        new_blob_id: &BlobId,
    ) -> anyhow::Result<()> {
        let get_result = self.icing_search_engine.get(
            namespace.as_bytes(),
            id.as_bytes(),
            &icing::GetResultSpecProto::default(),
        )?;
        let code = get_result.status.as_ref().context("get returned no status")?.code;
        self.check_not_corrupted("set_document_blob_id", code)?;
        ensure!(
            code == Some(icing::status_proto::Code::Ok.into()),
            "icing get failed for {id}: {:?}",
            get_result.status
        );
        let mut doc = get_result.document.context("get returned ok status but no document")?;
        ensure!(set_blob_id(&mut doc, new_blob_id), "document {id} has no blobId property");
        self.put_document(&doc, "put document")?;
        Ok(())
    }

    pub fn get_expired_memories_ids(
        &self,
        page_size: i32,
        page_token: PageToken,
    ) -> anyhow::Result<(Vec<MemoryId>, PageToken)> {
        let now_ts = timestamp_to_i64(&system_time_to_timestamp(SystemTime::now()));
        let search_spec = icing::SearchSpecProto {
            query: Some(format!("({} < {})", EXPIRATION_TIMESTAMP_NAME, now_ts)),
            enabled_features: vec!["NUMERIC_SEARCH".to_string()],
            term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
            schema_type_filters: vec![SCHEMA_NAME.to_string()],
            ..Default::default()
        };
        let projection = Self::create_memory_id_projection(SCHEMA_NAME);
        let (search_result, next_page_token) = self.execute_search(
            &search_spec,
            &icing::ScoringSpecProto::default(),
            page_size,
            None,
            page_token,
            projection,
            QueryOrigin::Internal,
        )?;
        let ids = Self::extract_memory_ids_from_search_result(search_result.clone());
        if ids.is_empty() { Ok((ids, PageToken::Start)) } else { Ok((ids, next_page_token)) }
    }

    pub fn reset(&mut self) -> anyhow::Result<()> {
        self.ensure_healthy()?;
        let result_bytes = self.icing_search_engine.reset();
        let result = icing::ResetResultProto::decode(result_bytes.as_slice())?;
        let reset_code = result.status.as_ref().context("reset returned no status")?.code;
        self.check_not_corrupted("reset", reset_code)?;
        ensure!(
            reset_code == Some(icing::status_proto::Code::Ok.into()),
            "Icing reset failed: {:?}",
            result.status
        );

        let schema = Self::create_schema(&self.config)?;
        let set_schema_result = self.icing_search_engine.set_schema(&schema)?;
        let schema_code =
            set_schema_result.status.as_ref().context("set_schema returned no status")?.code;
        self.check_not_corrupted("reset set_schema", schema_code)?;
        ensure!(
            schema_code == Some(icing::status_proto::Code::Ok.into()),
            "Icing set_schema failed: {:?}",
            set_schema_result.status
        );

        self.applied_operations.push(MutationOperation::Reset);
        Ok(())
    }

    /// Runs a search, enforcing the query-size backstop.
    ///
    /// Every user-facing search goes through here, so this is the one place
    /// that can bound what reaches Icing's parser. The maintenance scans that
    /// call `icing_search_engine.search` directly are excluded deliberately:
    /// their queries are built from constants.
    #[allow(clippy::too_many_arguments)]
    fn execute_search(
        &self,
        search_spec: &icing::SearchSpecProto,
        scoring_spec: &icing::ScoringSpecProto,
        page_size: i32,
        limit: Option<i32>,
        page_token: PageToken,
        result_projection: icing::TypePropertyMask,
        origin: QueryOrigin,
    ) -> anyhow::Result<(icing::SearchResultProto, PageToken)> {
        self.execute_search_with_projections(
            search_spec,
            scoring_spec,
            page_size,
            limit,
            page_token,
            vec![result_projection],
            origin,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_search_with_projections(
        &self,
        search_spec: &icing::SearchSpecProto,
        scoring_spec: &icing::ScoringSpecProto,
        page_size: i32,
        limit: Option<i32>,
        page_token: PageToken,
        result_projections: Vec<icing::TypePropertyMask>,
        origin: QueryOrigin,
    ) -> anyhow::Result<(icing::SearchResultProto, PageToken)> {
        self.ensure_healthy()?;
        ensure_query_within_limit(search_spec, origin)?;

        const DEFAULT_PAGE_SIZE: i32 = 10;
        let num_per_page = if page_size > 0 { page_size } else { DEFAULT_PAGE_SIZE };

        let mut result_spec = icing::ResultSpecProto {
            num_per_page: Some(num_per_page),
            num_to_score: Some(i32::MAX),
            ..Default::default()
        };

        if let Some(limit_val) = limit {
            result_spec.result_group_type =
                Some(icing::result_spec_proto::ResultGroupingType::Namespace as i32);
            result_spec.result_groupings = vec![icing::result_spec_proto::ResultGrouping {
                entry_groupings: vec![icing::result_spec_proto::result_grouping::Entry {
                    namespace: Some(NAMESPACE_NAME.to_string()),
                    schema: None,
                }],
                max_results: Some(limit_val),
            }];
        }

        result_spec.type_property_masks.extend(result_projections);

        let search_result = match page_token {
            PageToken::Start => {
                self.icing_search_engine.search(search_spec, scoring_spec, &result_spec)?
            }
            PageToken::Token(token) => self.icing_search_engine.get_next_page(token)?,
            PageToken::Invalid => {
                if origin == QueryOrigin::User {
                    return Err(invalid_search_query("invalid page token"));
                }
                bail!("invalid page token");
            }
        };

        let code = search_result.status.as_ref().context("execute_search returned no status")?.code;
        self.check_not_corrupted("execute_search", code)?;
        if origin == QueryOrigin::User
            && code == Some(icing::status_proto::Code::InvalidArgument.into())
        {
            return Err(invalid_search_query(format!(
                "Icing search rejected invalid query: {:?}",
                search_result.status
            )));
        }
        if code != Some(icing::status_proto::Code::Ok.into()) {
            bail!("Icing search failed for {:?}", search_result.status);
        }

        let next_page_token =
            search_result.next_page_token.map(PageToken::from).unwrap_or(PageToken::Start);
        Ok((search_result, next_page_token))
    }

    // =========================================================================
    // Search API v2 implementation
    // =========================================================================

    /// Entry point for the Search API v2.
    ///
    /// Translates a `SearchMemoriesRequest` into Icing search/scoring specs,
    /// executes the query, and returns matching memory blob IDs with scores.
    pub fn search_memories(
        &self,
        request: &SearchMemoriesRequest,
    ) -> anyhow::Result<(SearchResultIds, PageToken)> {
        self.ensure_healthy()?;
        // Build the Icing search spec from the filter tree.
        let mut search_spec = self.build_search_memories_filter(&request.filter)?;

        // Expired documents are never visible to a search, regardless of the
        // caller's filter.
        restrict_to_non_expired(&mut search_spec);

        let scoring_spec = Self::build_search_memories_sort(&request.sort, &mut search_spec)?;

        debug!("search_spec: {:?}", search_spec);
        debug!("scoring_spec: {:?}", scoring_spec);

        let page_size = request.page_size;

        let page_token = PageToken::try_from(request.page_token.clone())
            .map_err(|e| invalid_search_query(format!("invalid page token: {e}")))?;

        let projection = Self::create_memory_and_blob_id_projection(SCHEMA_NAME);

        let limit = if request.limit > 0 { Some(request.limit) } else { None };

        let (search_result, next_page_token) = self.execute_search(
            &search_spec,
            &scoring_spec,
            page_size,
            limit,
            page_token,
            projection,
            QueryOrigin::User,
        )?;

        debug!("search_result: {:?}", search_result);

        let mut search_result_ids = SearchResultIds::default();
        for result in &search_result.results {
            if let Some((memory_id, blob_id)) = Self::extract_metadata_from_doc(result) {
                let score = result.score.map(|s| s as f32).unwrap_or(0.0);
                search_result_ids.items.push(SearchResultId {
                    memory_id,
                    blob_id,
                    score,
                    view_ids: Vec::new(),
                    view_scores: Vec::new(),
                });
            }
        }

        Ok((search_result_ids, next_page_token))
    }

    /// Translate `SearchMemoriesSort` into an Icing `ScoringSpecProto`.
    ///
    /// All sort modes use a single Icing query with `AdvancedScoringExpression`
    /// and `getScorableProperty()` to read int64 property values at scoring
    /// time. Memories **with** the sorted field always receive a higher score
    /// than memories without it, so missing-field items naturally sort last.
    fn build_search_memories_sort(
        sorts: &[SearchMemoriesSort],
        search_spec: &mut icing::SearchSpecProto,
    ) -> anyhow::Result<icing::ScoringSpecProto> {
        use sealed_memory_rust_proto::oak::private_memory::search_memories_sort::Sort;

        if sorts.is_empty() {
            // Default: created_timestamp descending.
            return Ok(icing::ScoringSpecProto {
                rank_by: Some(
                    icing::scoring_spec_proto::ranking_strategy::Code::CreationTimestamp.into(),
                ),
                ..Default::default()
            });
        }

        if sorts.len() != 1 {
            return Err(invalid_search_query("Only one sort field is supported for now"));
        }
        // Use only the first sort field (Icing supports a single ranking).
        let sort = sorts[0]
            .sort
            .as_ref()
            .ok_or_else(|| invalid_search_query("SearchMemoriesSort.sort is required"))?;
        match sort {
            Sort::CreatedTimestampSort(ts) => {
                if ts.order() == SortOrder::OrderAscending {
                    Ok(icing::ScoringSpecProto {
                        rank_by: Some(
                            icing::scoring_spec_proto::ranking_strategy::Code::AdvancedScoringExpression.into(),
                        ),
                        advanced_scoring_expression: Some(
                            "-1 * this.creationTimestamp()".to_string(),
                        ),
                        ..Default::default()
                    })
                } else {
                    Ok(icing::ScoringSpecProto {
                        rank_by: Some(
                            icing::scoring_spec_proto::ranking_strategy::Code::CreationTimestamp
                                .into(),
                        ),
                        ..Default::default()
                    })
                }
            }
            Sort::EventTimestampSort(ts) => Ok(Self::build_scorable_property_sort(
                SCHEMA_NAME,
                EVENT_TIMESTAMP_NAME,
                ts.order() == SortOrder::OrderAscending,
            )),
            Sort::ExpirationTimestampSort(ts) => Ok(Self::build_scorable_property_sort(
                SCHEMA_NAME,
                EXPIRATION_TIMESTAMP_NAME,
                ts.order() == SortOrder::OrderAscending,
            )),
            Sort::EmbeddingSort(emb) => Self::build_embedding_sort(emb, search_spec),
            Sort::TextViewSort(tvs) => Self::build_text_view_sort(tvs, search_spec),
        }
    }

    fn build_embedding_sort(
        sort: &EmbeddingSort,
        search_spec: &mut icing::SearchSpecProto,
    ) -> anyhow::Result<icing::ScoringSpecProto> {
        if let Some(query) = &search_spec.query
            && query.contains("getEmbeddingParameter")
        {
            return Err(invalid_search_query(
                "Sorting and filtering by embedding at the same time currently not implemented",
            ));
        }

        let embedding = sort
            .embedding
            .as_ref()
            .ok_or_else(|| invalid_search_query("EmbeddingSort.embedding is required"))?;

        if sort.order() == SortOrder::OrderAscending {
            return Err(invalid_search_query(
                "Ascending embedding order currently not implemented",
            ));
        }

        let mut query_string = "semanticSearch(getEmbeddingParameter(0))".to_string();
        if !sort.view_type.is_empty() {
            query_string = format!(
                "{} AND {}",
                build_property_equals_clause(VIEW_TYPE_NAME, &sort.view_type),
                query_string
            );
        }

        search_spec.join_spec = Some(Box::new(icing::JoinSpecProto {
            parent_property_expression: Some("this.qualifiedId()".to_string()),
            child_property_expression: Some(MEMORY_QUALIFIED_ID_NAME.to_string()),
            nested_spec: Some(Box::new(icing::join_spec_proto::NestedSpecProto {
                search_spec: Some(Box::new(icing::SearchSpecProto {
                    query: Some(query_string),
                    term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
                    schema_type_filters: vec![LLM_VIEW_SCHEMA_NAME.to_string()],
                    embedding_query_metric_type: Some(
                        icing::search_spec_proto::embedding_query_metric_type::Code::DotProduct.into(),
                    ),
                    embedding_query_vectors: vec![icing::create_vector_proto(
                        embedding.model_signature.as_str(),
                        &embedding.values,
                    )],
                    enabled_features: query_features(),
                    ..Default::default()
                })),
                scoring_spec: Some(icing::ScoringSpecProto {
                    rank_by: Some(
                        icing::scoring_spec_proto::ranking_strategy::Code::AdvancedScoringExpression.into(),
                    ),
                    advanced_scoring_expression: Some(
                        "sum(this.matchedSemanticScores(getEmbeddingParameter(0)))".to_string(),
                    ),
                    ..Default::default()
                }),
                result_spec: Some(icing::ResultSpecProto {
                    num_to_score: Some(i32::MAX),
                    ..Default::default()
                }),
            })),
            ..Default::default()
        }));

        let scoring_spec = icing::ScoringSpecProto {
            rank_by: Some(
                icing::scoring_spec_proto::ranking_strategy::Code::AdvancedScoringExpression.into(),
            ),
            // We take the max of embedding scores and (creation time - 1e20).
            // Since embedding scores are in the range 0-1, this ensures any
            // memory with embeddings will be ranked above any memory without.
            advanced_scoring_expression: Some(
                "maxOrDefault(this.childrenRankingSignals(), this.creationTimestamp() - 1e20)"
                    .to_string(),
            ),
            order_by: Some(icing::scoring_spec_proto::order::Code::Desc.into()),
            ..Default::default()
        };

        Ok(scoring_spec)
    }

    fn build_text_view_sort(
        sort: &sealed_memory_rust_proto::oak::private_memory::TextViewSort,
        search_spec: &mut icing::SearchSpecProto,
    ) -> anyhow::Result<icing::ScoringSpecProto> {
        if let Some(query) = &search_spec.query
            && query.contains("getEmbeddingParameter")
        {
            return Err(invalid_search_query(
                "Sorting by text view and filtering by embedding at the same time currently not implemented",
            ));
        }

        if sort.keywords.is_empty() {
            return Err(invalid_search_query("TextViewSort.keywords must not be empty"));
        }
        let mut keywords = Vec::with_capacity(sort.keywords.len());
        for kw in &sort.keywords {
            if kw.is_empty()
                || !(kw.chars().all(|c| c.is_alphabetic()) || kw.chars().all(|c| c.is_numeric()))
            {
                return Err(invalid_search_query(
                    "Each keyword in TextViewSort.keywords must be a single non-empty alphabetic or numeric token",
                ));
            }
            let normalized = kw.to_lowercase();
            if !keywords.contains(&normalized) {
                keywords.push(normalized);
            }
        }

        let mut query_string = format!("{}:({})", TEXT_VIEW_TEXT_NAME, keywords.join(" OR "));
        if !sort.view_type.is_empty() {
            query_string = format!(
                "{} AND {}",
                build_property_equals_clause(VIEW_TYPE_NAME, &sort.view_type),
                query_string
            );
        }

        let inner_scoring_spec = icing::ScoringSpecProto {
            rank_by: Some(icing::scoring_spec_proto::ranking_strategy::Code::RelevanceScore.into()),
            type_property_weights: vec![icing::TypePropertyWeights {
                schema_type: Some(TEXT_VIEW_SCHEMA_NAME.to_string()),
                property_weights: vec![icing::PropertyWeight {
                    path: Some(VIEW_TYPE_NAME.to_string()),
                    weight: Some(0.0),
                }],
            }],
            ..Default::default()
        };

        search_spec.join_spec = Some(Box::new(icing::JoinSpecProto {
            parent_property_expression: Some("this.qualifiedId()".to_string()),
            child_property_expression: Some(MEMORY_QUALIFIED_ID_NAME.to_string()),
            nested_spec: Some(Box::new(icing::join_spec_proto::NestedSpecProto {
                search_spec: Some(Box::new(icing::SearchSpecProto {
                    query: Some(query_string),
                    term_match_type: Some(icing::term_match_type::Code::Prefix.into()),
                    schema_type_filters: vec![TEXT_VIEW_SCHEMA_NAME.to_string()],
                    enabled_features: query_features(),
                    ..Default::default()
                })),
                scoring_spec: Some(inner_scoring_spec),
                ..Default::default()
            })),
            ..Default::default()
        }));

        let scoring_spec = icing::ScoringSpecProto {
            rank_by: Some(
                icing::scoring_spec_proto::ranking_strategy::Code::AdvancedScoringExpression.into(),
            ),
            // Take the max of text view relevance scores and (creation time -
            // 1e20). Since relevance scores are non-negative, this ensures any
            // memory with a matching text view is ranked above any memory
            // without.
            advanced_scoring_expression: Some(
                "maxOrDefault(this.childrenRankingSignals(), this.creationTimestamp() - 1e20)"
                    .to_string(),
            ),
            order_by: Some(icing::scoring_spec_proto::order::Code::Desc.into()),
            ..Default::default()
        };

        Ok(scoring_spec)
    }

    /// Build a `ScoringSpecProto` that sorts by a scorable int64 property.
    ///
    /// Uses `getScorableProperty(schema, property)` as the advanced scoring
    /// expression. Memories without the property receive a sentinel score
    /// via `maxOrDefault` so they always rank last.
    ///
    /// - Descending (default): higher property value → higher score → ranked
    ///   first. Missing items get score -1 (via `maxOrDefault`), ranked last.
    /// - Ascending: lower values come first via `order_by = ASC`. Missing items
    ///   get score 1e18 (via `maxOrDefault`), ranked last.
    fn build_scorable_property_sort(
        schema_name: &str,
        property_name: &str,
        ascending: bool,
    ) -> icing::ScoringSpecProto {
        // `getScorableProperty` returns an empty list when the property is
        // absent, so `maxOrDefault(list, default)` lets us assign a sentinel
        // score that pushes missing items to the end regardless of direction.
        //
        // `this.creationTimestamp() / 1e18` is a tiebreaker that ensures
        // deterministic ordering when multiple documents share the same
        // property value (or are all missing it). Dividing by 1e18 keeps
        // the tiebreaker magnitude negligible compared to timestamp values
        // (~1e9–1e12), so it only affects ordering among ties.
        let (default_val, order_by) = if ascending {
            // Missing → huge value → sorted last in ASC.
            ("1e18", Some(icing::scoring_spec_proto::order::Code::Asc.into()))
        } else {
            // Missing → -1 → sorted last in DESC.
            ("-1", None)
        };
        let scorable_property =
            format!("getScorableProperty(\"{schema_name}\", \"{property_name}\")");
        let primary_score = format!("maxOrDefault({scorable_property}, {default_val})");
        let tiebreaker = "this.creationTimestamp() / 1e18";
        let expression = format!("{primary_score} + {tiebreaker}");
        icing::ScoringSpecProto {
            rank_by: Some(
                icing::scoring_spec_proto::ranking_strategy::Code::AdvancedScoringExpression.into(),
            ),
            advanced_scoring_expression: Some(expression),
            order_by,
            scoring_feature_types_enabled: vec![
                icing::ScoringFeatureType::ScorablePropertyRanking.into(),
            ],
            // Map the schema name used in getScorableProperty() to the actual
            // Icing schema type. Required for the scoring visitor to resolve
            // the schema type reference.
            schema_type_alias_map_protos: vec![icing::SchemaTypeAliasMapProto {
                alias_schema_type: Some(schema_name.to_string()),
                schema_types: vec![schema_name.to_string()],
            }],
            ..Default::default()
        }
    }

    /// Recursively translate a `SearchMemoriesFilter` into an Icing
    /// `SearchSpecProto`.
    fn build_search_memories_filter(
        &self,
        filter: &Option<SearchMemoriesFilter>,
    ) -> anyhow::Result<icing::SearchSpecProto> {
        self.build_search_memories_filter_at_depth(filter, 0)
    }

    /// Body of [`Self::build_search_memories_filter`], tracking nesting depth.
    ///
    /// `depth` is the number of enclosing boolean operators. It is bounded by
    /// [`MAX_FILTER_DEPTH`] because the translation recurses once per level
    /// *and* emits one parenthesis pair per level into the query string, which
    /// Icing then parses with its own recursive-descent parser.
    fn build_search_memories_filter_at_depth(
        &self,
        filter: &Option<SearchMemoriesFilter>,
        depth: usize,
    ) -> anyhow::Result<icing::SearchSpecProto> {
        use search_memories_filter::Value;
        if depth > MAX_FILTER_DEPTH {
            return Err(invalid_search_query(format!(
                "filter nesting exceeds the maximum depth of {MAX_FILTER_DEPTH}"
            )));
        }
        let value = match filter.as_ref().and_then(|f| f.value.as_ref()) {
            // No filter provided, default to selecting everything.
            Some(v) => v,
            None => {
                return Ok(icing::SearchSpecProto {
                    schema_type_filters: vec![SCHEMA_NAME.to_string()],
                    ..Default::default()
                });
            }
        };
        match value {
            Value::IdFilter(f) => self.build_string_filter_spec(MEMORY_ID_NAME, &f.value),
            Value::NameFilter(f) => self.build_string_filter_spec(NAME_NAME, &f.value),
            Value::TagsFilter(f) => self.build_string_filter_spec(TAG_NAME, &f.value),
            Value::CreatedTimestampFilter(f) => {
                self.build_time_filter_spec(CREATED_TIMESTAMP_NAME, f)
            }
            Value::EventTimestampFilter(f) => self.build_time_filter_spec(EVENT_TIMESTAMP_NAME, f),
            Value::ExpirationTimestampFilter(f) => {
                self.build_time_filter_spec(EXPIRATION_TIMESTAMP_NAME, f)
            }
            Value::EmbeddingFilter(f) => self.build_embedding_filter_spec(f),
            Value::AndOperator(filters) => {
                self.build_composite_filter(&filters.filters, "AND", depth)
            }
            Value::OrOperator(filters) => {
                self.build_composite_filter(&filters.filters, "OR", depth)
            }
            Value::NotOperator(inner) => {
                let mut child = self
                    .build_search_memories_filter_at_depth(&Some((**inner).clone()), depth + 1)?;
                let child_query = child
                    .query
                    .take()
                    .ok_or_else(|| invalid_search_query("child filter produced no query"))?;
                child.query = Some(format!("NOT ({child_query})"));
                Ok(child)
            }
        }
    }

    /// Combine multiple sub-filters with a boolean operator (AND / OR).
    ///
    /// `depth` is the caller's nesting depth; children are built one level
    /// deeper. See [`Self::build_search_memories_filter_at_depth`].
    fn build_composite_filter(
        &self,
        filters: &[SearchMemoriesFilter],
        operator: &str,
        depth: usize,
    ) -> anyhow::Result<icing::SearchSpecProto> {
        if filters.is_empty() {
            return Err(invalid_search_query("composite filter must have at least one child"));
        }
        let mut sub_queries = Vec::new();
        let mut embedding_filter_count = 0;
        let mut merged_features: Vec<String> = Vec::new();
        let mut merged_spec = icing::SearchSpecProto::default();

        for child_filter in filters {
            let child =
                self.build_search_memories_filter_at_depth(&Some(child_filter.clone()), depth + 1)?;
            if let Some(q) = child.query {
                if q.contains("getEmbeddingParameter") {
                    embedding_filter_count += 1;
                    if embedding_filter_count > 1 {
                        return Err(invalid_search_query(
                            "Multiple embedding filters not currently implemented",
                        ));
                    }
                }
                sub_queries.push(q);
            }
            for feat in child.enabled_features {
                if !merged_features.contains(&feat) {
                    merged_features.push(feat);
                }
            }
            // Inherit schema_type_filters and term_match_type from children.
            if merged_spec.term_match_type.is_none() {
                merged_spec.term_match_type = child.term_match_type;
            }
            for st in child.schema_type_filters {
                if !merged_spec.schema_type_filters.contains(&st) {
                    merged_spec.schema_type_filters.push(st);
                }
            }
            if child.embedding_query_metric_type.is_some() {
                merged_spec.embedding_query_metric_type = child.embedding_query_metric_type;
            }
            if !child.embedding_query_vectors.is_empty() {
                merged_spec.embedding_query_vectors.extend(child.embedding_query_vectors);
            }
        }

        let combined = sub_queries
            .iter()
            .map(|q| format!("({q})"))
            .collect::<Vec<_>>()
            .join(&format!(" {operator} "));
        merged_spec.query = Some(combined);
        merged_spec.enabled_features = merged_features;
        Ok(merged_spec)
    }

    /// Build an Icing `SearchSpecProto` for an exact-match string property
    /// filter.
    ///
    /// `field_name` must be indexed `Verbatim`; see
    /// [`build_property_equals_clause`].
    fn build_string_filter_spec(
        &self,
        field_name: &str,
        value: &str,
    ) -> anyhow::Result<icing::SearchSpecProto> {
        let query_string = build_property_equals_clause(field_name, value);
        let search_spec = icing::SearchSpecProto {
            query: Some(query_string),
            enabled_features: query_features(),
            term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
            schema_type_filters: vec![SCHEMA_NAME.to_string()],
            ..Default::default()
        };
        Ok(search_spec)
    }

    /// Build an Icing `SearchSpecProto` for an embedding filter.
    fn build_embedding_filter_spec(
        &self,
        filter: &EmbeddingFilter,
    ) -> anyhow::Result<icing::SearchSpecProto> {
        let embedding: &Embedding = filter
            .embedding
            .as_ref()
            .ok_or_else(|| invalid_search_query("EmbeddingFilter.embedding is required"))?;
        let minimum_score: f32 = filter.minimum_score;
        let view_type: &str = &filter.view_type;

        // Search the first embedding property, specified by `EMBEDDING_NAME`.
        // Since we have only one embedding property, this is the one to go.
        let mut query_string =
            format!("semanticSearch(getEmbeddingParameter(0), {minimum_score}, 1)");
        if !view_type.is_empty() {
            query_string = format!(
                "{} AND {}",
                build_property_equals_clause(VIEW_TYPE_NAME, view_type),
                query_string
            );
        }

        let search_spec = icing::SearchSpecProto {
            term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
            embedding_query_metric_type: Some(
                icing::search_spec_proto::embedding_query_metric_type::Code::DotProduct.into(),
            ),
            embedding_query_vectors: vec![icing::create_vector_proto(
                embedding.model_signature.as_str(),
                &embedding.values,
            )],
            query: Some(query_string),
            enabled_features: query_features(),
            schema_type_filters: vec![LLM_VIEW_SCHEMA_NAME.to_string()],
            ..Default::default()
        };
        Ok(search_spec)
    }

    /// Build an Icing `SearchSpecProto` for a timestamp comparison filter.
    fn build_time_filter_spec(
        &self,
        field_name: &str,
        filter: &TimeFilter,
    ) -> anyhow::Result<icing::SearchSpecProto> {
        let timestamp = filter
            .value
            .as_ref()
            .ok_or_else(|| invalid_search_query("TimeFilter.value is required"))?;
        let value = timestamp_to_i64(timestamp);
        let op = match filter.comparison() {
            ComparisonType::Unspecified | ComparisonType::Eq => "==",
            ComparisonType::Gte => ">=",
            ComparisonType::Lte => "<=",
            ComparisonType::Lt => "<",
            ComparisonType::Gt => ">",
        };
        let query_string = format!("({field_name} {op} {value})");
        let search_spec = icing::SearchSpecProto {
            query: Some(query_string),
            enabled_features: vec![
                "NUMERIC_SEARCH".to_string(),
                icing::LIST_FILTER_QUERY_LANGUAGE_FEATURE.to_string(),
            ],
            term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
            schema_type_filters: vec![SCHEMA_NAME.to_string()],
            ..Default::default()
        };
        Ok(search_spec)
    }

    pub fn delete_document_with_namespace(
        &mut self,
        namespace: &str,
        id: &str,
    ) -> anyhow::Result<()> {
        self.ensure_healthy()?;
        let result = self.icing_search_engine.delete(namespace.as_bytes(), id.as_bytes())?;
        let code = result.status.as_ref().context("delete_document returned no status")?.code;
        self.check_not_corrupted("delete_document", code)?;
        if code != Some(icing::status_proto::Code::Ok.into()) {
            bail!(
                "Failed to delete document with namespace {} and id {}: {:?}",
                namespace,
                id,
                result.status
            );
        }
        Ok(())
    }

    pub fn delete_document(&mut self, blob_id: &BlobId) -> anyhow::Result<()> {
        self.delete_document_with_namespace(NAMESPACE_NAME, blob_id)
    }

    /// Deletes the given memories from the database. Returns the IDs of any
    /// memories that were not found (these are silently skipped).
    pub fn delete_memories(&mut self, memory_ids: &[MemoryId]) -> anyhow::Result<Vec<MemoryId>> {
        self.delete_memories_with_kind(memory_ids, RemovalKind::ExplicitDelete)
    }

    /// Deletes memories found by the cleanup of expired memories. Unlike
    /// [`Self::delete_memories`], rebasing this removal onto a newer database
    /// keeps a memory that was updated there in the meantime, and does not
    /// conflict with that update.
    pub fn delete_expired_memories(
        &mut self,
        memory_ids: &[MemoryId],
    ) -> anyhow::Result<Vec<MemoryId>> {
        self.delete_memories_with_kind(memory_ids, RemovalKind::ExpiredCleanup)
    }

    fn delete_memories_with_kind(
        &mut self,
        memory_ids: &[MemoryId],
        kind: RemovalKind,
    ) -> anyhow::Result<Vec<MemoryId>> {
        self.ensure_healthy()?;
        let mut not_found_ids = Vec::new();
        for memory_id in memory_ids {
            // Resolve the blob ID before deleting the document, since the
            // mapping lives inside the Icing document itself.
            match self.get_blob_id_by_memory_id_point_lookup(memory_id)? {
                Some(blob_id) => {
                    self.delete_memory_documents(memory_id)?;
                    self.applied_operations.push(MutationOperation::Remove {
                        memory_id: memory_id.clone(),
                        blob_id,
                        kind,
                    });
                }
                None => {
                    not_found_ids.push(memory_id.clone());
                }
            }
        }
        Ok(not_found_ids)
    }

    /// Remove memory documents from the Icing index without recording a
    /// mutation. Used during rebase replay for AddMemory upsert cleanup
    /// where the deleted documents belong to the remote base.
    fn delete_memory_documents(&mut self, memory_id: &MemoryId) -> anyhow::Result<()> {
        let views = self.get_views_by_memory_id(memory_id.clone())?;
        for (namespace, view_id) in views {
            self.delete_document_with_namespace(&namespace, &view_id)?;
        }
        self.delete_document(memory_id)
    }

    /// Returns the blob IDs from all `Remove` operations in the mutation log.
    ///
    /// These are the blobs whose external storage should be soft-deleted
    /// after the Icing index has been successfully persisted.
    pub fn pending_blob_deletes(&self) -> Vec<BlobId> {
        self.applied_operations
            .iter()
            .filter_map(|op| match op {
                MutationOperation::Remove { blob_id, .. } => Some(blob_id.clone()),
                _ => None,
            })
            .collect()
    }

    /// Returns `(memory_id, blob_id)` pairs for pending `AddMemory` ops whose
    /// blob ID is still live in the index.
    pub fn get_pending_add_memory_blob_ids(&self) -> anyhow::Result<Vec<(MemoryId, BlobId)>> {
        let mut pairs = Vec::new();
        let mut seen = HashSet::new();
        for op in &self.applied_operations {
            let MutationOperation::AddMemory { metadata, .. } = op else { continue };
            let (Some(memory_id), Some(blob_id)) =
                (metadata.memory_id(), Self::extract_blob_id_from_document(metadata.document()))
            else {
                continue;
            };
            let memory_id = memory_id.to_string();
            if self.get_blob_id_by_memory_id_point_lookup(&memory_id)?.as_ref() == Some(&blob_id)
                && seen.insert(blob_id.clone())
            {
                pairs.push((memory_id, blob_id));
            }
        }
        Ok(pairs)
    }

    /// Returns true if this instance was created fresh, without any previously
    /// existing data.
    pub fn needs_writeback(&self) -> bool {
        !self.applied_operations.is_empty()
    }

    /// Clear the mutation log after the database has been successfully
    /// persisted. Without this, stale operations would be replayed on
    /// subsequent rebases, causing spurious upserts and redundant persists.
    pub fn mark_persisted(&mut self) {
        self.applied_operations.clear();
    }

    /// Imports `new_base_blob` and replays pending mutations from
    /// `apply_changes_from` according to `conflict_policy`.
    ///
    /// * [`ConflictPolicy::Rebase`] (default): replays all mutations onto
    ///   `new_base_blob`, overwriting colliding entries.
    /// * [`ConflictPolicy::FailOnWriteConflict`]: checks each mutation against
    ///   `new_db` as operations are replayed. On conflict, `new_db` is
    ///   re-imported cleanly from `new_base_blob` with an empty mutation log
    ///   and returned alongside [`WriteConflict`].
    ///
    /// Returns the resulting database together with either the count of
    /// operations that failed to replay (`Ok(failed_count)`) or the detected
    /// [`WriteConflict`] (`Err(conflict)`).
    ///
    /// # Errors
    ///
    /// Returns an error if importing `new_base_blob` or querying the Icing
    /// index fails.
    pub fn import_with_changes(
        new_base_dir: IcingTempDir,
        new_base_blob: &[u8],
        apply_changes_from: &IcingMetaDatabase,
        conflict_policy: ConflictPolicy,
    ) -> anyhow::Result<(Self, Result<usize, WriteConflict>)> {
        apply_changes_from.ensure_healthy()?;
        let enable_int8_embedding = apply_changes_from.config.enable_int8_embedding;
        let config = IcingDatabaseConfig { base_dir: new_base_dir, enable_int8_embedding };
        let mut new_db =
            Self::import_with_metrics(new_base_blob, config, &apply_changes_from.metrics)?;
        let mut failed_operations: usize = 0;
        let mut touched_memory_ids: HashSet<MemoryId> = HashSet::new();

        // Apply each operation to `new_db`, checking for write conflicts first
        // when `FailOnWriteConflict` is enabled. This recreates
        // `applied_operations` on `new_db` as a side effect in case it is
        // rebased again.
        for operation in apply_changes_from.applied_operations.iter() {
            if conflict_policy == ConflictPolicy::FailOnWriteConflict
                && let Some(conflict) =
                    new_db.check_operation_conflict(operation, &mut touched_memory_ids)?
            {
                drop(new_db);
                let clean_db = Self::import_with_metrics(
                    new_base_blob,
                    IcingDatabaseConfig {
                        base_dir: IcingTempDir::new("pm-rebase"),
                        enable_int8_embedding,
                    },
                    &apply_changes_from.metrics,
                )?;
                return Ok((clean_db, Err(conflict)));
            }

            let result = match operation {
                MutationOperation::Create => Ok(()),
                MutationOperation::AddMemory { metadata, views, text_views, old_blob_id } => {
                    // Enforce name uniqueness: delete every memory in the new
                    // base already carrying this name. This mirrors the
                    // handler-level semantics where a name identifies a unique
                    // memory, and the replayed AddMemory is the authoritative
                    // one.
                    //
                    // `find_memories_by_name` is used rather than the point
                    // lookup because the new base may itself already contain
                    // duplicates. The point lookup reports those as an error,
                    // which this replay used to discard along with the
                    // deletion — leaving the existing memories in place and
                    // then adding one more, so every rebase widened the
                    // violation instead of repairing it.
                    if let Some(name) = metadata.name() {
                        match new_db.find_memories_by_name(name) {
                            Ok(existing) => {
                                for (existing_id, _) in existing {
                                    let _ = new_db.delete_memory_documents(&existing_id);
                                }
                            }
                            Err(e) => {
                                error!("failed to resolve name {name} while rebasing: {e}")
                            }
                        }
                    }
                    // Also handle ID-based upsert: if the memory ID already
                    // exists, delete it first to clear stale views.
                    if let Some(memory_id) = metadata.memory_id()
                        && let Ok(Some(_)) = new_db.get_blob_id_by_memory_id(memory_id.to_string())
                    {
                        let _ = new_db.delete_memory_documents(&memory_id.to_string());
                    }
                    new_db.put_memory_with_views(
                        metadata.clone(),
                        views.clone(),
                        text_views.clone(),
                        old_blob_id.clone(),
                    )
                }
                MutationOperation::Remove { memory_id, blob_id, kind } => {
                    // Opportunistic TTL cleanup must not delete a memory whose
                    // blob changed in `new_db` (e.g., concurrent TTL
                    // extension).
                    if *kind == RemovalKind::ExpiredCleanup {
                        match new_db.get_blob_id_by_memory_id_point_lookup(memory_id) {
                            Ok(Some(head_blob_id)) if head_blob_id == *blob_id => new_db
                                .delete_memories_with_kind(
                                    std::slice::from_ref(memory_id),
                                    RemovalKind::ExpiredCleanup,
                                )
                                .map(|_| ()),
                            Ok(_) => Ok(()),
                            Err(e) => Err(e),
                        }
                    } else {
                        // Replay the removal, keeping its kind. If the memory
                        // still exists in the new base, a fresh Remove with the
                        // correct blob_id is recorded. If it's already gone, it
                        // is silently skipped.
                        new_db
                            .delete_memories_with_kind(std::slice::from_ref(memory_id), *kind)
                            .map(|_| ())
                    }
                }
                MutationOperation::Reset => new_db.reset(),
            };

            new_db.ensure_healthy()?;
            if result.is_err() {
                error!("Warning: failed to apply operation onto new database");
                failed_operations += 1;
            }
        }

        Ok((new_db, Ok(failed_operations)))
    }

    /// Returns the conflict, if any, between `operation` and `self` (the
    /// incrementally replayed head database), updating `touched_memory_ids`
    /// when no conflict is found.
    fn check_operation_conflict(
        &self,
        operation: &MutationOperation,
        touched_memory_ids: &mut HashSet<MemoryId>,
    ) -> anyhow::Result<Option<WriteConflict>> {
        match operation {
            MutationOperation::Create => Ok(None),
            MutationOperation::Reset => {
                // Check if any documents exist in the remote index prior to the
                // Reset. If count > 0, it means a concurrent session
                // created/held memories on the remote head
                // (`Database::reset_memory` clears local additions before
                // calling `IcingMetaDatabase::reset`).
                if self.count_documents_by_schema(SCHEMA_NAME)? > 0 {
                    return Ok(Some(WriteConflict::new(
                        "memories were concurrently created before reset",
                    )));
                }
                touched_memory_ids.clear();
                Ok(None)
            }
            MutationOperation::AddMemory { metadata, old_blob_id, .. } => {
                let Some(memory_id) = metadata.memory_id() else {
                    return Ok(None);
                };
                // Only the first explicit operation touching `memory_id` in
                // this session reflects the blob version observed in the
                // session's base snapshot; subsequent same-session upserts
                // record uncommitted session-local `blob_id`s.
                if touched_memory_ids.insert(memory_id.to_string()) {
                    let head_blob_id =
                        self.get_blob_id_by_memory_id_point_lookup(&memory_id.to_string())?;
                    match old_blob_id {
                        Some(old_blob_id) if head_blob_id.as_deref() != Some(old_blob_id) => {
                            return Ok(Some(WriteConflict::new(format!(
                                "memory {memory_id} was concurrently changed or deleted"
                            ))));
                        }
                        None if head_blob_id.is_some() => {
                            return Ok(Some(WriteConflict::new(format!(
                                "memory {memory_id} was concurrently created"
                            ))));
                        }
                        _ => {}
                    }
                }
                if let Some(name) = metadata.name()
                    && self.find_memories_by_name(name)?.into_iter().any(|(id, _)| id != memory_id)
                {
                    return Ok(Some(WriteConflict::new(format!(
                        "a memory named {name} was concurrently created"
                    ))));
                }
                Ok(None)
            }
            MutationOperation::Remove { memory_id, blob_id, kind } => match kind {
                RemovalKind::ExpiredCleanup => Ok(None),
                RemovalKind::UpsertCleanup => {
                    if touched_memory_ids.insert(memory_id.clone())
                        && self.get_blob_id_by_memory_id_point_lookup(memory_id)?.as_deref()
                            != Some(blob_id.as_str())
                    {
                        return Ok(Some(WriteConflict::new(format!(
                            "memory {memory_id} was concurrently changed or deleted"
                        ))));
                    }
                    Ok(None)
                }
                RemovalKind::ExplicitDelete => {
                    if touched_memory_ids.contains(memory_id) {
                        return Ok(None);
                    }
                    match self.get_blob_id_by_memory_id_point_lookup(memory_id)? {
                        Some(head_blob_id) if head_blob_id != *blob_id => {
                            Ok(Some(WriteConflict::new(format!(
                                "memory {memory_id} was concurrently changed"
                            ))))
                        }
                        Some(_) => {
                            touched_memory_ids.insert(memory_id.clone());
                            Ok(None)
                        }
                        None => Ok(None),
                    }
                }
            },
        }
    }

    /// Returns (memory_count, llm_view_count) across all documents in the
    /// database, including expired ones.
    pub fn get_document_counts(&self) -> anyhow::Result<(i64, i64)> {
        let memory_count = self.count_documents_by_schema(SCHEMA_NAME)? as i64;
        let llm_view_count = self.count_documents_by_schema(LLM_VIEW_SCHEMA_NAME)? as i64;
        Ok((memory_count, llm_view_count))
    }

    fn count_documents_by_schema(&self, schema_name: &str) -> anyhow::Result<usize> {
        self.ensure_healthy()?;
        let mut count: usize = 0;
        let mut page_token = PageToken::Start;
        loop {
            let search_spec = icing::SearchSpecProto {
                query: Some(format!("hasProperty(\"{}\")", BLOB_ID_NAME)),
                enabled_features: vec![
                    icing::HAS_PROPERTY_FUNCTION_FEATURE.to_string(),
                    icing::LIST_FILTER_QUERY_LANGUAGE_FEATURE.to_string(),
                ],
                term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
                schema_type_filters: vec![schema_name.to_string()],
                ..Default::default()
            };
            // Use an empty projection — we only need the count, not the data.
            let result_spec = icing::ResultSpecProto {
                num_per_page: Some(1000),
                num_to_score: Some(i32::MAX),
                type_property_masks: vec![icing::TypePropertyMask {
                    schema_type: Some(schema_name.to_string()),
                    paths: vec![],
                }],
                ..Default::default()
            };
            let search_result: icing::SearchResultProto = match page_token {
                PageToken::Start => self.icing_search_engine.search(
                    &search_spec,
                    &icing::get_default_scoring_spec(),
                    &result_spec,
                )?,
                PageToken::Token(token) => self.icing_search_engine.get_next_page(token)?,
                PageToken::Invalid => bail!("Invalid page token"),
            };

            let code = search_result
                .status
                .as_ref()
                .context("count_documents_by_schema search returned no status")?
                .code;
            self.check_not_corrupted("count_documents_by_schema", code)?;
            if code != Some(icing::status_proto::Code::Ok.into()) {
                bail!("Icing count failed: {:?}", search_result.status);
            }

            count += search_result.results.len();

            let next_page_token =
                search_result.next_page_token.map(PageToken::from).unwrap_or(PageToken::Start);
            if next_page_token == PageToken::Start {
                break;
            }
            page_token = next_page_token;
        }
        Ok(count)
    }

    pub fn export(&self) -> anyhow::Result<icing::IcingGroundTruthFiles> {
        self.ensure_healthy()?;
        let result_proto =
            self.icing_search_engine.persist_to_disk(icing::persist_type::Code::Full.into());
        let result_proto = icing::PersistToDiskResultProto::decode(result_proto.as_slice())?;
        let code = result_proto
            .status
            .as_ref()
            .context("persist_to_disk returned no status in export")?
            .code;
        self.check_not_corrupted("persist_to_disk", code)?;
        ensure!(code == Some(icing::status_proto::Code::Ok.into()));
        icing::IcingGroundTruthFiles::new(self.config.base_dir.as_str())
    }
}

/// Rejects a search whose query string exceeds [`MAX_QUERY_LEN`].
///
/// Checks the nested join query as well as the top-level one: the embedding
/// sort path builds a separate query inside `join_spec`, and Icing parses that
/// independently, so bounding only the outer query would leave a gap.
fn ensure_query_within_limit(
    spec: &icing::SearchSpecProto,
    origin: QueryOrigin,
) -> anyhow::Result<()> {
    fn check(query: Option<&String>, origin: QueryOrigin) -> anyhow::Result<()> {
        if let Some(query) = query
            && query.len() > MAX_QUERY_LEN
        {
            let msg =
                format!("query is {} bytes, exceeding the maximum of {MAX_QUERY_LEN}", query.len());
            if origin == QueryOrigin::User {
                return Err(invalid_search_query(msg));
            }
            bail!("{msg}");
        }
        Ok(())
    }

    check(spec.query.as_ref(), origin)?;
    let nested = spec
        .join_spec
        .as_ref()
        .and_then(|join| join.nested_spec.as_ref())
        .and_then(|nested| nested.search_spec.as_ref());
    check(nested.and_then(|nested| nested.query.as_ref()), origin)
}

/// Escapes a value for use inside a quoted Icing query string.
///
/// Inside a string literal Icing's lexer treats `\` as an escape character:
/// it consumes the following character whatever it is, so an unescaped `"` in
/// the value would close the literal early and the remainder would be parsed
/// as query syntax. See `Lexer::ConsumeStringLiteral` in
/// `icing/query/advanced_query_parser/lexer.cc`.
///
/// Both `\` and `"` therefore have to be escaped, and `\` must be escaped
/// **first** — otherwise the backslash this function inserts in front of a `"`
/// would itself get escaped, re-opening the same hole. Escaping only `"`
/// leaves a value such as `foo\"bar` producing a syntax error, and makes any
/// value containing a `\` fail to match.
fn escape_query_value(value: &str) -> String {
    value.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Builds an exact-equality clause for an indexed string property.
///
/// Every indexed string property is tokenized `Verbatim` — indexed as-is,
/// skipping Icing's normalizer — so the query value is always quoted and
/// escaped, which leaves it inert: it cannot terminate its string literal and
/// be parsed as query syntax.
///
/// This relies on `set_data_type_string` in
/// [`IcingMetaDatabase::create_schema`] passing `Verbatim` for every property
/// queried through here. A property indexed some other way does not raise an
/// error, it just stops matching, because the two sides normalize differently.
/// That is what broke `GetMemoryByName` for the 31-byte name
/// `auris.explicit_deletion_tracker` in <https://b/543257785>.
///
/// Searches built from these clauses must also list `VERBATIM_SEARCH` in their
/// `enabled_features`; use [`query_features`].
fn build_property_equals_clause(property_name: &str, property_val: &str) -> String {
    format!("({}:\"{}\")", property_name, escape_query_value(property_val))
}

/// The `enabled_features` required by queries built with
/// [`build_property_equals_clause`] and [`build_non_expired_clause`].
///
/// `VERBATIM_SEARCH` is required: it is what stops Icing normalizing the
/// quoted query term, so that it can match an index term written as-is.
fn query_features() -> Vec<String> {
    vec![
        "NUMERIC_SEARCH".to_string(),
        "VERBATIM_SEARCH".to_string(),
        icing::LIST_FILTER_QUERY_LANGUAGE_FEATURE.to_string(),
        icing::HAS_PROPERTY_FUNCTION_FEATURE.to_string(),
    ]
}

/// Builds a clause matching documents that have not expired.
///
/// A document counts as live if its expiration timestamp is in the future, or
/// if it has no expiration timestamp at all. The second half cannot be
/// expressed with an `ExpirationTimestampFilter`, which is why this is applied
/// as an implicit predicate rather than being left to callers.
///
/// Both `Memory` and `LlmView` declare `expirationTimestamp`, so this clause is
/// valid whichever schema types a search is restricted to.
fn build_non_expired_clause() -> String {
    let now_ts = timestamp_to_i64(&system_time_to_timestamp(SystemTime::now()));
    format!(
        "(({} > {}) OR (NOT hasProperty(\"{}\")))",
        EXPIRATION_TIMESTAMP_NAME, now_ts, EXPIRATION_TIMESTAMP_NAME
    )
}

/// Restricts `spec` to documents that have not expired, preserving whatever
/// query it already carries.
///
/// Applied to every search so that expired-but-not-yet-swept documents are
/// never returned. `clean_expired_memories()` only runs at key sync, so
/// without this a memory that expires mid-session stays visible.
fn restrict_to_non_expired(spec: &mut icing::SearchSpecProto) {
    let non_expired = build_non_expired_clause();
    spec.query = Some(match spec.query.take() {
        Some(query) if !query.is_empty() => format!("({query}) AND {non_expired}"),
        // An empty query matches everything, so the predicate stands alone.
        _ => non_expired,
    });
    for feature in query_features() {
        if !spec.enabled_features.contains(&feature) {
            spec.enabled_features.push(feature);
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum PageToken {
    Start,
    Token(u64),
    Invalid,
}

impl TryFrom<String> for PageToken {
    type Error = anyhow::Error;
    fn try_from(s: String) -> anyhow::Result<Self> {
        if s.is_empty() {
            Ok(PageToken::Start)
        } else {
            match s.parse::<u64>() {
                Ok(token) => Ok(PageToken::Token(token)),
                Err(_) => Ok(PageToken::Invalid),
            }
        }
    }
}

impl From<PageToken> for String {
    fn from(token: PageToken) -> Self {
        match token {
            PageToken::Start => "".to_string(),
            PageToken::Token(t) => t.to_string(),
            PageToken::Invalid => "".to_string(),
        }
    }
}

impl From<u64> for PageToken {
    fn from(token: u64) -> Self {
        PageToken::Token(token)
    }
}

#[cfg(test)]
mod tests {
    use googletest::prelude::*;
    use sealed_memory_rust_proto::oak::private_memory::{LlmViews, MemorySource, TextViews};

    use super::*;

    // =========================================================================
    // Test helpers
    // =========================================================================

    fn tempdir() -> IcingTempDir {
        IcingTempDir::new("icing-test-")
    }

    fn test_config() -> IcingDatabaseConfig {
        IcingDatabaseConfig { base_dir: tempdir(), enable_int8_embedding: false }
    }

    /// Creates a single `LlmView` with a "test_model" embedding.
    fn llm_view(id: &str, values: &[f32]) -> LlmView {
        LlmView {
            id: id.to_string(),
            embedding: Some(Embedding {
                model_signature: "test_model".to_string(),
                values: values.to_vec(),
            }),
            ..Default::default()
        }
    }

    /// Creates a tagged memory with a single embedding view.
    fn mem_with_view(id: &str, tags: &[&str], view_id: &str, values: &[f32]) -> Memory {
        Memory {
            id: id.into(),
            tags: tags.iter().map(|t| t.to_string()).collect(),
            views: Some(LlmViews { llm_views: vec![llm_view(view_id, values)] }),
            ..Default::default()
        }
    }

    /// Creates a tagged memory with multiple views.
    fn mem_with_views(id: &str, tags: &[&str], views: Vec<LlmView>) -> Memory {
        Memory {
            id: id.into(),
            tags: tags.iter().map(|t| t.to_string()).collect(),
            views: Some(LlmViews { llm_views: views }),
            ..Default::default()
        }
    }

    fn text_view(id: &str, view_type: &str, text: &[&str]) -> TextView {
        TextView {
            id: id.to_string(),
            view_type: view_type.to_string(),
            text: text.iter().map(|s| s.to_string()).collect(),
        }
    }

    fn mem_with_text_view(id: &str, source_id: &str, text: &[&str]) -> Memory {
        Memory {
            id: id.into(),
            source: Some(MemorySource { source_id: source_id.to_string() }),
            text_views: Some(TextViews {
                text_views: vec![text_view(&format!("{id}_view"), "", text)],
            }),
            ..Default::default()
        }
    }

    /// Initializing Icing records its initialization stats. A fresh directory
    /// initializes successfully.
    #[gtest]
    fn icing_initialization_records_init_stats_test() -> anyhow::Result<()> {
        let harness = metrics_testing::TestMetrics::new(metrics::Metrics::new);
        let dir = tempdir();

        IcingMetaDatabase::initialize_icing_database_with_metrics(dir.as_str(), &harness.metrics)?;

        let snapshot = harness.collect();
        expect_that!(
            snapshot.counter_points("icing_init_status"),
            eq(&std::collections::BTreeMap::from([(
                metrics_testing::attrs(&[("status_code", "OK")]),
                1
            )]))
        );
        expect_that!(snapshot.histogram("icing_init_latency_ms", &[]).count, eq(1));
        Ok(())
    }

    /// Importing a database records `db_init_latency` under the encoded blob's
    /// size bucket and records the icing initialization stats in the given
    /// metrics.
    #[gtest]
    fn import_with_metrics_records_init_stats_test() -> anyhow::Result<()> {
        let base = IcingMetaDatabase::new(test_config())?;
        let base_exported = base.export()?.encode_to_vec();
        let harness = metrics_testing::TestMetrics::new(metrics::Metrics::new);

        IcingMetaDatabase::import_with_metrics(
            base_exported.as_slice(),
            test_config(),
            &harness.metrics,
        )?;

        let snapshot = harness.collect();
        let bucket = metrics::bucket_db_size(base_exported.len());
        expect_that!(
            snapshot.histogram("db_init_latency", &[("db_size_bucket", bucket)]).count,
            eq(1)
        );
        expect_that!(snapshot.histogram_points("db_init_latency").len(), eq(2));
        expect_that!(snapshot.counter("icing_init_status", &[("status_code", "OK")]), eq(1));
        Ok(())
    }

    /// Creating a database records `db_init_latency` under the initial
    /// database's size bucket and records the icing initialization stats in the
    /// given metrics.
    #[gtest]
    fn new_with_metrics_records_init_stats_test() -> anyhow::Result<()> {
        let harness = metrics_testing::TestMetrics::new(metrics::Metrics::new);

        let db = IcingMetaDatabase::new_with_metrics(test_config(), &harness.metrics)?;

        let snapshot = harness.collect();
        let initial_size = db.export()?.encoded_len();
        let bucket = metrics::bucket_db_size(initial_size);
        expect_that!(
            snapshot.histogram("db_init_latency", &[("db_size_bucket", bucket)]).count,
            eq(1)
        );
        expect_that!(snapshot.histogram_points("db_init_latency").len(), eq(2));
        expect_that!(snapshot.counter("icing_init_status", &[("status_code", "OK")]), eq(1));
        Ok(())
    }

    /// Deleting a memory must remove *all* of its views, including when there
    /// are more of them than fit in a single Icing result page. A single-page
    /// view lookup silently orphans the remainder.
    #[gtest]
    fn icing_delete_memory_removes_views_beyond_one_page_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        // One more than the 1000-row page the view lookup used to request.
        let view_count = 1001;
        let views: Vec<LlmView> =
            (0..view_count).map(|i| llm_view(&format!("view_{i}"), &[1.0, 0.0, 0.0])).collect();
        db.add_memory(&mem_with_views("mem_many_views", &["tag"], views), "blob_many".into())?;

        expect_that!(db.get_view_ids_by_memory_id("mem_many_views".to_string())?, len(eq(1001)));

        expect_that!(db.delete_memories(&["mem_many_views".to_string()])?, len(eq(0)));
        // No view of the deleted memory may survive.
        expect_that!(db.get_view_ids_by_memory_id("mem_many_views".to_string())?, len(eq(0)));
        Ok(())
    }

    #[gtest]
    fn icing_delete_memory_removes_text_views_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let mem = mem_with_text_view("mem_tv_1", "src_test", &["apple pie"]);
        db.add_memory(&mem, "blob_tv_1".into())?;

        expect_that!(db.get_view_ids_by_memory_id("mem_tv_1".to_string())?, len(eq(1)));

        expect_that!(db.delete_memories(&["mem_tv_1".to_string()])?, len(eq(0)));
        expect_that!(db.get_view_ids_by_memory_id("mem_tv_1".to_string())?, is_empty());
        Ok(())
    }

    #[gtest]
    fn pending_text_view_metadata_requires_source_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let mem = Memory {
            id: "mem_no_source".into(),
            source: None,
            text_views: Some(TextViews { text_views: vec![text_view("tv_1", "", &["hello"])] }),
            ..Default::default()
        };
        let result = db.add_memory(&mem, "blob_no_src".into());
        expect_that!(result, err(anything()));
        Ok(())
    }

    #[gtest]
    fn calculate_memory_icing_size_includes_text_views_test() -> anyhow::Result<()> {
        let mem_plain = Memory {
            id: "mem_size_test".into(),
            source: Some(MemorySource { source_id: "src_test".into() }),
            ..Default::default()
        };
        let size_plain = calculate_memory_icing_size(&mem_plain)?;

        let mem_with_tv = Memory {
            id: "mem_size_test".into(),
            source: Some(MemorySource { source_id: "src_test".into() }),
            text_views: Some(TextViews {
                text_views: vec![text_view(
                    "tv_1",
                    "article",
                    &["quick brown fox jumps over the lazy dog"],
                )],
            }),
            ..Default::default()
        };
        let size_with_tv = calculate_memory_icing_size(&mem_with_tv)?;

        expect_that!(size_with_tv, gt(size_plain));
        Ok(())
    }

    fn add_test_memory(db: &mut IcingMetaDatabase, suffix: &str) -> (MemoryId, BlobId) {
        let memory_id = format!("memory_id_{suffix}");
        let blob_id = format!("blob_id_{suffix}");
        db.add_memory(
            &Memory { id: memory_id.clone(), tags: vec!["tag".to_string()], ..Default::default() },
            blob_id.clone(),
        )
        .expect("failed to add memory");
        (memory_id, blob_id)
    }

    fn ts(seconds: i64) -> prost_types::Timestamp {
        prost_types::Timestamp { seconds, nanos: 0 }
    }

    // =========================================================================
    // Tests
    // =========================================================================

    #[gtest]
    fn basic_icing_search_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        let blob_id = 12345.to_string();
        db.add_memory(
            &Memory { id: "Thisisanid".into(), tags: vec!["the_tag".into()], ..Default::default() },
            blob_id.clone(),
        )?;
        let blob_id2 = 12346.to_string();
        db.add_memory(
            &Memory {
                id: "Thisisanid2".into(),
                tags: vec!["the_tag".into()],
                ..Default::default()
            },
            blob_id2.clone(),
        )?;

        let (result, _) = db.get_memories_by_tag("the_tag", 10, PageToken::Start)?;
        assert_that!(result, unordered_elements_are![eq(&blob_id), eq(&blob_id2)]);
        Ok(())
    }

    #[gtest]
    fn icing_import_export_test() -> anyhow::Result<()> {
        let config = test_config();
        let base_dir_string = config.base_dir.as_str().to_string();
        let mut db = IcingMetaDatabase::new(config)?;

        let memory_id1 = "memory_id_export_1".to_string();
        let blob_id1 = 654321.to_string();
        db.add_memory(
            &Memory {
                id: memory_id1.clone(),
                tags: vec!["export_tag".into()],
                ..Default::default()
            },
            blob_id1.clone(),
        )?;

        let exported_data = db.export()?.encode_to_vec();
        drop(db);
        expect_false!(std::path::Path::new(base_dir_string.as_str()).exists());

        let imported_db = IcingMetaDatabase::import(exported_data.as_slice(), test_config())
            .expect("failed to import");

        expect_that!(
            imported_db.get_blob_id_by_memory_id(memory_id1)?,
            eq(&Some(blob_id1.clone()))
        );
        let (result, _) = imported_db.get_memories_by_tag("export_tag", 10, PageToken::Start)?;
        assert_that!(result, unordered_elements_are![eq(&blob_id1)]);
        Ok(())
    }

    /// Imports a golden icing export snapshot that was generated with a
    /// *previous* schema version and verifies that the current code can still
    /// read, search, and extend the data. If someone changes the schema in a
    /// way that breaks backward compatibility, this test will fail.
    ///
    /// To regenerate the golden file after an intentional schema change:
    /// ```
    /// bazel run //database/tools:generate_golden_export -- \
    ///     $(pwd)/database/testdata/golden_icing_export.pb
    /// ```
    #[gtest]
    fn import_golden_snapshot_preserves_data() -> anyhow::Result<()> {
        let r = runfiles::Runfiles::create().expect("failed to init runfiles");
        let golden_path =
            runfiles::rlocation!(r, "oak_private_memory/database/testdata/golden_icing_export.pb")
                .expect("missing golden export snapshot");
        let golden_bytes =
            std::fs::read(&golden_path).expect("failed to read golden export snapshot");

        let mut imported_db = IcingMetaDatabase::import(golden_bytes.as_slice(), test_config())?;

        // 1. Plain memory metadata is intact.
        assert_eq!(
            imported_db.get_blob_id_by_memory_id("golden_plain".into())?,
            Some("golden_blob_plain".to_string()),
        );

        // 2. Named memory is findable by name.
        assert_eq!(
            imported_db.get_memory_by_name("my_golden_memory")?,
            Some("golden_blob_named".to_string()),
        );

        // 3. Tag search works (requires metadata schema indexing).
        let (tag_results, _) =
            imported_db.get_memories_by_tag("golden_tag", 10, PageToken::Start)?;
        assert_that!(
            tag_results,
            unordered_elements_are![
                eq(&"golden_blob_plain".to_string()),
                eq(&"golden_blob_named".to_string()),
                eq(&"golden_blob_view".to_string())
            ]
        );

        // 5. Writing new memories after import succeeds (schema must be set).
        let new_mem = mem_with_view("new_mem", &["new_tag"], "v_new", &[0.0, 1.0, 0.0]);
        imported_db.add_memory(&new_mem, "new_blob".into())?;
        let (new_results, _) = imported_db.get_memories_by_tag("new_tag", 10, PageToken::Start)?;
        assert_that!(new_results, unordered_elements_are![eq(&"new_blob".to_string())]);

        Ok(())
    }

    #[gtest]
    fn icing_get_blob_id_by_memory_id_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        let (mid1, bid1) = ("memory_id_1".to_string(), 54321.to_string());
        db.add_memory(
            &Memory { id: mid1.clone(), tags: vec!["tag1".into()], ..Default::default() },
            bid1.clone(),
        )?;

        let (mid2, bid2) = ("memory_id_2".to_string(), 54322.to_string());
        db.add_memory(
            &Memory { id: mid2.clone(), tags: vec!["tag2".into()], ..Default::default() },
            bid2.clone(),
        )?;

        expect_that!(db.get_blob_id_by_memory_id(mid1)?, eq(&Some(bid1)));
        expect_that!(db.get_blob_id_by_memory_id(mid2)?, eq(&Some(bid2)));
        expect_that!(db.get_blob_id_by_memory_id("non_existent_id".into())?, eq(&None));
        Ok(())
    }

    #[gtest]
    fn get_all_memory_ids_finds_memory_without_timestamp() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        let bid = 98765.to_string();
        // Create memory without created_timestamp
        db.add_memory(
            &Memory { id: "no_ts".into(), tags: vec!["tag".into()], ..Default::default() },
            bid.clone(),
        )?;

        let memory_ids = db.get_all_memory_ids()?;
        assert_that!(memory_ids, elements_are![eq("no_ts")]);

        Ok(())
    }

    /// `get_all_memory_ids` backs `reset_memory`, so if it stops early the
    /// "delete everything" path silently leaves memories behind.
    #[gtest]
    fn get_all_memory_ids_returns_more_than_one_page() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        // More than the 1000-row page the scan requests.
        let memory_count = 1500;
        for i in 0..memory_count {
            db.add_memory(
                &Memory { id: format!("id_{i}"), ..Default::default() },
                format!("blob_{i}"),
            )?;
        }

        expect_that!(db.get_all_memory_ids()?, len(eq(memory_count)));
        Ok(())
    }

    #[gtest]
    fn icing_import_with_changes_test_add_memory() -> anyhow::Result<()> {
        // Original base db.
        let mut db1 = IcingMetaDatabase::new(test_config())?;
        let (_mid_a, bid_a) = add_test_memory(&mut db1, "A");
        let (_mid_b, bid_b) = add_test_memory(&mut db1, "B");

        // Now "write it back"
        let db1_exported = db1.export().expect("Failed to export db 1").encode_to_vec();

        // First concurrent changer import and first changer adds E and F
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let (_mid_c, bid_c) = add_test_memory(&mut db2, "C");
        let (_mid_d, bid_d) = add_test_memory(&mut db2, "D");

        // First concurrent changer import and first changer adds G and H
        let mut db3 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let (_mid_e, bid_e) = add_test_memory(&mut db3, "E");
        let (_mid_f, bid_f) = add_test_memory(&mut db3, "F");

        // First concurrent changer is "written back" first.
        let db2_exported = db2.export().expect("Failed to export db 2").encode_to_vec();

        // When db3 writeback detects that it needs a fresher copy, it will
        // import with its own changes.
        let (db3_prime, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db2_exported.as_slice(),
            &db3,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));

        // Should contain all items.
        assert_that!(
            db3_prime.get_memories_by_tag("tag", 10, PageToken::Start),
            ok((
                unordered_elements_are![
                    eq(bid_a.as_str()),
                    eq(bid_b.as_str()),
                    eq(bid_c.as_str()),
                    eq(bid_d.as_str()),
                    eq(bid_e.as_str()),
                    eq(bid_f.as_str()),
                ],
                eq(&PageToken::Start),
            ))
        );

        Ok(())
    }

    /// Adds a memory carrying `name` straight to the metadata layer, bypassing
    /// the handler-level uniqueness check. This is the only way to construct
    /// the corrupt state under test: the public API refuses to create it.
    fn add_named_memory(db: &mut IcingMetaDatabase, id: &str, name: &str) {
        db.add_memory(
            &Memory {
                id: id.to_string(),
                name: name.to_string(),
                tags: vec!["tag".to_string()],
                ..Default::default()
            },
            format!("blob_{id}"),
        )
        .expect("failed to add memory");
    }

    /// A name resolving to several memories has no correct answer, so the point
    /// lookup reports the conflict as a typed error listing every id rather
    /// than picking one. Callers downcast to map it onto a distinct status.
    #[gtest]
    fn icing_get_memory_by_name_reports_duplicates_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        add_named_memory(&mut db, "dup_b", "shared.name");
        add_named_memory(&mut db, "dup_a", "shared.name");
        add_named_memory(&mut db, "solo", "unique.name");

        let err = db.get_memory_metadata_by_name("shared.name").expect_err("expected a conflict");
        let duplicate =
            err.downcast_ref::<DuplicateMemoryName>().expect("expected a DuplicateMemoryName");
        expect_that!(duplicate.name, eq("shared.name"));
        // Sorted, so the message is stable across runs.
        expect_that!(duplicate.ids, eq(&vec!["dup_a".to_string(), "dup_b".to_string()]));
        // The ids have to reach the client, which only sees the message.
        expect_that!(duplicate.to_string(), contains_substring("dup_a"));
        expect_that!(duplicate.to_string(), contains_substring("dup_b"));

        // An unaffected name still resolves.
        expect_that!(
            db.get_memory_metadata_by_name("unique.name")?,
            some((eq("solo"), eq("blob_solo")))
        );
        // As does a name nobody claimed.
        expect_that!(db.get_memory_metadata_by_name("absent.name")?, none());

        Ok(())
    }

    /// The enumerating lookup must return every duplicate, including past the
    /// first page, so the repair paths do not leave stragglers behind.
    #[gtest]
    fn icing_find_memories_by_name_paginates_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        // One more than the internal page size.
        let count = 101;
        for i in 0..count {
            add_named_memory(&mut db, &format!("dup_{i:03}"), "crowded.name");
        }

        let found = db.find_memories_by_name("crowded.name")?;
        expect_that!(found, len(eq(count)));
        // Sorted by id, so the first and last are predictable.
        expect_that!(found.first().map(|(id, _)| id.clone()), some(eq("dup_000")));
        expect_that!(found.last().map(|(id, _)| id.clone()), some(eq("dup_100")));

        Ok(())
    }

    /// Replaying an `AddMemory` onto a base that already contains duplicates of
    /// that name must clear *all* of them. Resolving the name through the point
    /// lookup returns an error in this state; discarding that error skips the
    /// deletion entirely, so the replay adds a further duplicate and every
    /// rebase makes the violation worse.
    #[gtest]
    fn icing_import_with_changes_clears_duplicate_names_test() -> anyhow::Result<()> {
        // A base that is already corrupt: two memories share a name.
        let mut base = IcingMetaDatabase::new(test_config())?;
        add_named_memory(&mut base, "old_a", "shared.name");
        add_named_memory(&mut base, "old_b", "shared.name");
        let base_exported = base.export().expect("failed to export base").encode_to_vec();

        // A concurrent session re-adds the same name.
        let mut changes = IcingMetaDatabase::import(base_exported.as_slice(), test_config())?;
        add_named_memory(&mut changes, "fresh", "shared.name");

        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_exported.as_slice(),
            &changes,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));

        // Only the replayed memory survives; the stale duplicates are gone and
        // the name resolves again.
        let found = rebased.find_memories_by_name("shared.name")?;
        expect_that!(found, len(eq(1)));
        expect_that!(
            rebased.get_memory_metadata_by_name("shared.name")?,
            some((eq("fresh"), eq("blob_fresh")))
        );
        expect_that!(rebased.get_blob_id_by_memory_id("old_a".to_string())?, none());
        expect_that!(rebased.get_blob_id_by_memory_id("old_b".to_string())?, none());

        Ok(())
    }

    #[gtest]
    fn icing_import_with_changes_test_add_and_delete_memory() -> anyhow::Result<()> {
        // Original base db.
        let mut db1 = IcingMetaDatabase::new(test_config())?;
        let (_mid_a, bid_a) = add_test_memory(&mut db1, "A");
        let (mid_b, _mid_b) = add_test_memory(&mut db1, "B");
        let (mid_c, _bid_c) = add_test_memory(&mut db1, "C");
        let (_mid_d, bid_d) = add_test_memory(&mut db1, "D");

        // Now "write it back"
        let db1_exported = db1.export().expect("Failed to export db 1").encode_to_vec();

        // First concurrent changer import and first changer removes B, adds E
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        db2.delete_memories(std::slice::from_ref(&mid_b))?;
        let (_mid_e, bid_e) = add_test_memory(&mut db2, "E");

        // Second concurrent changer import and first changer removes B and C,
        // add F The remove will be redundant, but should not cause error or
        // failures.
        let mut db3 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        db3.delete_memories(&[mid_b.clone(), mid_c.clone()])?;
        let (_mid_f, bid_f) = add_test_memory(&mut db3, "F");

        // First concurrent changer is "written back" first.
        let db2_exported = db2.export().expect("Failed to export db 2").encode_to_vec();

        // When db3 writeback detects that it needs a fresher copy, it will
        // import with its own changes.
        let (db3_prime, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db2_exported.as_slice(),
            &db3,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));

        assert_that!(
            db3_prime.get_memories_by_tag("tag", 10, PageToken::Start),
            ok((
                unordered_elements_are![
                    eq(bid_a.as_str()),
                    // B and C were deleted.
                    eq(bid_d.as_str()),
                    eq(bid_e.as_str()),
                    eq(bid_f.as_str())
                ],
                eq(&PageToken::Start),
            ))
        );

        Ok(())
    }

    #[gtest]
    fn icing_import_with_changes_test_add_memory_with_views() -> anyhow::Result<()> {
        // Original base db.
        let mut db1 = IcingMetaDatabase::new(test_config())?;
        let (_mid_a, bid_a) = add_test_memory(&mut db1, "A");

        // Now "write it back"
        let db1_exported = db1.export().expect("Failed to export db 1").encode_to_vec();

        // First concurrent changer adds B
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let (_mid_b, bid_b) = add_test_memory(&mut db2, "B");
        let db2_exported = db2.export().expect("Failed to export db 2").encode_to_vec();

        // Second concurrent changer adds C with a view
        let mut db3 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let bid_c = 99999.to_string();
        db3.add_memory(&mem_with_view("C", &["tag"], "view_c", &[1.0, 0.0, 0.0]), bid_c.clone())?;

        // Rebase db3 on top of db2
        let (db3_prime, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db2_exported.as_slice(),
            &db3,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));

        // Should contain all items.
        assert_that!(
            db3_prime.get_memories_by_tag("tag", 10, PageToken::Start),
            ok((
                unordered_elements_are![eq(bid_a.as_str()), eq(bid_b.as_str()), eq(bid_c.as_str()),],
                eq(&PageToken::Start),
            ))
        );

        Ok(())
    }

    #[gtest]
    fn icing_import_with_changes_test_name_uniqueness() -> anyhow::Result<()> {
        // Original base db.
        let db1 = IcingMetaDatabase::new(test_config())?;

        // Now "write it back"
        let db1_exported = db1.export().expect("Failed to export db 1").encode_to_vec();

        // First concurrent changer adds memory with name "shared_name"
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let mem_a = Memory {
            id: "A".to_string(),
            tags: vec!["tag".to_string()],
            name: "shared_name".to_string(),
            ..Default::default()
        };
        let bid_a = "blob_a".to_string();
        db2.add_memory(&mem_a, bid_a.clone())?;
        let db2_exported = db2.export().expect("Failed to export db 2").encode_to_vec();

        // Second concurrent changer also adds memory with name "shared_name"
        // but different ID
        let mut db3 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let mem_b = Memory {
            id: "B".to_string(),
            tags: vec!["tag".to_string()],
            name: "shared_name".to_string(),
            ..Default::default()
        };
        let bid_b = "blob_b".to_string();
        db3.add_memory(&mem_b, bid_b.clone())?;

        // Rebase db3 on top of db2
        let (db3_prime, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db2_exported.as_slice(),
            &db3,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));

        // The memory from db3 (bid_b) should have overwritten the one from db2
        // (bid_a) So only bid_b should be present for the tag.
        assert_that!(
            db3_prime.get_memories_by_tag("tag", 10, PageToken::Start),
            ok((elements_are![eq(bid_b.as_str())], eq(&PageToken::Start),))
        );

        Ok(())
    }

    #[gtest]
    fn icing_import_with_changes_test_reset() -> anyhow::Result<()> {
        // Original base db.
        let mut db1 = IcingMetaDatabase::new(test_config())?;
        let (_mid_a, _bid_a) = add_test_memory(&mut db1, "A");
        let (mid_b, _bid_b) = add_test_memory(&mut db1, "B");
        let (_mid_c, _bid_c) = add_test_memory(&mut db1, "C");

        // Now "write it back"
        let db1_exported = db1.export().expect("Failed to export db 1").encode_to_vec();

        // First concurrent changer import and first changer removes B, adds E
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        db2.delete_memories(std::slice::from_ref(&mid_b))?;
        let (_mid_e, _bid_e) = add_test_memory(&mut db2, "E");

        // First concurrent changer is "written back" first.
        let db2_exported = db2.export().expect("Failed to export db 2").encode_to_vec();

        // Second concurrent changer import and reset.
        let mut db3 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let _ = db3.reset();

        // When db3 writeback detects that it needs a fresher copy, it will
        // import with its own changes.
        let (db3_prime, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db2_exported.as_slice(),
            &db3,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));

        assert_that!(
            db3_prime.get_memories_by_tag("tag", 10, PageToken::Start),
            ok((is_empty(), eq(&PageToken::Start),))
        );
        Ok(())
    }

    #[gtest]
    fn icing_delete_memory_also_deletes_views_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let mid = "memory_id".to_string();
        let views = vec![llm_view("view1", &[1.0, 0.0, 0.0]), llm_view("view2", &[0.0, 1.0, 0.0])];
        db.add_memory(&mem_with_views(&mid, &["tag"], views), 12345.to_string())?;

        assert_that!(
            db.get_view_ids_by_memory_id(mid.clone()),
            ok(unordered_elements_are![eq(&"view1"), eq(&"view2")])
        );
        db.delete_memories(std::slice::from_ref(&mid))?;
        assert_that!(db.get_view_ids_by_memory_id(mid), ok(is_empty()));
        Ok(())
    }

    #[gtest]
    fn icing_update_memory_replaces_views_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let mid = "memory_id_to_update".to_string();

        // Add memory with two views.
        let views1 = vec![llm_view("view1", &[1.0, 0.0, 0.0]), llm_view("view2", &[0.0, 1.0, 0.0])];
        db.add_memory(&mem_with_views(&mid, &["tag"], views1), "blob_id_1".into())?;
        assert_that!(
            db.get_view_ids_by_memory_id(mid.clone())?,
            unordered_elements_are![eq(&"view1"), eq(&"view2")]
        );

        // Update: replace views with a single new view.
        db.add_memory(
            &mem_with_view(&mid, &["tag"], "view3", &[0.0, 0.0, 1.0]),
            "blob_id_2".into(),
        )?;
        assert_that!(
            db.get_view_ids_by_memory_id(mid.clone())?,
            unordered_elements_are![eq(&"view3")]
        );

        // Update again: no views.
        db.add_memory(
            &Memory { id: mid.clone(), tags: vec!["tag".into()], ..Default::default() },
            "blob_id_3".into(),
        )?;
        assert_that!(db.get_view_ids_by_memory_id(mid)?, is_empty());

        Ok(())
    }

    #[gtest]
    fn icing_get_memory_by_id_with_expiration_timestamp_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        let memory_id = "expired_memory_id".to_string();
        let blob_id = "expired_blob_id".to_string();
        let past_time = SystemTime::now() - std::time::Duration::from_secs(3600);

        let memory = Memory {
            id: memory_id.clone(),
            tags: vec!["expired".into()],
            expiration_timestamp: Some(system_time_to_timestamp(past_time)),
            ..Default::default()
        };
        db.add_memory(&memory, blob_id.clone())?;

        // Verify the memory is stored (bypassing expiration filter).
        let search_spec = icing::SearchSpecProto {
            query: Some(memory_id.to_string()),
            term_match_type: Some(icing::term_match_type::Code::ExactOnly.into()),
            schema_type_filters: vec![SCHEMA_NAME.to_string()],
            type_property_filters: vec![IcingMetaDatabase::create_search_filter(
                SCHEMA_NAME,
                MEMORY_ID_NAME,
            )],
            ..Default::default()
        };
        let result_spec = icing::ResultSpecProto {
            num_per_page: Some(1),
            type_property_masks: vec![IcingMetaDatabase::create_blob_id_projection(SCHEMA_NAME)],
            ..Default::default()
        };
        let raw_result = db.icing_search_engine.search(
            &search_spec,
            &icing::get_default_scoring_spec(),
            &result_spec,
        );
        assert_that!(raw_result.as_ref().unwrap().results, len(eq(1)));
        assert_that!(
            IcingMetaDatabase::extract_blob_id_from_doc(&raw_result.unwrap().results[0]),
            eq(&Some(blob_id.clone()))
        );

        // Public API should NOT find it (expired).
        expect_that!(db.get_blob_id_by_memory_id(memory_id)?, eq(&None));

        Ok(())
    }

    #[gtest]
    fn icing_get_memory_by_name_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        db.add_memory(
            &Memory { id: "memory_id".into(), name: "memory_name".into(), ..Default::default() },
            "blob_id".into(),
        )?;

        expect_that!(db.get_memory_by_name("memory_name")?, eq(&Some("blob_id".to_string())));
        expect_that!(db.get_memory_by_name("memory_name_wrong")?, eq(&None));
        Ok(())
    }

    #[gtest]
    fn escape_query_value_escapes_quotes_and_backslashes_test() {
        expect_that!(escape_query_value("plain"), eq("plain"));
        expect_that!(escape_query_value(r#"say "hi""#), eq(r#"say \"hi\""#));
        expect_that!(escape_query_value(r"back\slash"), eq(r"back\\slash"));
        // The backslash must be escaped before the quote, otherwise the
        // backslash inserted in front of the quote would itself be escaped.
        expect_that!(escape_query_value(r#"\""#), eq(r#"\\\""#));
    }

    /// Regression test for b/543257785: memory names that the plain tokenizer
    /// splits or truncates (names longer than Icing's default 30-byte
    /// `max_token_length`, or names containing separators such as spaces) were
    /// silently not found, because the `name` property is indexed with the
    /// `Verbatim` tokenizer but the lookup query did not quote the value nor
    /// enable `VERBATIM_SEARCH`.
    #[gtest]
    fn icing_get_memory_by_name_non_tokenizable_names_test() -> anyhow::Result<()> {
        let names = [
            // 31 bytes: one over Icing's default `max_token_length` of 30.
            "auris.explicit_deletion_tracker".to_string(),
            "a".repeat(31),
            "auris-explicit-deletion-tracker".to_string(),
            "name with spaces".to_string(),
        ];

        for name in &names {
            let mut db = IcingMetaDatabase::new(test_config())?;
            db.add_memory(
                &Memory { id: "id1".into(), name: name.clone(), ..Default::default() },
                "blob1".into(),
            )?;

            expect_that!(
                db.get_memory_by_name(name)?,
                eq(&Some("blob1".to_string())),
                "name: {name}"
            );

            // The name must also survive an export/import round trip, which is
            // what happens between two requests hitting different sessions.
            let exported = db.export()?.encode_to_vec();
            drop(db);
            let imported = IcingMetaDatabase::import(exported.as_slice(), test_config())?;
            expect_that!(
                imported.get_memory_by_name(name)?,
                eq(&Some("blob1".to_string())),
                "name after import: {name}"
            );
        }

        // Two distinct names sharing their first 30 bytes must not collide.
        let mut db = IcingMetaDatabase::new(test_config())?;
        let long_a = format!("{}_aaa", "x".repeat(28));
        let long_b = format!("{}_bbb", "x".repeat(28));
        db.add_memory(
            &Memory { id: "ida".into(), name: long_a.clone(), ..Default::default() },
            "bloba".into(),
        )?;
        db.add_memory(
            &Memory { id: "idb".into(), name: long_b.clone(), ..Default::default() },
            "blobb".into(),
        )?;
        expect_that!(db.get_memory_by_name(&long_a)?, eq(&Some("bloba".to_string())));
        expect_that!(db.get_memory_by_name(&long_b)?, eq(&Some("blobb".to_string())));

        Ok(())
    }

    /// `memoryId` is `Verbatim`-tokenized, so an id is indexed exactly as the
    /// client supplied it and is never put through Icing's normalizer. That
    /// makes ids immune to term truncation: under a `Plain` tokenizer, two ids
    /// sharing a prefix longer than `max_token_length` collapse to the same
    /// index term and a lookup for one silently resolves to the other. The two
    /// ids below share a prefix well past `MAX_TOKEN_LENGTH`.
    #[gtest]
    fn icing_get_blob_id_by_colliding_memory_id_prefix_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        // Longer than `MAX_TOKEN_LENGTH` (4096) in `src/icing/lib.rs`, so a
        // normalizer would truncate both ids to the same term. Dots and
        // underscores do not split a token, so this stays a single term.
        let shared_prefix = "memory.id.common.prefix.padding".repeat(200);
        assert!(shared_prefix.len() > 4096);
        let id_a = format!("{shared_prefix}_a");
        let id_b = format!("{shared_prefix}_b");

        db.add_memory(
            &mem_with_view(&id_a, &["tag"], "view_a", &[1.0, 0.0, 0.0]),
            "blob_a".into(),
        )?;
        db.add_memory(
            &mem_with_view(&id_b, &["tag"], "view_b", &[0.0, 1.0, 0.0]),
            "blob_b".into(),
        )?;

        expect_that!(db.get_blob_id_by_memory_id(id_a.clone())?, eq(&Some("blob_a".to_string())));
        expect_that!(db.get_blob_id_by_memory_id(id_b.clone())?, eq(&Some("blob_b".to_string())));

        // Deleting one resolves its views by memoryId and must not take the
        // other with it.
        expect_that!(db.delete_memories(std::slice::from_ref(&id_a))?, len(eq(0)));
        expect_that!(db.get_blob_id_by_memory_id(id_a)?, eq(&None));
        expect_that!(db.get_blob_id_by_memory_id(id_b)?, eq(&Some("blob_b".to_string())));
        Ok(())
    }

    /// The other half of the `Verbatim` guarantee: the normalizer also
    /// lower-cases and splits on separators, so under a `Plain` tokenizer two
    /// ids differing only in case map to the same index term. Clients pick
    /// their own ids and are entitled to treat them as opaque byte strings,
    /// so `Alpha-Memory-Id` and `alpha-memory-id` must stay distinct across
    /// the point lookup, the `LlmView` lookup used by deletion, and the v2
    /// `IdFilter` search that both are built on.
    #[gtest]
    fn icing_memory_ids_are_case_sensitive_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let id_a = "Alpha-Memory-Id".to_string();
        let id_b = "alpha-memory-id".to_string();

        db.add_memory(
            &mem_with_view(&id_a, &["tag"], "View-A", &[1.0, 0.0, 0.0]),
            "blob_a".into(),
        )?;
        db.add_memory(
            &mem_with_view(&id_b, &["tag"], "view-a", &[0.0, 1.0, 0.0]),
            "blob_b".into(),
        )?;

        expect_that!(db.get_blob_id_by_memory_id(id_a.clone())?, eq(&Some("blob_a".to_string())));
        expect_that!(db.get_blob_id_by_memory_id(id_b.clone())?, eq(&Some("blob_b".to_string())));

        // `viewId` is `Verbatim` too, and the views hang off ids that also
        // differ only in case.
        expect_that!(db.get_view_ids_by_memory_id(id_a.clone())?, elements_are![eq("View-A")]);
        expect_that!(db.get_view_ids_by_memory_id(id_b.clone())?, elements_are![eq("view-a")]);

        // Deleting one resolves its views by memoryId and must not take the
        // other's view with it.
        expect_that!(db.delete_memories(std::slice::from_ref(&id_a))?, len(eq(0)));
        expect_that!(db.get_blob_id_by_memory_id(id_a.clone())?, eq(&None));
        expect_that!(db.get_view_ids_by_memory_id(id_a)?, is_empty());
        expect_that!(db.get_blob_id_by_memory_id(id_b.clone())?, eq(&Some("blob_b".to_string())));
        expect_that!(db.get_view_ids_by_memory_id(id_b)?, elements_are![eq("view-a")]);
        Ok(())
    }

    /// `search_memories` applies no name-uniqueness policy, so a `NameFilter`
    /// surfaces *every* memory carrying that name. This is what lets a client
    /// recover from a database that already contains duplicates: the point
    /// lookups treat a name as identifying one memory, but a search returns the
    /// full list of ids so the caller can pick which ones to delete.
    #[gtest]
    fn icing_search_by_name_returns_all_duplicates_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let name = "duplicated.name";

        for suffix in ["a", "b", "c"] {
            db.add_memory(
                &Memory {
                    id: format!("dup_{suffix}"),
                    name: name.to_string(),
                    tags: vec!["tag".to_string()],
                    ..Default::default()
                },
                format!("blob_{suffix}"),
            )?;
        }

        let request = SearchMemoriesRequest {
            filter: Some(SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::NameFilter(StringFilter {
                    value: name.to_string(),
                })),
            }),
            ..Default::default()
        };
        let (results, next_page_token) = db.search_memories(&request)?;

        let mut ids: Vec<MemoryId> =
            results.items.iter().map(|item| item.memory_id.clone()).collect();
        ids.sort();
        expect_that!(ids, eq(&vec!["dup_a".to_string(), "dup_b".to_string(), "dup_c".to_string()]));
        // All hits fit in the default page, so the caller is not silently
        // handed a partial list.
        expect_that!(next_page_token, eq(&PageToken::Start));

        Ok(())
    }

    /// Every read path runs through `search_memories`, which applies an
    /// implicit non-expired predicate, so an expired memory is invisible even
    /// before `clean_expired_memories()` sweeps it at key sync.
    ///
    /// This previously differed per path: the v1 queries filtered on
    /// expiration, while v2 did not.
    #[gtest]
    fn icing_expired_memory_is_hidden_from_all_lookups_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let past = SystemTime::now() - std::time::Duration::from_secs(3600);
        db.add_memory(
            &Memory {
                id: "expired_id".into(),
                name: "expired.memory".into(),
                tags: vec!["expired_tag".into()],
                expiration_timestamp: Some(system_time_to_timestamp(past)),
                ..Default::default()
            },
            "expired_blob".into(),
        )?;

        expect_that!(db.get_memory_by_name("expired.memory")?, eq(&None));
        expect_that!(db.get_blob_id_by_memory_id("expired_id".to_string())?, eq(&None));
        expect_that!(
            db.get_memories_by_tag("expired_tag", 10, PageToken::Start)?.0,
            elements_are![]
        );
        // The catch-all listing must not resurrect it either.
        expect_that!(db.get_memories_by_tag("", 10, PageToken::Start)?.0, elements_are![]);
        Ok(())
    }

    /// A memory with no expiration set at all is not expired. This is the half
    /// of the predicate that an `ExpirationTimestampFilter` cannot express.
    #[gtest]
    fn icing_memory_without_expiration_is_visible_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        db.add_memory(
            &Memory {
                id: "forever_id".into(),
                name: "forever.memory".into(),
                tags: vec!["forever_tag".into()],
                ..Default::default()
            },
            "forever_blob".into(),
        )?;

        expect_that!(
            db.get_memory_by_name("forever.memory")?,
            eq(&Some("forever_blob".to_string()))
        );
        expect_that!(
            db.get_blob_id_by_memory_id("forever_id".to_string())?,
            eq(&Some("forever_blob".to_string()))
        );
        expect_that!(
            db.get_memories_by_tag("forever_tag", 10, PageToken::Start)?.0,
            elements_are![eq("forever_blob")]
        );
        Ok(())
    }

    /// Names are client-supplied, so they can contain the two characters that
    /// are significant inside an Icing string literal: `"` and `\`. Both must
    /// survive a round trip through the quoted verbatim query.
    #[gtest]
    fn icing_get_memory_by_name_with_query_metacharacters_test() -> anyhow::Result<()> {
        let names = [
            r#"say "hi""#.to_string(),
            r"back\slash".to_string(),
            r#"trailing\"#.to_string(),
            r#"quote"and\backslash"#.to_string(),
            "paren(s) AND OR".to_string(),
            "colon:separated".to_string(),
        ];

        for name in &names {
            let mut db = IcingMetaDatabase::new(test_config())?;
            db.add_memory(
                &Memory { id: "id1".into(), name: name.clone(), ..Default::default() },
                "blob1".into(),
            )?;
            expect_that!(
                db.get_memory_by_name(name)?,
                eq(&Some("blob1".to_string())),
                "name: {name:?}"
            );
        }
        Ok(())
    }

    /// A name must never be able to break out of its string literal and act as
    /// query syntax: looking up a crafted name must not resolve to some other
    /// memory.
    #[gtest]
    fn icing_get_memory_by_name_does_not_allow_query_injection_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        db.add_memory(
            &Memory { id: "victim".into(), name: "secret".into(), ..Default::default() },
            "secret_blob".into(),
        )?;

        // The third case defeats escaping that handles `"` but not `\`: the
        // backslash escapes the backslash that was inserted in front of the
        // quote, so the quote closes the literal and the rest becomes syntax.
        for injection in [
            r#"x" OR name:"secret"#,
            r#"" OR name:"secret"#,
            r#"x\" OR name:"secret"#,
            "secret OR x",
        ] {
            expect_that!(db.get_memory_by_name(injection)?, eq(&None), "injection: {injection:?}");
        }
        Ok(())
    }

    /// `viewType` is client-supplied (`LLMView.type` in sealed_memory.proto),
    /// so a crafted value must stay inside its string literal rather than
    /// becoming query syntax. Quoting is only possible because the property is
    /// indexed `Verbatim`.
    #[gtest]
    fn icing_view_type_filter_does_not_allow_query_injection_test() -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        let spec = db.build_embedding_filter_spec(&EmbeddingFilter {
            embedding: Some(Embedding {
                model_signature: "test_model".to_string(),
                values: vec![1.0, 0.0],
            }),
            view_type: r#"x") OR viewType:("y"#.to_string(),
            ..Default::default()
        })?;

        let query = spec.query.context("embedding filter produced no query")?;
        expect_that!(query, contains_substring(r#"(viewType:"x\") OR viewType:(\"y")"#));
        // Quoted terms only match a Verbatim index term when this is enabled.
        expect_that!(spec.enabled_features, contains(eq("VERBATIM_SEARCH")));
        Ok(())
    }

    /// Under the `Plain` tokenizer these three view types collapsed onto
    /// overlapping index terms -- lower-cased and split on `.` -- so a filter
    /// for one matched the others. `Verbatim` makes the match exact.
    #[gtest]
    fn icing_view_type_filter_matches_exactly_test() -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        for view_type in ["summary", "Summary", "chat.summary"] {
            let query = db
                .build_embedding_filter_spec(&EmbeddingFilter {
                    embedding: Some(Embedding {
                        model_signature: "test_model".to_string(),
                        values: vec![1.0, 0.0],
                    }),
                    view_type: view_type.to_string(),
                    ..Default::default()
                })?
                .query
                .context("embedding filter produced no query")?;
            expect_that!(
                query,
                contains_substring(format!(r#"(viewType:"{view_type}")"#).as_str()),
                "view_type: {view_type:?}"
            );
        }
        Ok(())
    }

    /// Filter translation recurses once per nesting level and emits one
    /// parenthesis pair per level for Icing to parse, so an unbounded tree
    /// exhausts the stack twice over. Depth must be capped before either
    /// recursion runs.
    #[gtest]
    fn icing_search_memories_rejects_deeply_nested_filter_test() -> anyhow::Result<()> {
        fn nest(depth: usize) -> SearchMemoriesFilter {
            let mut filter = SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::NameFilter(StringFilter {
                    value: "leaf".to_string(),
                })),
            };
            for _ in 0..depth {
                filter = SearchMemoriesFilter {
                    value: Some(search_memories_filter::Value::NotOperator(Box::new(filter))),
                };
            }
            filter
        }

        let db = IcingMetaDatabase::new(test_config())?;
        let search = |depth: usize| {
            db.search_memories(&SearchMemoriesRequest {
                filter: Some(nest(depth)),
                ..Default::default()
            })
            .map(|_| ())
        };

        expect_that!(search(MAX_FILTER_DEPTH - 1).is_ok(), eq(true));
        let err = search(MAX_FILTER_DEPTH + 1).unwrap_err();
        expect_that!(err.is::<InvalidSearchQuery>(), eq(true));
        Ok(())
    }

    /// Even a filter tree within the depth limit can produce an arbitrarily
    /// long query, because leaf values are client-supplied and unbounded. The
    /// assembled query therefore needs its own cap.
    #[gtest]
    fn icing_search_memories_rejects_oversized_query_test() -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        let request = SearchMemoriesRequest {
            filter: Some(SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::NameFilter(StringFilter {
                    value: "a".repeat(MAX_QUERY_LEN + 1),
                })),
            }),
            ..Default::default()
        };
        let err = db.search_memories(&request).unwrap_err();
        expect_that!(err.is::<InvalidSearchQuery>(), eq(true));
        Ok(())
    }

    /// Queries below `MAX_QUERY_LEN` can still breach Icing's own query-length
    /// or token limits (for example, a large unchunked `or_operator` filter
    /// exceeding Icing's ~23 KB / 2,048-token cap). Icing's `INVALID_ARGUMENT`
    /// status must surface as `InvalidSearchQuery` rather than an untyped
    /// internal failure.
    #[gtest]
    fn icing_search_memories_maps_icing_invalid_argument_to_invalid_search_query()
    -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        let filters = (0..700)
            .map(|i| SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::NameFilter(StringFilter {
                    value: format!("dc.msg_{i:04}"),
                })),
            })
            .collect();
        let request = SearchMemoriesRequest {
            filter: Some(SearchMemoriesFilter {
                value: Some(search_memories_filter::Value::OrOperator(SearchMemoriesFilters {
                    filters,
                })),
            }),
            ..Default::default()
        };
        let err = db.search_memories(&request).unwrap_err();
        assert!(err.is::<InvalidSearchQuery>(), "expected InvalidSearchQuery, got: {err:?}");
        assert!(
            err.to_string().contains("Icing search rejected invalid query"),
            "expected Icing rejection path, got: {err:?}"
        );
        Ok(())
    }

    #[gtest]
    fn icing_search_memories_validation_errors_are_invalid_search_query() -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        let cases = [
            // Invalid page token.
            SearchMemoriesRequest { page_token: "not-a-number".into(), ..Default::default() },
            // Empty composite filter.
            SearchMemoriesRequest {
                filter: Some(SearchMemoriesFilter {
                    value: Some(search_memories_filter::Value::OrOperator(SearchMemoriesFilters {
                        filters: vec![],
                    })),
                }),
                ..Default::default()
            },
            // Missing time filter value.
            SearchMemoriesRequest {
                filter: Some(SearchMemoriesFilter {
                    value: Some(search_memories_filter::Value::CreatedTimestampFilter(
                        TimeFilter::default(),
                    )),
                }),
                ..Default::default()
            },
            // Missing embedding filter value.
            SearchMemoriesRequest {
                filter: Some(SearchMemoriesFilter {
                    value: Some(search_memories_filter::Value::EmbeddingFilter(
                        EmbeddingFilter::default(),
                    )),
                }),
                ..Default::default()
            },
            // Multiple sort fields.
            SearchMemoriesRequest {
                sort: vec![SearchMemoriesSort::default(), SearchMemoriesSort::default()],
                ..Default::default()
            },
            // Empty TextViewSort keywords.
            SearchMemoriesRequest {
                sort: vec![SearchMemoriesSort {
                    sort: Some(search_memories_sort::Sort::TextViewSort(
                        sealed_memory_rust_proto::oak::private_memory::TextViewSort::default(),
                    )),
                }],
                ..Default::default()
            },
        ];
        for request in &cases {
            let err = db.search_memories(request).unwrap_err();
            assert!(
                err.is::<InvalidSearchQuery>(),
                "expected InvalidSearchQuery for {request:?}, got: {err:?}"
            );
        }
        Ok(())
    }

    /// Regression test for b/543257785: the same tokenization problem applies
    /// to tags, which are also indexed with the `Verbatim` tokenizer.
    #[gtest]
    fn icing_get_memories_by_long_tag_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let tag = "auris.some.very_long_tag_name.object1".to_string();
        db.add_memory(
            &Memory { id: "id1".into(), tags: vec![tag.clone()], ..Default::default() },
            "blob1".into(),
        )?;

        let (blob_ids, _) = db.get_memories_by_tag(&tag, 10, PageToken::Start)?;
        expect_that!(blob_ids, unordered_elements_are![eq(&"blob1".to_string())]);
        Ok(())
    }

    #[gtest]
    fn icing_get_memory_by_name_duplicate_error_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        db.add_memory(
            &Memory { id: "memory_id1".into(), name: "memory_name".into(), ..Default::default() },
            "blob_id".into(),
        )?;
        db.add_memory(
            &Memory { id: "memory_id2".into(), name: "memory_name".into(), ..Default::default() },
            "blob_id".into(),
        )?;

        expect_that!(db.get_memory_by_name("memory_name"), err(anything()));
        Ok(())
    }

    #[gtest]
    fn icing_get_memories_by_tag_with_expiration_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let past = SystemTime::now() - std::time::Duration::from_secs(3600);
        let future = SystemTime::now() + std::time::Duration::from_secs(3600);

        // Expired
        let mut m_expired = Memory {
            id: "memory_expired".into(),
            tags: vec!["test_tag".into()],
            ..Default::default()
        };
        m_expired.expiration_timestamp = Some(system_time_to_timestamp(past));
        db.add_memory(&m_expired, "blob_expired".into())?;

        // Future expiration
        let mut m_future = Memory {
            id: "memory_future".into(),
            tags: vec!["test_tag".into()],
            ..Default::default()
        };
        m_future.expiration_timestamp = Some(system_time_to_timestamp(future));
        db.add_memory(&m_future, "blob_future".into())?;

        // No expiration
        db.add_memory(
            &Memory {
                id: "memory_no_expiry".into(),
                tags: vec!["test_tag".into()],
                ..Default::default()
            },
            "blob_no_expiry".into(),
        )?;

        let (results, _) = db.get_memories_by_tag("test_tag", 10, PageToken::Start)?;
        assert_that!(results, unordered_elements_are![eq(&"blob_future"), eq(&"blob_no_expiry")]);
        Ok(())
    }

    /// Verifies delete_memories uses MemoryId (not BlobId) for deletion.
    #[gtest]
    fn delete_memories_uses_correct_id_types_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let mid = "test_memory_id".to_string();
        let bid = "test_blob_id_12345".to_string();
        db.add_memory(
            &Memory { id: mid.clone(), tags: vec!["test_tag".into()], ..Default::default() },
            bid.clone(),
        )?;

        expect_that!(db.get_blob_id_by_memory_id(mid.clone())?, eq(&Some(bid.clone())));
        let (results, _) = db.get_memories_by_tag("test_tag", 10, PageToken::Start)?;
        expect_that!(results, contains(eq(&bid)));

        db.delete_memories(std::slice::from_ref(&mid))?;

        expect_that!(db.get_blob_id_by_memory_id(mid)?, eq(&None));
        let (results, _) = db.get_memories_by_tag("test_tag", 10, PageToken::Start)?;
        expect_that!(results, is_empty());

        Ok(())
    }

    #[gtest]
    fn get_memories_by_tag_sorts_by_created_timestamp_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        for (id, blob, secs) in [
            ("memory_old", "blob_old", 1000),
            ("memory_new", "blob_new", 3000),
            ("memory_mid", "blob_mid", 2000),
        ] {
            let m = Memory {
                id: id.into(),
                tags: vec!["sort_tag".into()],
                created_timestamp: Some(ts(secs)),
                ..Default::default()
            };
            db.add_memory(&m, blob.into())?;
        }

        let (blob_ids, _) = db.get_memories_by_tag("sort_tag", 10, PageToken::Start)?;
        expect_that!(blob_ids, elements_are![eq("blob_new"), eq("blob_mid"), eq("blob_old")]);
        Ok(())
    }

    #[gtest]
    fn get_memories_by_empty_tag_returns_all_memories_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        db.add_memory(
            &Memory { id: "memory1".into(), tags: vec!["tag_a".into()], ..Default::default() },
            "blob1".into(),
        )?;
        db.add_memory(
            &Memory { id: "memory2".into(), tags: vec!["tag_b".into()], ..Default::default() },
            "blob2".into(),
        )?;

        let (results, _) = db.get_memories_by_tag("", 10, PageToken::Start)?;
        assert_that!(results, unordered_elements_are![eq("blob1"), eq("blob2")]);
        Ok(())
    }

    // =========================================================================
    // GetDatabaseMetrics / get_document_counts tests
    // =========================================================================

    #[gtest]
    fn get_document_counts_empty_db_test() -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        let (memory_count, llm_view_count) = db.get_document_counts()?;
        expect_that!(memory_count, eq(0));
        expect_that!(llm_view_count, eq(0));
        Ok(())
    }

    #[gtest]
    fn get_document_counts_memories_only_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        add_test_memory(&mut db, "1");
        add_test_memory(&mut db, "2");
        add_test_memory(&mut db, "3");

        let (memory_count, llm_view_count) = db.get_document_counts()?;
        expect_that!(memory_count, eq(3));
        expect_that!(llm_view_count, eq(0));
        Ok(())
    }

    #[gtest]
    fn get_document_counts_with_views_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        // Memory with 2 views.
        let views = vec![llm_view("view1", &[1.0, 0.0, 0.0]), llm_view("view2", &[0.0, 1.0, 0.0])];
        db.add_memory(&mem_with_views("mem1", &["tag"], views), "blob1".into())?;

        // Memory with 1 view.
        db.add_memory(&mem_with_view("mem2", &["tag"], "view3", &[0.0, 0.0, 1.0]), "blob2".into())?;

        // Memory with no views.
        add_test_memory(&mut db, "3");

        let (memory_count, llm_view_count) = db.get_document_counts()?;
        expect_that!(memory_count, eq(3));
        expect_that!(llm_view_count, eq(3));
        Ok(())
    }

    #[gtest]
    fn get_document_counts_after_delete_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        db.add_memory(&mem_with_view("mem1", &["tag"], "view1", &[1.0, 0.0, 0.0]), "blob1".into())?;
        db.add_memory(&mem_with_view("mem2", &["tag"], "view2", &[0.0, 1.0, 0.0]), "blob2".into())?;

        let (memory_count, llm_view_count) = db.get_document_counts()?;
        expect_that!(memory_count, eq(2));
        expect_that!(llm_view_count, eq(2));

        // Delete one memory (and its view).
        db.delete_memories(&["mem1".to_string()])?;

        let (memory_count, llm_view_count) = db.get_document_counts()?;
        expect_that!(memory_count, eq(1));
        expect_that!(llm_view_count, eq(1));
        Ok(())
    }

    #[gtest]
    fn get_document_counts_after_reset_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        add_test_memory(&mut db, "1");
        add_test_memory(&mut db, "2");

        let (memory_count, _) = db.get_document_counts()?;
        expect_that!(memory_count, eq(2));

        db.reset()?;

        let (memory_count, llm_view_count) = db.get_document_counts()?;
        expect_that!(memory_count, eq(0));
        expect_that!(llm_view_count, eq(0));
        Ok(())
    }

    // =========================================================================
    // Storage size tests (exported encoded_len)
    // =========================================================================

    #[gtest]
    fn export_size_grows_with_data_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let empty_size = db.export()?.encoded_len();
        assert_that!(empty_size, gt(0));

        // Add a memory without views.
        add_test_memory(&mut db, "1");
        let size_after_one = db.export()?.encoded_len();
        assert_that!(size_after_one, gt(empty_size));

        // Add a memory with views — should grow further.
        db.add_memory(&mem_with_view("mem_v", &["tag"], "v1", &[1.0, 0.0, 0.0]), "blob_v".into())?;
        let size_after_two = db.export()?.encoded_len();
        assert_that!(size_after_two, gt(size_after_one));

        Ok(())
    }

    #[gtest]
    fn export_size_shrinks_after_reset_test() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let empty_size = db.export()?.encoded_len();

        add_test_memory(&mut db, "1");
        add_test_memory(&mut db, "2");
        db.add_memory(&mem_with_view("mem_v", &["tag"], "v1", &[1.0, 0.0, 0.0]), "blob_v".into())?;
        let size_with_data = db.export()?.encoded_len();
        assert_that!(size_with_data, gt(empty_size));

        db.reset()?;
        let size_after_reset = db.export()?.encoded_len();
        // After reset the DB should be back to roughly its empty size.
        assert_that!(size_after_reset, lt(size_with_data));

        Ok(())
    }

    /// Verifies that `IcingMetaDatabase` is `Sync` by running concurrent reads
    /// from multiple threads against a shared instance.
    #[gtest]
    fn concurrent_reads_are_safe() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        // Populate with test data.
        for i in 0..20 {
            let memory_id = format!("mem_{i}");
            let blob_id = format!("blob_{i}");
            db.add_memory(
                &Memory {
                    id: memory_id,
                    tags: vec!["concurrent_tag".to_string()],
                    ..Default::default()
                },
                blob_id,
            )?;
        }

        // Wrap in Arc — this requires Sync.
        let db = std::sync::Arc::new(db);

        // Spawn reader threads that concurrently query the database.
        let mut handles = Vec::new();
        for thread_idx in 0..8 {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for iter in 0..100 {
                    // Concurrent tag search.
                    let (results, _) =
                        db.get_memories_by_tag("concurrent_tag", 100, PageToken::Start)?;
                    assert_that!(results, len(eq(20)));

                    // Concurrent ID lookup.
                    let mid = format!("mem_{}", (thread_idx + iter) % 20);
                    let expected_blob = format!("blob_{}", (thread_idx + iter) % 20);
                    assert_that!(db.get_blob_id_by_memory_id(mid)?, eq(&Some(expected_blob)));

                    // Concurrent get_all_memory_ids.
                    let all_ids = db.get_all_memory_ids()?;
                    assert_that!(all_ids, len(eq(20)));
                }
                Ok(())
            }));
        }

        for handle in handles {
            handle.join().expect("thread panicked")?;
        }

        Ok(())
    }

    /// Verifies that concurrent reads and writes don't crash or corrupt data.
    /// Icing's internal shared_mutex serializes writes against reads.
    #[gtest]
    fn concurrent_reads_and_writes_are_safe() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        // Seed with initial data.
        for i in 0..10 {
            db.add_memory(
                &Memory {
                    id: format!("initial_{i}"),
                    tags: vec!["rw_tag".to_string()],
                    ..Default::default()
                },
                format!("initial_blob_{i}"),
            )?;
        }

        // Wrap in Arc<RwLock> — readers take read lock, writer takes write
        // lock.
        let db = std::sync::Arc::new(std::sync::RwLock::new(db));

        let mut handles = Vec::new();

        // Spawn reader threads.
        for _ in 0..4 {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for _ in 0..100 {
                    let guard = db.read().unwrap();
                    // Should always find at least the initial 10 memories.
                    let (results, _) =
                        guard.get_memories_by_tag("rw_tag", 100, PageToken::Start)?;
                    assert_that!(results, len(ge(10)));
                }
                Ok(())
            }));
        }

        // Spawn writer thread.
        {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for i in 0..50 {
                    let mut guard = db.write().unwrap();
                    guard.add_memory(
                        &Memory {
                            id: format!("writer_{i}"),
                            tags: vec!["rw_tag".to_string()],
                            ..Default::default()
                        },
                        format!("writer_blob_{i}"),
                    )?;
                }
                Ok(())
            }));
        }

        for handle in handles {
            handle.join().expect("thread panicked")?;
        }

        // After all threads complete, verify final state.
        let guard = db.read().unwrap();
        let (results, _) = guard.get_memories_by_tag("rw_tag", 100, PageToken::Start)?;
        // 10 initial + 50 from writer.
        assert_that!(results, len(eq(60)));

        Ok(())
    }

    /// Verifies that concurrent writes from multiple threads don't corrupt the
    /// database. Each writer adds non-overlapping memories through a RwLock.
    #[gtest]
    fn concurrent_writes_are_safe() -> anyhow::Result<()> {
        let db =
            std::sync::Arc::new(std::sync::RwLock::new(IcingMetaDatabase::new(test_config())?));

        let mut handles = Vec::new();

        // Spawn 4 writer threads, each adding 25 memories.
        for writer_idx in 0..4u32 {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for i in 0..50u32 {
                    let memory_id = format!("w{writer_idx}_mem_{i}");
                    let blob_id = format!("w{writer_idx}_blob_{i}");
                    let mut guard = db.write().unwrap();
                    guard.add_memory(
                        &Memory {
                            id: memory_id,
                            tags: vec![format!("writer_{writer_idx}")],
                            ..Default::default()
                        },
                        blob_id,
                    )?;
                }
                Ok(())
            }));
        }

        for handle in handles {
            handle.join().expect("writer thread panicked")?;
        }

        // Verify all 200 memories were written correctly.
        let guard = db.read().unwrap();
        let all_ids = guard.get_all_memory_ids()?;
        assert_that!(all_ids, len(eq(200)));

        // Verify per-writer tag counts.
        for writer_idx in 0..4 {
            let (results, _) = guard.get_memories_by_tag(
                &format!("writer_{writer_idx}"),
                100,
                PageToken::Start,
            )?;
            assert_that!(results, len(eq(50)));
        }

        Ok(())
    }

    /// Stress test: many threads doing interleaved reads, writes, and deletes.
    #[gtest]
    fn stress_test_mixed_concurrent_operations() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        // Seed with data that won't be deleted.
        for i in 0..50 {
            db.add_memory(
                &Memory {
                    id: format!("seed_{i}"),
                    tags: vec!["seed".to_string()],
                    ..Default::default()
                },
                format!("seed_blob_{i}"),
            )?;
        }

        let db = std::sync::Arc::new(std::sync::RwLock::new(db));
        let mut handles = Vec::new();

        // 6 reader threads.
        for _ in 0..6 {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for _ in 0..100 {
                    let guard = db.read().unwrap();

                    // Tag search should always find the seed data.
                    let (results, _) = guard.get_memories_by_tag("seed", 200, PageToken::Start)?;
                    assert_that!(results, len(ge(50)));

                    // ID lookup for a random seed memory.
                    let idx = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .unwrap()
                        .subsec_nanos() as usize
                        % 50;
                    let mid = format!("seed_{idx}");
                    assert_that!(guard.get_blob_id_by_memory_id(mid)?, some(anything()));
                }
                Ok(())
            }));
        }

        // 2 writer threads adding ephemeral memories.
        for writer_idx in 0..2 {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for i in 0..50 {
                    let mut guard = db.write().unwrap();
                    guard.add_memory(
                        &Memory {
                            id: format!("stress_w{writer_idx}_{i}"),
                            tags: vec!["stress".to_string()],
                            ..Default::default()
                        },
                        format!("stress_blob_w{writer_idx}_{i}"),
                    )?;
                }
                Ok(())
            }));
        }

        // 1 deleter thread removing some of the ephemeral memories.
        {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                // Wait briefly so writers have a chance to add some data.
                std::thread::sleep(std::time::Duration::from_millis(5));
                for i in 0..25 {
                    let mut guard = db.write().unwrap();
                    // Try to delete; it may not exist yet — that's OK.
                    let _ = guard.delete_memories(&[format!("stress_w0_{i}")]);
                }
                Ok(())
            }));
        }

        for handle in handles {
            handle.join().expect("thread panicked")?;
        }

        // Verify seed data is intact.
        let guard = db.read().unwrap();
        let (seed_results, _) = guard.get_memories_by_tag("seed", 200, PageToken::Start)?;
        assert_that!(seed_results, len(eq(50)));

        Ok(())
    }

    /// Tests concurrent operations at the raw icing FFI level. All FFI methods
    /// take `&self`, so this verifies Icing's internal mutex handles truly
    /// concurrent `put` and `search` calls without Rust-side locking.
    #[gtest]
    fn concurrent_raw_icing_operations() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;

        // Seed some data.
        for i in 0..30 {
            db.add_memory(
                &Memory {
                    id: format!("raw_{i}"),
                    tags: vec!["raw_tag".to_string()],
                    name: format!("raw_name_{i}"),
                    ..Default::default()
                },
                format!("raw_blob_{i}"),
            )?;
        }

        // Share the whole IcingMetaDatabase across threads via Arc (no Mutex).
        // Since Sync is now implemented, &IcingMetaDatabase is Send.
        // Only call &self methods from threads (reads).
        let db = std::sync::Arc::new(db);

        let mut handles = Vec::new();
        for thread_idx in 0..10 {
            let db = db.clone();
            handles.push(std::thread::spawn(move || -> anyhow::Result<()> {
                for i in 0..100 {
                    // Concurrent get_blob_id_by_memory_id.
                    let idx = (thread_idx * 3 + i) % 30;
                    let mid = format!("raw_{idx}");
                    let expected = format!("raw_blob_{idx}");
                    assert_that!(db.get_blob_id_by_memory_id(mid)?, eq(&Some(expected)));

                    // Concurrent get_memory_by_name.
                    let name = format!("raw_name_{idx}");
                    assert_that!(db.get_memory_by_name(&name)?, some(anything()));

                    // Concurrent get_all_memory_ids.
                    let ids = db.get_all_memory_ids()?;
                    assert_that!(ids, len(eq(30)));

                    // Concurrent tag search.
                    let (results, _) = db.get_memories_by_tag("raw_tag", 100, PageToken::Start)?;
                    assert_that!(results, len(eq(30)));
                }
                Ok(())
            }));
        }

        for handle in handles {
            handle.join().expect("thread panicked")?;
        }

        Ok(())
    }

    // =========================================================================
    // mark_persisted tests
    // =========================================================================

    #[gtest]
    fn mark_persisted_clears_mutation_log() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        add_test_memory(&mut db, "1");
        add_test_memory(&mut db, "2");
        assert_that!(db.needs_writeback(), eq(true));

        db.mark_persisted();
        assert_that!(db.needs_writeback(), eq(false));
        Ok(())
    }

    #[gtest]
    fn mark_persisted_prevents_stale_rebase_replay() -> anyhow::Result<()> {
        // Simulate: add memory, persist, then rebase onto the persisted blob.
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, blob_id) = add_test_memory(&mut db, "1");
        let exported = db.export()?.encode_to_vec();

        // Simulate successful persist
        db.mark_persisted();
        assert_that!(db.needs_writeback(), eq(false));

        // Rebase onto the same blob (simulates pull_and_rebase fetching what
        // we just uploaded). With an empty mutation log, the rebase should
        // produce a clean import with no replayed operations.
        let (rebased, failed) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            exported.as_slice(),
            &db,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(failed, Ok(0));

        // The rebased db should have the memory (from the base blob)
        // and no pending mutations.
        assert_that!(rebased.get_blob_id_by_memory_id(mem_id)?, some(eq(&blob_id)));
        assert_that!(rebased.needs_writeback(), eq(false));
        Ok(())
    }

    #[gtest]
    fn mark_persisted_does_not_affect_data() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, blob_id) = add_test_memory(&mut db, "1");
        add_test_memory(&mut db, "2");

        db.mark_persisted();

        // Data should still be accessible after clearing the mutation log.
        assert_that!(db.get_blob_id_by_memory_id(mem_id)?, some(eq(&blob_id)));
        let all_ids = db.get_all_memory_ids()?;
        assert_that!(all_ids, len(eq(2)));
        Ok(())
    }

    #[gtest]
    fn rebase_after_persist_produces_clean_state() -> anyhow::Result<()> {
        // Simulates the persist → rebase cycle that happens in
        // sync_persist_database. Without mark_persisted the rebase replays
        // stale operations (AddMemory upsert), leaving needs_writeback()
        // true and causing an infinite persist loop.
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, blob_id) = add_test_memory(&mut db, "1");
        let exported = db.export()?.encode_to_vec();

        // Simulate successful persist — clear the mutation log.
        // Removing this line causes the assertion below to fail.
        db.mark_persisted();

        // Rebase onto the blob we just persisted (simulates pull_and_rebase
        // fetching what we just uploaded).
        let (rebased, failed) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            exported.as_slice(),
            &db,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(failed, Ok(0));

        // After persist + rebase, no pending mutations should remain.
        assert_that!(rebased.needs_writeback(), eq(false));

        // Data is intact.
        assert_that!(rebased.get_blob_id_by_memory_id(mem_id)?, some(eq(&blob_id)));
        Ok(())
    }

    // =========================================================================
    // Deferred blob delete tests
    // =========================================================================

    #[gtest]
    fn pending_blob_deletes_empty_initially() -> anyhow::Result<()> {
        let db = IcingMetaDatabase::new(test_config())?;
        assert!(db.pending_blob_deletes().is_empty());
        Ok(())
    }

    #[gtest]
    fn delete_memories_records_pending_blob_deletes() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, blob_id) = add_test_memory(&mut db, "1");
        let (mem_id_2, blob_id_2) = add_test_memory(&mut db, "2");

        db.delete_memories(&[mem_id])?;
        assert_that!(db.pending_blob_deletes(), unordered_elements_are![eq(&blob_id)]);

        db.delete_memories(&[mem_id_2])?;
        assert_that!(
            db.pending_blob_deletes(),
            unordered_elements_are![eq(&blob_id), eq(&blob_id_2)]
        );
        Ok(())
    }

    #[gtest]
    fn pending_blob_deletes_cleared_by_mark_persisted() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, _blob_id) = add_test_memory(&mut db, "1");

        db.delete_memories(&[mem_id])?;
        assert_that!(db.pending_blob_deletes(), len(eq(1)));

        // Simulates successful persist — pending deletes should be gone.
        db.mark_persisted();
        assert!(db.pending_blob_deletes().is_empty());
        Ok(())
    }

    #[gtest]
    fn rebase_remove_replay_records_pending_blob_deletes() -> anyhow::Result<()> {
        // db1: base with one memory.
        let mut db1 = IcingMetaDatabase::new(test_config())?;
        let (mem_id, _blob_id) = add_test_memory(&mut db1, "1");
        let db1_exported = db1.export()?.encode_to_vec();

        // db2: concurrent session deletes the memory.
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        db2.delete_memories(std::slice::from_ref(&mem_id))?;
        assert_that!(db2.pending_blob_deletes(), len(eq(1)));

        // Rebase db2 onto db1 (memory still exists in db1's base).
        let (rebased, failed) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db1_exported.as_slice(),
            &db2,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(failed, Ok(0));

        // The rebased db should still have a pending blob delete.
        assert_that!(rebased.pending_blob_deletes(), len(eq(1)));

        // The memory should be gone.
        assert_that!(rebased.get_blob_id_by_memory_id(mem_id)?, none());
        Ok(())
    }

    #[gtest]
    fn rebase_add_memory_upsert_records_pending_delete_for_old_blob() -> anyhow::Result<()> {
        // db1: base with one memory.
        let mut db1 = IcingMetaDatabase::new(test_config())?;
        let (_mem_id, old_blob_id) = add_test_memory(&mut db1, "1");
        let db1_exported = db1.export()?.encode_to_vec();

        // db2: concurrent session adds memory with the same ID (upsert).
        // add_memory internally calls delete_memories for the old memory,
        // recording Remove { old_blob_id } in the mutation log.
        let mut db2 = IcingMetaDatabase::import(db1_exported.as_slice(), test_config())?;
        let new_blob_id = "new_blob_id".to_string();
        db2.add_memory(
            &Memory {
                id: "memory_id_1".to_string(),
                tags: vec!["updated_tag".to_string()],
                ..Default::default()
            },
            new_blob_id.clone(),
        )?;

        // Rebase db2 onto the original base (memory exists → upsert cleanup).
        let (rebased, failed) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            db1_exported.as_slice(),
            &db2,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(failed, Ok(0));

        // The old blob should be pending deletion (from the Remove in the
        // upsert's mutation log).
        assert_that!(rebased.pending_blob_deletes(), unordered_elements_are![eq(&old_blob_id)]);

        // The memory should reference the new blob.
        let resolved_blob = rebased.get_blob_id_by_memory_id("memory_id_1".to_string())?;
        assert_that!(resolved_blob, some(eq(&new_blob_id)));
        Ok(())
    }

    #[gtest]
    fn delete_all_memories_records_all_pending_blob_deletes() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (_id1, blob_1) = add_test_memory(&mut db, "1");
        let (_id2, blob_2) = add_test_memory(&mut db, "2");
        let (_id3, blob_3) = add_test_memory(&mut db, "3");

        let all_ids = db.get_all_memory_ids()?;
        db.delete_memories(&all_ids)?;

        assert_that!(
            db.pending_blob_deletes(),
            unordered_elements_are![eq(&blob_1), eq(&blob_2), eq(&blob_3)]
        );
        Ok(())
    }

    #[gtest]
    fn delete_nonexistent_memory_returns_not_found_id() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let not_found = db.delete_memories(&["nonexistent_id".to_string()])?;
        assert_that!(not_found, elements_are![eq("nonexistent_id")]);
        Ok(())
    }

    #[gtest]
    fn delete_already_deleted_memory_returns_not_found_id() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, _blob_id) = add_test_memory(&mut db, "1");

        // First delete should succeed with no not-found IDs.
        let not_found = db.delete_memories(std::slice::from_ref(&mem_id))?;
        assert_that!(not_found, is_empty());

        // Second delete should report the ID as not found.
        let not_found = db.delete_memories(std::slice::from_ref(&mem_id))?;
        assert_that!(not_found, elements_are![eq(&mem_id)]);
        Ok(())
    }

    #[gtest]
    fn delete_mixed_existing_and_nonexistent_memories() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, _blob_id) = add_test_memory(&mut db, "1");

        let ids = vec![mem_id, "nonexistent".to_string()];
        let not_found = db.delete_memories(&ids)?;
        assert_that!(not_found, elements_are![eq("nonexistent")]);

        // The existing memory should have been deleted.
        assert_that!(db.get_all_memory_ids()?, is_empty());
        Ok(())
    }

    #[gtest]
    fn repoint_blob_updates_blob_id_and_preserves_memory() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (mem_id, old_blob_id) = add_test_memory(&mut db, "1");

        let pairs = db.get_all_memory_and_blob_ids()?;
        assert_that!(pairs, elements_are![eq(&(mem_id.clone(), old_blob_id.clone()))]);

        let new_blob_id = "repointed_blob_id".to_string();
        db.repoint_blob(&mem_id, &old_blob_id, &new_blob_id)?;

        let resolved = db.get_blob_id_by_memory_id(mem_id.clone())?;
        assert_that!(resolved, some(eq(&new_blob_id)));

        let pairs_after = db.get_all_memory_and_blob_ids()?;
        assert_that!(pairs_after, elements_are![eq(&(mem_id.clone(), new_blob_id.clone()))]);

        let point_lookup = db.get_blob_id_by_memory_id_point_lookup(&mem_id)?;
        assert_that!(point_lookup, some(eq(&new_blob_id)));
        Ok(())
    }

    fn session_db() -> anyhow::Result<IcingMetaDatabase> {
        let base = IcingMetaDatabase::new(test_config())?;
        IcingMetaDatabase::import(base.export()?.encode_to_vec().as_slice(), test_config())
    }

    fn sorted(mut pairs: Vec<(MemoryId, BlobId)>) -> Vec<(MemoryId, BlobId)> {
        pairs.sort();
        pairs
    }

    fn pair(memory_id: &str, blob_id: &str) -> (MemoryId, BlobId) {
        (memory_id.to_string(), blob_id.to_string())
    }

    #[gtest]
    fn pending_add_blob_ids_skip_deleted_and_replaced_adds() -> anyhow::Result<()> {
        let mut db = session_db()?;
        let memory = |id: &str| Memory { id: id.to_string(), ..Default::default() };
        db.add_memory(&memory("kept"), "blob_kept".into())?;
        db.add_memory(&memory("deleted"), "blob_deleted".into())?;
        db.delete_memories(&["deleted".to_string()])?;
        db.add_memory(&memory("upserted"), "blob_v1".into())?;
        db.add_memory(&memory("upserted"), "blob_v2".into())?;

        assert_eq!(
            sorted(db.get_pending_add_memory_blob_ids()?),
            vec![pair("kept", "blob_kept"), pair("upserted", "blob_v2")]
        );
        Ok(())
    }

    #[gtest]
    fn import_with_changes_fails_on_concurrently_created_name() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        let (mem_1, _blob_1) = add_test_memory(&mut base, "1");
        let base_bytes = base.export()?.encode_to_vec();

        // Session A creates a memory named `"taken.name"`.
        let mut session_a = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session_a.add_memory(
            &Memory { id: "mem_named_a".into(), name: "taken.name".into(), ..Default::default() },
            "blob_named_a".into(),
        )?;
        let v1_bytes = session_a.export()?.encode_to_vec();

        // Session B adds a non-conflicting memory first, then a memory with
        // `"taken.name"`.
        let mut session_b = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        let (disjoint_id, _) = add_test_memory(&mut session_b, "disjoint_b");
        session_b.add_memory(
            &Memory { id: "mem_named_b".into(), name: "taken.name".into(), ..Default::default() },
            "blob_named_b".into(),
        )?;

        // Under Rebase, Session B wins and keeps its earlier disjoint change.
        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            v1_bytes.as_slice(),
            &session_b,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(rebased.get_blob_id_by_memory_id(disjoint_id.clone())?, some(anything()));
        assert_that!(rebased.get_memory_by_name("taken.name")?, some(eq("blob_named_b")));

        // Under FailOnWriteConflict, all pending mutations in Session B
        // (including the earlier disjoint one) are discarded and the DB is
        // reset cleanly to v1.
        let (reset_db, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            v1_bytes.as_slice(),
            &session_b,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(
            outcome,
            Err(WriteConflict::new("a memory named taken.name was concurrently created"))
        );
        assert_that!(reset_db.needs_writeback(), eq(false));
        assert_that!(reset_db.pending_blob_deletes(), is_empty());
        assert_that!(reset_db.get_blob_id_by_memory_id(mem_1)?, some(anything()));
        assert_that!(reset_db.get_blob_id_by_memory_id(disjoint_id)?, none());
        assert_that!(reset_db.get_memory_by_name("taken.name")?, some(eq("blob_named_a")));
        Ok(())
    }

    #[gtest]
    fn import_with_changes_fails_on_concurrent_change_by_id() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        let (mem_1, _blob_1) = add_test_memory(&mut base, "1");
        let (mem_2, _blob_2) = add_test_memory(&mut base, "2");
        let base_bytes = base.export()?.encode_to_vec();

        // Session A updates `mem_1`, deletes `mem_2`, and creates `"new_id"`.
        let mut session_a = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session_a.add_memory(
            &Memory { id: mem_1.clone(), tags: vec!["updated".into()], ..Default::default() },
            "blob_1_v1".into(),
        )?;
        session_a.delete_memories(std::slice::from_ref(&mem_2))?;
        session_a.add_memory(
            &Memory { id: "new_id".into(), ..Default::default() },
            "blob_new_a".into(),
        )?;
        let v1_bytes = session_a.export()?.encode_to_vec();
        let conflict_with_v1 = |session: &IcingMetaDatabase| {
            IcingMetaDatabase::import_with_changes(
                tempdir(),
                v1_bytes.as_slice(),
                session,
                ConflictPolicy::FailOnWriteConflict,
            )
            .map(|(_, outcome)| outcome)
        };

        // Deleting the concurrently updated `mem_1` conflicts.
        let mut delete_updated = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        delete_updated.delete_memories(std::slice::from_ref(&mem_1))?;
        assert_eq!(
            conflict_with_v1(&delete_updated)?,
            Err(WriteConflict::new(format!("memory {mem_1} was concurrently changed")))
        );

        // Updating the concurrently updated `mem_1` conflicts.
        let mut update_updated = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        update_updated
            .add_memory(&Memory { id: mem_1.clone(), ..Default::default() }, "blob_1_b".into())?;
        assert_eq!(
            conflict_with_v1(&update_updated)?,
            Err(WriteConflict::new(format!("memory {mem_1} was concurrently changed or deleted")))
        );

        // Updating the concurrently deleted `mem_2` conflicts.
        let mut update_deleted = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        update_deleted
            .add_memory(&Memory { id: mem_2.clone(), ..Default::default() }, "blob_2_b".into())?;
        assert_eq!(
            conflict_with_v1(&update_deleted)?,
            Err(WriteConflict::new(format!("memory {mem_2} was concurrently changed or deleted")))
        );

        // Creating a memory with the concurrently created ID conflicts.
        let mut create_dup_id = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        create_dup_id.add_memory(
            &Memory { id: "new_id".into(), ..Default::default() },
            "blob_new_b".into(),
        )?;
        assert_eq!(
            conflict_with_v1(&create_dup_id)?,
            Err(WriteConflict::new("memory new_id was concurrently created"))
        );
        Ok(())
    }

    #[gtest]
    fn repoint_blob_then_reverse_restores_index_and_log() -> anyhow::Result<()> {
        let mut db = session_db()?;
        db.add_memory(&mem_with_view("a", &["t"], "a_view", &[1.0, 0.0, 0.0]), "blob_a".into())?;
        db.add_memory(&mem_with_view("b", &["t"], "b_view", &[0.0, 1.0, 0.0]), "blob_b".into())?;
        let original = vec![pair("a", "blob_a"), pair("b", "blob_b")];
        let repoints = [
            ("a".to_string(), "blob_a".to_string(), "blob_a2".to_string()),
            ("b".to_string(), "blob_b".to_string(), "blob_b2".to_string()),
        ];

        for (memory_id, old, new) in &repoints {
            db.repoint_blob(memory_id, old, new)?;
        }
        let repointed = vec![pair("a", "blob_a2"), pair("b", "blob_b2")];
        assert_eq!(sorted(db.get_all_memory_and_blob_ids()?), repointed);
        assert_eq!(sorted(db.get_pending_add_memory_blob_ids()?), repointed);

        for (memory_id, old, new) in &repoints {
            db.repoint_blob(memory_id, new, old)?;
        }
        assert_eq!(sorted(db.get_all_memory_and_blob_ids()?), original);
        assert_eq!(sorted(db.get_pending_add_memory_blob_ids()?), original);
        Ok(())
    }

    fn view_blob_ids(db: &IcingMetaDatabase, memory_id: &str) -> anyhow::Result<Vec<BlobId>> {
        let mut blob_ids = Vec::new();
        for (namespace, view_id) in db.get_views_by_memory_id(memory_id.to_string())? {
            let doc = db
                .icing_search_engine
                .get(
                    namespace.as_bytes(),
                    view_id.as_bytes(),
                    &icing::GetResultSpecProto::default(),
                )?
                .document
                .context("view document missing")?;
            blob_ids.push(
                IcingMetaDatabase::extract_blob_id_from_document(&doc).context("no blob ID")?,
            );
        }
        Ok(blob_ids)
    }

    #[gtest]
    fn repoint_blob_moves_llm_and_text_views() -> anyhow::Result<()> {
        let base = IcingMetaDatabase::new(test_config())?;
        let base_exported = base.export()?.encode_to_vec();
        let mut db = IcingMetaDatabase::import(base_exported.as_slice(), test_config())?;
        let mut memory = mem_with_text_view("mem", "src", &["apple pie"]);
        memory.views = mem_with_view("mem", &[], "mem_llm_view", &[1.0, 0.0, 0.0]).views;
        db.add_memory(&memory, "blob_old".into())?;
        assert_eq!(view_blob_ids(&db, "mem")?, vec!["blob_old".to_string(); 2]);

        db.repoint_blob(&memory.id, &"blob_old".to_string(), &"blob_new".to_string())?;

        assert_eq!(view_blob_ids(&db, "mem")?, vec!["blob_new".to_string(); 2]);
        let (rebased, failed) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_exported.as_slice(),
            &db,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(failed, Ok(0));
        assert_eq!(view_blob_ids(&rebased, "mem")?, vec!["blob_new".to_string(); 2]);
        Ok(())
    }

    #[gtest]
    fn repoint_blob_after_upsert_keeps_live_blob_on_rebase() -> anyhow::Result<()> {
        let base = IcingMetaDatabase::new(test_config())?;
        let base_exported = base.export()?.encode_to_vec();

        let mut db = IcingMetaDatabase::import(base_exported.as_slice(), test_config())?;
        let memory = Memory { id: "memory_id_1".to_string(), ..Default::default() };
        let (blob_a, blob_b, blob_c) =
            ("blob_a".to_string(), "blob_b".to_string(), "blob_c".to_string());
        db.add_memory(&memory, blob_a.clone())?;
        db.add_memory(&memory, blob_b.clone())?;
        db.repoint_blob(&memory.id, &blob_b, &blob_c)?;

        let (rebased, failed) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_exported.as_slice(),
            &db,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(failed, Ok(0));
        assert_that!(rebased.get_blob_id_by_memory_id(memory.id.clone())?, some(eq(&blob_c)));
        assert_that!(rebased.pending_blob_deletes(), elements_are![eq(&blob_a)]);
        Ok(())
    }

    #[gtest]
    fn repoint_blob_missing_document_is_an_error() -> anyhow::Result<()> {
        let mut db = IcingMetaDatabase::new(test_config())?;
        assert!(
            db.repoint_blob(&"missing".to_string(), &"old".to_string(), &"new".to_string())
                .is_err()
        );
        Ok(())
    }

    #[gtest]
    fn import_with_changes_fails_on_reset_after_concurrent_create() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        let (mem_1, _blob_1) = add_test_memory(&mut base, "1");
        let base_bytes = base.export()?.encode_to_vec();

        // Session A adds a new memory while Session B resets.
        let mut session_a = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        let (mem_a, blob_a) = add_test_memory(&mut session_a, "A");
        let v1_bytes = session_a.export()?.encode_to_vec();

        let mut session_b = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session_b.delete_memories(std::slice::from_ref(&mem_1))?;
        session_b.reset()?;

        let (reset_db, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            v1_bytes.as_slice(),
            &session_b,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(
            outcome,
            Err(WriteConflict::new("memories were concurrently created before reset"))
        );
        assert_that!(reset_db.needs_writeback(), eq(false));
        assert_that!(reset_db.pending_blob_deletes(), is_empty());
        assert_that!(reset_db.get_blob_id_by_memory_id(mem_1)?, some(anything()));
        assert_that!(reset_db.get_blob_id_by_memory_id(mem_a)?, some(eq(&blob_a)));
        Ok(())
    }

    #[gtest]
    fn import_with_changes_rebases_disjoint_and_same_session_changes() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        let (shared_deleted, _) = add_test_memory(&mut base, "shared_del");
        let (kept_updated, old_kept_blob) = add_test_memory(&mut base, "kept");
        let base_bytes = base.export()?.encode_to_vec();

        // Session A adds a disjoint memory and deletes `shared_deleted`.
        let mut session_a = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        let (mem_a, blob_a) = add_test_memory(&mut session_a, "A");
        session_a.delete_memories(std::slice::from_ref(&shared_deleted))?;
        let v1_bytes = session_a.export()?.encode_to_vec();

        // Session B also deletes `shared_deleted`, updates `kept_updated` twice
        // in the same session, and adds a disjoint named memory.
        let mut session_b = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session_b.delete_memories(std::slice::from_ref(&shared_deleted))?;
        session_b.add_memory(
            &Memory { id: kept_updated.clone(), ..Default::default() },
            "kept_v1".into(),
        )?;
        session_b.add_memory(
            &Memory { id: kept_updated.clone(), ..Default::default() },
            "kept_v2".into(),
        )?;
        session_b.add_memory(
            &Memory { id: "mem_b".into(), name: "unique.b".into(), ..Default::default() },
            "blob_b".into(),
        )?;

        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            v1_bytes.as_slice(),
            &session_b,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(rebased.get_blob_id_by_memory_id(mem_a)?, some(eq(&blob_a)));
        assert_that!(rebased.get_blob_id_by_memory_id(shared_deleted)?, none());
        assert_that!(
            rebased.get_blob_id_by_memory_id(kept_updated)?,
            some(eq(&"kept_v2".to_string()))
        );
        assert_that!(rebased.get_memory_by_name("unique.b")?, some(eq(&"blob_b".to_string())));
        // `old_kept_blob` (and session-local `kept_v1`) from UpsertCleanup,
        // without double-deleting `shared_deleted` (already gone in v1).
        assert!(rebased.pending_blob_deletes().contains(&old_kept_blob));
        Ok(())
    }

    #[gtest]
    fn rebase_keeps_concurrently_updated_memory_removed_by_expired_cleanup() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        let (mem_1, blob_1) = add_test_memory(&mut base, "1");
        let base_bytes = base.export()?.encode_to_vec();

        // Session A updates `mem_1`.
        let mut session_a = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session_a.add_memory(
            &Memory { id: mem_1.clone(), tags: vec!["updated".into()], ..Default::default() },
            "blob_1_v1".into(),
        )?;
        let v1_bytes = session_a.export()?.encode_to_vec();

        // The cleanup of expired memories in another session removes `mem_1`.
        let mut sweep_session = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        sweep_session.delete_expired_memories(std::slice::from_ref(&mem_1))?;
        let (added_after_sweep, added_blob) = add_test_memory(&mut sweep_session, "after_sweep");

        // Rebased onto Session A's update, the cleanup neither conflicts with
        // the update nor removes the updated `mem_1`.
        for conflict_policy in [ConflictPolicy::Rebase, ConflictPolicy::FailOnWriteConflict] {
            let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
                tempdir(),
                v1_bytes.as_slice(),
                &sweep_session,
                conflict_policy,
            )?;
            assert_eq!(outcome, Ok(0));
            assert_that!(
                rebased.get_blob_id_by_memory_id_point_lookup(&mem_1)?,
                some(eq(&"blob_1_v1".to_string()))
            );
            assert_that!(
                rebased.get_blob_id_by_memory_id_point_lookup(&added_after_sweep)?,
                some(eq(&added_blob))
            );
            assert_that!(rebased.pending_blob_deletes(), is_empty());
        }

        // Rebased onto a database in which `mem_1` is unchanged, the cleanup
        // still removes it.
        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_bytes.as_slice(),
            &sweep_session,
            ConflictPolicy::Rebase,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(rebased.get_blob_id_by_memory_id_point_lookup(&mem_1)?, none());
        assert_that!(rebased.pending_blob_deletes(), elements_are![eq(&blob_1)]);
        Ok(())
    }

    #[gtest]
    fn import_with_changes_allows_add_then_reset_on_empty_head() -> anyhow::Result<()> {
        let base = IcingMetaDatabase::new(test_config())?;
        let empty_bytes = base.export()?.encode_to_vec();

        let mut session = IcingMetaDatabase::import(empty_bytes.as_slice(), test_config())?;
        let (cat_id, _) = add_test_memory(&mut session, "cat");
        // Database::reset_memory deletes local additions before resetting.
        session.delete_memories(&[cat_id])?;
        session.reset()?;

        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            empty_bytes.as_slice(),
            &session,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(rebased.get_all_memory_ids()?, is_empty());
        Ok(())
    }

    #[gtest]
    fn import_with_changes_allows_explicit_delete_then_same_name_create() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        base.add_memory(
            &Memory { id: "mem_1".into(), name: "shared.name".into(), ..Default::default() },
            "blob_1".into(),
        )?;
        let base_bytes = base.export()?.encode_to_vec();

        let mut session = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session.delete_memories(&["mem_1".to_string()])?;
        session.add_memory(
            &Memory { id: "mem_2".into(), name: "shared.name".into(), ..Default::default() },
            "blob_2".into(),
        )?;

        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_bytes.as_slice(),
            &session,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(rebased.get_blob_id_by_memory_id("mem_1".into())?, none());
        assert_that!(rebased.get_memory_by_name("shared.name")?, some(eq(&"blob_2".to_string())));
        Ok(())
    }

    #[gtest]
    fn import_with_changes_allows_rename_then_same_name_create() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        base.add_memory(
            &Memory { id: "mem_1".into(), name: "shared.name".into(), ..Default::default() },
            "blob_1".into(),
        )?;
        let base_bytes = base.export()?.encode_to_vec();

        let mut session = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session.add_memory(
            &Memory { id: "mem_1".into(), name: "renamed.name".into(), ..Default::default() },
            "blob_1_new".into(),
        )?;
        session.add_memory(
            &Memory { id: "mem_2".into(), name: "shared.name".into(), ..Default::default() },
            "blob_2".into(),
        )?;

        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_bytes.as_slice(),
            &session,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(
            rebased.get_memory_by_name("renamed.name")?,
            some(eq(&"blob_1_new".to_string()))
        );
        assert_that!(rebased.get_memory_by_name("shared.name")?, some(eq(&"blob_2".to_string())));
        Ok(())
    }

    #[gtest]
    fn import_with_changes_allows_delete_reset_then_reuse_id() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        base.add_memory(&Memory { id: "mem_1".into(), ..Default::default() }, "blob_1".into())?;
        let base_bytes = base.export()?.encode_to_vec();

        let mut session = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session.delete_memories(&["mem_1".to_string()])?;
        session.reset()?;
        session.add_memory(
            &Memory { id: "mem_1".into(), ..Default::default() },
            "blob_recreated".into(),
        )?;

        let (rebased, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_bytes.as_slice(),
            &session,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(outcome, Ok(0));
        assert_that!(
            rebased.get_blob_id_by_memory_id("mem_1".into())?,
            some(eq(&"blob_recreated".to_string()))
        );
        Ok(())
    }

    #[gtest]
    fn import_with_changes_fails_on_reset_after_partial_head_delete() -> anyhow::Result<()> {
        let mut base = IcingMetaDatabase::new(test_config())?;
        let (mem_1, _) = add_test_memory(&mut base, "1");
        let (mem_2, _) = add_test_memory(&mut base, "2");
        let base_bytes = base.export()?.encode_to_vec();

        // Session deletes `mem_1` then resets while `mem_2` still exists in
        // Head.
        let mut session = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        session.delete_memories(&[mem_1])?;
        session.reset()?;

        let (reset_db, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_bytes.as_slice(),
            &session,
            ConflictPolicy::FailOnWriteConflict,
        )?;
        assert_eq!(
            outcome,
            Err(WriteConflict::new("memories were concurrently created before reset"))
        );
        assert_that!(reset_db.needs_writeback(), eq(false));
        assert_that!(reset_db.get_blob_id_by_memory_id(mem_2)?, some(anything()));
        Ok(())
    }

    fn large_unique_tags_memory(prefix: &str, index: usize) -> Memory {
        let padding = "x".repeat(3880);
        let tags = (0..12).map(|t| format!("{index:04}_{t:02}_{prefix}_{padding}")).collect();
        Memory { id: format!("{prefix}_{index}"), tags, ..Default::default() }
    }

    fn is_lite_index_full_error(err: &anyhow::Error) -> bool {
        err.to_string().contains("Icing status code Some(8)")
    }

    fn overflow_main_lexicon(db: &mut IcingMetaDatabase, prefix: &str) -> (usize, anyhow::Error) {
        let mut accepted = 0;
        let mut saw_lite_flush = false;
        for i in 0..500 {
            let mem = large_unique_tags_memory(prefix, i);
            match db.add_memory(&mem, format!("blob_{prefix}_{i}")) {
                Ok(()) => accepted += 1,
                Err(err) if is_lite_index_full_error(&err) => {
                    // The first flush fills LiteIndex (~4.84 MiB) and merges
                    // cleanly into MainIndex while returning OUT_OF_SPACE (8);
                    // it must not latch IndexCorrupted.
                    assert!(!db.is_corrupted(), "OUT_OF_SPACE must not latch corruption");
                    saw_lite_flush = true;
                }
                Err(err) => {
                    assert!(saw_lite_flush, "expected an initial LiteIndex flush before overflow");
                    return (accepted, err);
                }
            }
        }
        panic!("expected Icing main_lexicon overflow within 500 memories");
    }

    #[gtest]
    fn warning_data_loss_latches_corruption_and_blocks_mutations_and_export() -> anyhow::Result<()>
    {
        let mut db = IcingMetaDatabase::new(test_config())?;
        let (kept_id, kept_blob) = add_test_memory(&mut db, "kept");
        let base_bytes = db.export()?.encode_to_vec();

        let (_failed_at, err) = overflow_main_lexicon(&mut db, "a");
        assert!(err.is::<IndexCorrupted>(), "expected IndexCorrupted, got: {err:?}");
        assert!(db.is_corrupted());

        let follow_up = Memory { id: "after_corrupt".into(), ..Default::default() };
        assert!(db.add_memory(&follow_up, "blob_after".into()).unwrap_err().is::<IndexCorrupted>());
        assert!(
            db.delete_memories(std::slice::from_ref(&kept_id)).unwrap_err().is::<IndexCorrupted>()
        );
        assert!(db.delete_document(&kept_id).unwrap_err().is::<IndexCorrupted>());
        assert!(
            db.repoint_blob(&kept_id, &kept_blob, &"blob_new".to_string())
                .unwrap_err()
                .is::<IndexCorrupted>()
        );
        assert!(db.reset().unwrap_err().is::<IndexCorrupted>());
        assert!(db.optimize().unwrap_err().is::<IndexCorrupted>());
        assert!(db.get_optimize_info().unwrap_err().is::<IndexCorrupted>());
        assert!(db.get_blob_id_by_memory_id(kept_id.clone()).unwrap_err().is::<IndexCorrupted>());
        assert!(db.get_all_memory_ids().unwrap_err().is::<IndexCorrupted>());
        assert!(db.get_document_counts().unwrap_err().is::<IndexCorrupted>());
        assert!(
            db.search_memories(&SearchMemoriesRequest::default())
                .unwrap_err()
                .is::<IndexCorrupted>()
        );
        assert!(db.export().unwrap_err().is::<IndexCorrupted>());
        let rebase_err = IcingMetaDatabase::import_with_changes(
            tempdir(),
            base_bytes.as_slice(),
            &db,
            ConflictPolicy::Rebase,
        )
        .err()
        .expect("rebase from corrupted db must fail");
        assert!(rebase_err.is::<IndexCorrupted>(), "expected IndexCorrupted, got: {rebase_err:?}");
        Ok(())
    }

    #[gtest]
    fn import_with_changes_aborts_when_replay_triggers_warning_data_loss() -> anyhow::Result<()> {
        let mut probe = IcingMetaDatabase::new(test_config())?;
        let (overflow_at, err) = overflow_main_lexicon(&mut probe, "p");
        assert!(err.is::<IndexCorrupted>(), "expected IndexCorrupted, got: {err:?}");
        let per_branch = (overflow_at * 2) / 3;

        let mut base = IcingMetaDatabase::new(test_config())?;
        add_test_memory(&mut base, "kept");
        let base_bytes = base.export()?.encode_to_vec();

        let mut remote = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        let mut local = IcingMetaDatabase::import(base_bytes.as_slice(), test_config())?;
        for (db, prefix) in [(&mut remote, "r"), (&mut local, "l")] {
            for i in 0..per_branch {
                match db
                    .add_memory(&large_unique_tags_memory(prefix, i), format!("blob_{prefix}_{i}"))
                {
                    Ok(()) => {}
                    Err(err) if is_lite_index_full_error(&err) => {}
                    Err(err) => return Err(err),
                }
            }
        }
        let remote_bytes = remote.export()?.encode_to_vec();

        let err = IcingMetaDatabase::import_with_changes(
            tempdir(),
            remote_bytes.as_slice(),
            &local,
            ConflictPolicy::Rebase,
        )
        .err()
        .expect("rebase overflow must return IndexCorrupted");
        assert!(err.is::<IndexCorrupted>(), "expected IndexCorrupted, got: {err:?}");
        Ok(())
    }

    #[gtest]
    fn internal_status_latches_corruption_and_non_corruption_codes_do_not() -> anyhow::Result<()> {
        let harness = metrics_testing::TestMetrics::new(metrics::Metrics::new);
        let mut db = IcingMetaDatabase::new_with_metrics(test_config(), &harness.metrics)?;
        let before = harness.collect();
        for benign in [
            icing::status_proto::Code::Ok,
            icing::status_proto::Code::InvalidArgument,
            icing::status_proto::Code::NotFound,
            icing::status_proto::Code::OutOfSpace,
        ] {
            db.check_not_corrupted("put memory", Some(benign.into()))?;
            assert!(!db.is_corrupted());
        }

        let err = db
            .check_not_corrupted("put memory", Some(icing::status_proto::Code::Internal.into()))
            .unwrap_err();
        let corrupted = err.downcast_ref::<IndexCorrupted>().expect("expected IndexCorrupted");
        assert_eq!(corrupted.detail, "put memory returned INTERNAL");
        assert!(db.is_corrupted());
        // A later corruption code reuses the latched error without counting
        // again.
        let again = db
            .check_not_corrupted(
                "optimize",
                Some(icing::status_proto::Code::WarningDataLoss.into()),
            )
            .unwrap_err();
        assert_eq!(again.downcast_ref::<IndexCorrupted>().unwrap().detail, corrupted.detail);
        assert_eq!(
            harness.collect().counter_increments(&before, "icing_index_corruptions"),
            std::collections::BTreeMap::from([(
                metrics_testing::attrs(&[("operation", "put memory"), ("status_code", "INTERNAL")]),
                1
            )])
        );
        assert!(db.export().unwrap_err().is::<IndexCorrupted>());
        assert!(
            db.add_memory(
                &Memory { id: "after_internal".into(), ..Default::default() },
                "b".into()
            )
            .unwrap_err()
            .is::<IndexCorrupted>()
        );
        Ok(())
    }

    /// Corruption reported while loading a database (before an instance exists
    /// to latch it) returns `IndexCorrupted`, so a rebase onto a corrupted base
    /// still discards the session with `DATA_LOSS`.
    #[gtest]
    fn load_time_corruption_codes_return_index_corrupted() -> anyhow::Result<()> {
        let harness = metrics_testing::TestMetrics::new(metrics::Metrics::new);
        let before = harness.collect();
        IcingMetaDatabase::ensure_icing_ok(
            &harness.metrics,
            "initialize",
            Some(icing::status_proto::Code::Ok.into()),
        )?;
        let other = IcingMetaDatabase::ensure_icing_ok(
            &harness.metrics,
            "initialize",
            Some(icing::status_proto::Code::OutOfSpace.into()),
        )
        .unwrap_err();
        assert!(!other.is::<IndexCorrupted>(), "unexpected IndexCorrupted: {other:?}");

        for (op, code, label) in [
            ("initialize", icing::status_proto::Code::WarningDataLoss, "WARNING_DATA_LOSS"),
            ("import set_schema", icing::status_proto::Code::Internal, "INTERNAL"),
        ] {
            let err = IcingMetaDatabase::ensure_icing_ok(&harness.metrics, op, Some(code.into()))
                .unwrap_err();
            let corrupted = err.downcast_ref::<IndexCorrupted>().expect("expected IndexCorrupted");
            assert_eq!(corrupted.detail, format!("{op} returned {label}"));
        }
        assert_eq!(
            harness.collect().counter_increments(&before, "icing_index_corruptions"),
            std::collections::BTreeMap::from([
                (
                    metrics_testing::attrs(&[
                        ("operation", "import set_schema"),
                        ("status_code", "INTERNAL")
                    ]),
                    1
                ),
                (
                    metrics_testing::attrs(&[
                        ("operation", "initialize"),
                        ("status_code", "WARNING_DATA_LOSS")
                    ]),
                    1
                ),
            ])
        );
        Ok(())
    }

    #[gtest]
    fn build_embedding_sort_sets_nested_num_to_score_to_i32_max() -> anyhow::Result<()> {
        let sort = EmbeddingSort {
            order: SortOrder::OrderDescending as i32,
            embedding: Some(Embedding {
                model_signature: "test_model".to_string(),
                values: vec![1.0, 0.0, 0.0],
            }),
            view_type: String::new(),
        };
        let mut search_spec = icing::SearchSpecProto::default();

        IcingMetaDatabase::build_embedding_sort(&sort, &mut search_spec)?;

        let num_to_score = search_spec
            .join_spec
            .as_deref()
            .and_then(|j| j.nested_spec.as_deref())
            .and_then(|n| n.result_spec.as_ref())
            .and_then(|r| r.num_to_score);
        assert_that!(num_to_score, some(eq(i32::MAX)));
        Ok(())
    }
}
