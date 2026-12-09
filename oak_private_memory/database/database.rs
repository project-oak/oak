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

use std::sync::Arc;

use anyhow::{Context, bail};
use external_db_client::{BlobId, ExternalDbClient};
use icing::{GetOptimizeInfoResultProto, OptimizeResultProto};
use log::info;
use prost::Message;
use prost_types::Timestamp;
use rand::Rng;
use sealed_memory_rust_proto::prelude::v1::*;
use zeroize::Zeroizing;

use crate::{
    IcingTempDir, MemoryId,
    clock::{Clock, SystemClock, system_time_to_timestamp},
    icing::{IcingMetaDatabase, PageToken},
    memory_blob_store::{MemoryBlobStore, ReencryptedMemories},
};

// Maximum size of the database (metadata blob). This can exceed the gRPC
// message size limit because streaming read/write is used for persistence.
pub const MAX_DATABASE_SIZE: usize = 512 * 1024 * 1024; // 512 MB

// Maximum gRPC decode size for non-streaming messages.
pub const MAX_GRPC_DECODE_SIZE: usize = 100 * 1024 * 1024; // 100 MB
/// A database that combines an Icing metadata index with encrypted blob
/// storage. It loads the metadata index at start, then fetches memory
/// contents from the external database on demand.
pub struct Database {
    database: IcingMetaDatabase,
    blob_store: MemoryBlobStore,
    key_derivation_info: KeyDerivationInfo,
    current_size: usize,
    max_size: usize,
    clock: Arc<dyn Clock>,
    blanket_ttl_seconds: i64,
}

impl Database {
    pub fn new(
        database: IcingMetaDatabase,
        dek: Zeroizing<Vec<u8>>,
        db_client: ExternalDbClient,
        key_derivation_info: KeyDerivationInfo,
        initial_size: usize,
        blanket_ttl_seconds: i64,
    ) -> Self {
        Self {
            database,
            blob_store: MemoryBlobStore::new(db_client, dek),
            key_derivation_info,
            current_size: initial_size,
            max_size: MAX_DATABASE_SIZE,
            clock: Arc::new(SystemClock),
            blanket_ttl_seconds,
        }
    }

    pub fn with_clock(mut self, clock: Arc<dyn Clock>) -> Self {
        self.clock = clock;
        self
    }

    pub fn with_max_size(mut self, max_size: usize) -> Self {
        self.max_size = max_size;
        self
    }

    pub fn max_size(&self) -> usize {
        self.max_size
    }

    pub fn meta_db(&mut self) -> &mut IcingMetaDatabase {
        &mut self.database
    }

    pub fn get_all_memory_and_blob_ids(&self) -> anyhow::Result<Vec<(MemoryId, BlobId)>> {
        self.database.get_all_memory_and_blob_ids()
    }

    pub fn get_pending_add_memory_blob_ids(&self) -> anyhow::Result<Vec<(MemoryId, BlobId)>> {
        self.database.get_pending_add_memory_blob_ids()
    }

    /// Copies `blob_ids` into new blobs encrypted under `new_dek` without
    /// modifying the index or source blobs.
    pub async fn reencrypt_blobs(
        &self,
        blob_ids: &[BlobId],
        new_dek: &[u8],
    ) -> anyhow::Result<ReencryptedMemories> {
        self.blob_store.reencrypt_memories(blob_ids, new_dek).await
    }

    /// Repoints each `(memory_id, old_blob_id, new_blob_id)`, attempting all
    /// entries even if some fail so a reversed call can undo partial progress,
    /// except on [`crate::icing::IndexCorrupted`], which aborts immediately.
    pub fn repoint_blobs(&mut self, repoints: &[(MemoryId, BlobId, BlobId)]) -> anyhow::Result<()> {
        self.database.ensure_healthy()?;
        let mut errors = Vec::new();
        for (memory_id, old_blob_id, new_blob_id) in repoints {
            if let Err(e) = self.database.repoint_blob(memory_id, old_blob_id, new_blob_id) {
                if e.is::<crate::icing::IndexCorrupted>() {
                    return Err(e);
                }
                errors.push(format!("{memory_id} ({old_blob_id} -> {new_blob_id}): {e:#}"));
            }
        }
        if !errors.is_empty() {
            bail!("repoint_blobs failed for {} memory(s): {}", errors.len(), errors.join("; "));
        }
        Ok(())
    }

    pub async fn delete_blobs(&mut self, blob_ids: &[BlobId]) -> anyhow::Result<()> {
        self.blob_store.delete_memories(blob_ids).await
    }

    pub fn set_dek(&mut self, new_dek: Zeroizing<Vec<u8>>) {
        self.blob_store.set_dek(new_dek);
    }

    pub fn key_derivation_info(&self) -> &KeyDerivationInfo {
        &self.key_derivation_info
    }

    /// Returns true if Icing has reported `WARNING_DATA_LOSS` or `INTERNAL`,
    /// latching this database against further reads, mutations, optimization,
    /// rebases, and export.
    pub fn is_corrupted(&self) -> bool {
        self.database.is_corrupted()
    }

    /// Returns [`crate::icing::IndexCorrupted`] if Icing has reported
    /// `WARNING_DATA_LOSS` or `INTERNAL` on this database.
    pub fn ensure_healthy(&self) -> anyhow::Result<()> {
        self.database.ensure_healthy()
    }

    pub fn export(&self) -> anyhow::Result<UserDb> {
        let icing_db = self.database.export()?;
        Ok(UserDb {
            encrypted_info: Some(EncryptedUserInfo { icing_db: Some(icing_db) }),
            plaintext_info: Some(PlainTextUserInfo {
                key_derivation_info: Some(self.key_derivation_info.clone()),
                wrapped_dek: None,
            }),
        })
    }

    pub fn optimize(&mut self) -> anyhow::Result<OptimizeResultProto> {
        self.database.optimize()
    }

    pub fn get_optimize_info(&self) -> anyhow::Result<GetOptimizeInfoResultProto> {
        self.database.get_optimize_info()
    }

    /// Returns true if the cached database contains content that doesnt exist
    /// in durable storage, and should be written back.
    pub fn changed(&self) -> bool {
        self.database.needs_writeback()
    }

    /// Clear the mutation log after the database has been successfully
    /// persisted.
    pub fn mark_persisted(&mut self) {
        self.database.mark_persisted();
    }

    /// Rebases the database onto `new_blob` under `conflict_policy`.
    ///
    /// * [`crate::icing::ConflictPolicy::Rebase`] (default): replays all
    ///   pending mutations onto `new_blob`, overwriting colliding entries.
    /// * [`crate::icing::ConflictPolicy::FailOnWriteConflict`]: if any pending
    ///   mutation conflicts with `new_blob`, all pending mutations are
    ///   discarded, `self.database` is reset to `new_blob`, and
    ///   [`crate::icing::WriteConflict`] (`Err(conflict)`) is returned so
    ///   callers can keep the session open at the latest snapshot and retry.
    ///
    /// # Errors
    ///
    /// Returns an error if importing `new_blob`, querying the Icing index, or
    /// exporting the updated database fails.
    pub fn rebase(
        &mut self,
        new_blob: &[u8],
        conflict_policy: crate::icing::ConflictPolicy,
    ) -> anyhow::Result<Result<usize, crate::icing::WriteConflict>> {
        let tempdir = IcingTempDir::new("pm-rebase");
        let (new_db, outcome) = IcingMetaDatabase::import_with_changes(
            tempdir,
            new_blob,
            &self.database,
            conflict_policy,
        )?;
        // Export before swapping `self.database` so size calculation cannot
        // leave `self.database` and `self.current_size` out of sync on error.
        let icing_db = new_db.export()?;
        self.database = new_db;
        self.current_size = icing_db.encoded_len();
        // This doesn't account for cached memories not in the new blob, but
        // they should be few.
        Ok(outcome)
    }

    fn add_memory_id(&mut self, memory: &mut Memory) {
        if memory.id.is_empty() {
            memory.id = rand::rng().random::<u64>().to_string();
        }
    }

    fn add_llm_view_ids(&mut self, memory: &mut Memory) {
        if let Some(views) = memory.views.as_mut() {
            for view in views.llm_views.iter_mut() {
                if view.id.is_empty() {
                    view.id = rand::rng().random::<u64>().to_string();
                }
            }
        }
    }

    fn add_text_view_ids(&mut self, memory: &mut Memory) {
        if let Some(text_views) = memory.text_views.as_mut() {
            for view in text_views.text_views.iter_mut() {
                if view.id.is_empty() {
                    view.id = rand::rng().random::<u64>().to_string();
                }
            }
        }
    }

    fn add_created_timestamp(&mut self, memory: &mut Memory) {
        memory.created_timestamp = Some(system_time_to_timestamp(self.clock.now()));
    }

    pub fn calculate_coarsened_blanket_ttl(&self) -> Timestamp {
        crate::clock::calculate_coarsened_blanket_ttl(self.clock.as_ref(), self.blanket_ttl_seconds)
    }

    pub async fn add_memory(&mut self, mut memory: Memory) -> anyhow::Result<MemoryId> {
        let size = self.prepare_memory(&mut memory)?;
        let blob_id = self.blob_store.add_memory(&memory).await?;
        self.index_memory(&memory, blob_id, size)
    }

    /// Batch-add multiple memories. Prepares each memory individually (fast),
    /// writes blobs in a single batch RPC (slow), then indexes each in Icing
    /// (fast). Returns a Vec of results in the same order as input.
    pub async fn add_memories(
        &mut self,
        mut memories: Vec<Memory>,
    ) -> Vec<anyhow::Result<MemoryId>> {
        // Prepare each memory (assign IDs, validate size). Track per-item
        // results so we can skip failed ones in the batch blob write.
        let mut prep_results: Vec<Result<usize, anyhow::Error>> =
            Vec::with_capacity(memories.len());

        for memory in &mut memories {
            prep_results.push(self.prepare_memory(memory));
        }

        // Collect only successfully prepared memories for the batch blob write.
        let valid_memories: Vec<&Memory> = memories
            .iter()
            .zip(prep_results.iter())
            .filter(|(_, r)| r.is_ok())
            .map(|(m, _)| m)
            .collect();

        let blob_ids = match self.blob_store.add_memories(&valid_memories).await {
            Ok(ids) => ids,
            Err(e) => {
                return memories
                    .iter()
                    .map(|_| Err(anyhow::anyhow!("batch blob write failed: {e}")))
                    .collect();
            }
        };

        // Index each valid memory in Icing.
        let mut blob_id_iter = blob_ids.into_iter();
        let mut results = Vec::with_capacity(memories.len());

        for (memory, prep) in memories.into_iter().zip(prep_results) {
            match prep {
                Err(e) => results.push(Err(e)),
                Ok(size) => {
                    let blob_id = blob_id_iter.next().unwrap();
                    results.push(self.index_memory(&memory, blob_id, size));
                }
            }
        }

        results
    }

    /// Prepares a memory for insertion: assigns IDs, timestamps, and validates
    /// size. Returns the Icing size on success.
    fn prepare_memory(&mut self, memory: &mut Memory) -> anyhow::Result<usize> {
        self.database.ensure_healthy()?;
        self.add_memory_id(memory);
        self.add_llm_view_ids(memory);
        self.add_text_view_ids(memory);
        self.add_created_timestamp(memory);

        let size = crate::icing::calculate_memory_icing_size(memory)?;

        if self.current_size + size > self.max_size {
            bail!(
                "Database size limit exceeded: current {}, additional {}, limit {}",
                self.current_size,
                size,
                self.max_size
            );
        }

        Ok(size)
    }

    /// Indexes a prepared memory in Icing and updates the size tracker.
    fn index_memory(
        &mut self,
        memory: &Memory,
        blob_id: BlobId,
        size: usize,
    ) -> anyhow::Result<MemoryId> {
        self.meta_db().add_memory(memory, blob_id)?;
        self.current_size += size;
        Ok(memory.id.clone())
    }

    pub async fn get_memories_by_tag(
        &self,
        tag: &str,
        result_mask: &Option<ResultMask>,
        page_size: i32,
        page_token: PageToken,
    ) -> anyhow::Result<(Vec<Memory>, PageToken)> {
        let (all_blob_ids, next_page_token) =
            self.database.get_memories_by_tag(tag, page_size, page_token)?;

        if all_blob_ids.is_empty() {
            return Ok((Vec::new(), PageToken::Start));
        }

        let mut memories = self.blob_store.get_memories_by_blob_ids(&all_blob_ids).await?;
        Self::apply_mask_to_memories(&mut memories, result_mask);

        Ok((memories, next_page_token))
    }

    pub async fn get_memory_by_id(
        &self,
        id: MemoryId,
        result_mask: &Option<ResultMask>,
    ) -> anyhow::Result<Option<Memory>> {
        if let Some(blob_id) = self.database.get_blob_id_by_memory_id(id.clone())? {
            self.blob_store.get_memory_by_blob_id(&blob_id).await.map(|mut m| {
                Self::apply_mask_to_memory(&mut m, result_mask);
                Some(m)
            })
        } else {
            Ok(None)
        }
    }

    /// Returns memories for the given IDs.
    /// Memories can be returned in an arbitrary order.
    /// If any memory is not found, it will be skipped and its ID collected in
    /// the second return value.
    pub async fn get_memories_by_id(
        &self,
        ids: Vec<MemoryId>,
        result_mask: &Option<ResultMask>,
    ) -> anyhow::Result<(Vec<Memory>, Vec<MemoryId>)> {
        let mut found_blob_ids: Vec<BlobId> = Vec::new();
        let mut not_found_ids: Vec<MemoryId> = Vec::new();

        for id in ids {
            match self.database.get_blob_id_by_memory_id(id.clone())? {
                Some(blob_id) => found_blob_ids.push(blob_id),
                None => not_found_ids.push(id),
            }
        }

        let mut memories = self.blob_store.get_memories_by_blob_ids(&found_blob_ids).await?;
        Self::apply_mask_to_memories(&mut memories, result_mask);

        Ok((memories, not_found_ids))
    }

    pub async fn get_memory_by_name(
        &self,
        name: &str,
        result_mask: &Option<ResultMask>,
    ) -> anyhow::Result<Option<Memory>> {
        if let Some(blob_id) = self.database.get_memory_by_name(name)? {
            self.blob_store.get_memory_by_blob_id(&blob_id).await.map(|mut m| {
                Self::apply_mask_to_memory(&mut m, result_mask);
                Some(m)
            })
        } else {
            Ok(None)
        }
    }

    pub async fn reset_memory(&mut self) -> anyhow::Result<()> {
        let all_memory_ids = self.meta_db().get_all_memory_ids()?;
        if !all_memory_ids.is_empty() {
            self.delete_memories(all_memory_ids).await?;
        }
        self.meta_db().reset()?;
        // Recalculate size based on the empty Icing DB
        let empty_icing_db = self.database.export()?;
        self.current_size = empty_icing_db.encoded_len();
        Ok(())
    }

    /// Search API v2 entry point: delegates to
    /// `IcingMetaDatabase::search_memories`.
    pub async fn search_memories(
        &self,
        request: SearchMemoriesRequest,
    ) -> anyhow::Result<(Vec<Memory>, PageToken)> {
        let (search_results, next_page_token) = self.database.search_memories(&request)?;

        if search_results.items.is_empty() {
            return Ok((Vec::new(), next_page_token));
        }

        let blob_ids: Vec<BlobId> =
            search_results.items.iter().map(|item| item.blob_id.clone()).collect();
        let mut memories = self.blob_store.get_memories_by_blob_ids(&blob_ids).await?;
        Self::apply_mask_to_memories(&mut memories, &request.result_mask);

        Ok((memories, next_page_token))
    }

    pub async fn clean_expired_memories(&mut self) -> anyhow::Result<u64> {
        let mut current_token = PageToken::Start;
        let mut num_cleaned_memories: u64 = 0;

        loop {
            let (memory_ids, next_token) =
                self.meta_db().get_expired_memories_ids(100, current_token)?;
            info!("Deleting {} expired memories.", memory_ids.len());
            self.meta_db().delete_expired_memories(&memory_ids)?;
            num_cleaned_memories += memory_ids.len() as u64;

            if next_token == PageToken::Start {
                break;
            }
            current_token = next_token;
        }

        Ok(num_cleaned_memories)
    }

    pub fn get_database_metrics(&self) -> anyhow::Result<GetDatabaseMetricsResponse> {
        let (memory_count, llm_view_count) = self.database.get_document_counts()?;
        Ok(GetDatabaseMetricsResponse {
            memory_info: Some(get_database_metrics_response::MemoryInfo {
                memory_count,
                llm_view_count,
            }),
            storage_info: Some(get_database_metrics_response::StorageInfo {
                total_storage_bytes: self.current_size as i64,
            }),
        })
    }

    pub async fn delete_memories(&mut self, ids: Vec<MemoryId>) -> anyhow::Result<Vec<MemoryId>> {
        // Blob ID lookup and mutation log recording happen inside
        // IcingMetaDatabase::delete_memories. The blob IDs are stored in
        // the mutation log so they can be flushed after persistence.
        let not_found_ids = self.meta_db().delete_memories(&ids)?;
        Ok(not_found_ids)
    }

    /// Execute all pending blob soft-deletes against external storage.
    ///
    /// Call this **after** the Icing index has been successfully persisted.
    /// The pending deletes are derived from the Icing mutation log.
    /// Returns the number of blobs that were requested for deletion.
    pub async fn flush_pending_blob_deletes(&mut self) -> anyhow::Result<usize> {
        let blob_ids = self.database.pending_blob_deletes();
        if blob_ids.is_empty() {
            return Ok(0);
        }
        let count = blob_ids.len();
        info!("flushing {count} pending blob deletes");
        self.blob_store
            .delete_memories(&blob_ids)
            .await
            .context("flushing pending blob deletes")?;
        Ok(count)
    }

    #[allow(deprecated)]
    // Helper function to apply the result mask to a single Memory object.
    fn apply_mask_to_memory(memory: &mut Memory, mask: &Option<ResultMask>) {
        if let Some(mask) = mask {
            // include_fields is not empty, so it acts as an "only include
            // these" list.
            if !mask.include_fields.contains(&(MemoryField::Id as i32)) {
                memory.id.clear();
            }
            if !mask.include_fields.contains(&(MemoryField::Tags as i32)) {
                memory.tags.clear();
            }
            if !mask.include_fields.contains(&(MemoryField::CreatedTimestamp as i32)) {
                memory.created_timestamp = None;
            }
            if !mask.include_fields.contains(&(MemoryField::EventTimestamp as i32)) {
                memory.event_timestamp = None;
            }
            if !mask.include_fields.contains(&(MemoryField::ExpirationTimestamp as i32)) {
                memory.expiration_timestamp = None;
            }
            if !mask.include_fields.contains(&(MemoryField::Views as i32)) {
                memory.views = None;
            }
            if !mask.include_fields.contains(&(MemoryField::TextViews as i32)) {
                memory.text_views = None;
            }

            if !mask.include_fields.contains(&(MemoryField::Content as i32)) {
                memory.content = None;
            } else if !mask.include_content_fields.is_empty()
                && let Some(content_struct) = memory.content.as_mut()
            {
                // Filter the 'contents' map based on 'include_content_fields'.
                content_struct.contents.retain(|key, _| mask.include_content_fields.contains(key));
            }
        }
    }

    fn apply_mask_to_memories<'a>(
        memories: impl IntoIterator<Item = &'a mut Memory>,
        mask: &Option<ResultMask>,
    ) {
        if mask.is_none() {
            return;
        }

        for memory in memories.into_iter() {
            Self::apply_mask_to_memory(memory, mask)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::{collections::HashMap, time::SystemTime};

    use sealed_memory_rust_proto::{
        oak::private_memory::{LlmView, LlmViews, TextView, TextViews},
        prelude::v1::{Memory, MemoryContent, MemoryField, MemoryValue, ResultMask},
    };

    use super::*;
    use crate::icing::{ConflictPolicy, IcingDatabaseConfig, WriteConflict};

    #[allow(deprecated)]
    fn create_memory_for_mask_test() -> Memory {
        Memory {
            id: "test_id".to_string(),
            name: String::default(),
            tags: vec!["tag1".to_string(), "tag2".to_string()],
            content: Some(MemoryContent {
                contents: HashMap::from([
                    ("key1".to_string(), MemoryValue::default()),
                    ("key2".to_string(), MemoryValue::default()),
                ]),
            }),
            created_timestamp: Some(prost_types::Timestamp::default()),
            event_timestamp: Some(prost_types::Timestamp::default()),
            expiration_timestamp: Some(prost_types::Timestamp::default()),
            views: Some(LlmViews { llm_views: vec![LlmView::default()] }),
            text_views: Some(TextViews { text_views: vec![TextView::default()] }),
            source: None,
        }
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_no_mask() {
        let mut memory = create_memory_for_mask_test();
        let original_memory = memory.clone();
        Database::apply_mask_to_memory(&mut memory, &None);
        assert_eq!(memory, original_memory);
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_include_id() {
        let mut memory = create_memory_for_mask_test();
        let mask =
            Some(ResultMask { include_fields: vec![MemoryField::Id as i32], ..Default::default() });
        Database::apply_mask_to_memory(&mut memory, &mask);
        assert_eq!(memory.id, "test_id");
        assert!(memory.tags.is_empty());
        assert!(memory.content.is_none());
        assert!(memory.created_timestamp.is_none());
        assert!(memory.event_timestamp.is_none());
        assert!(memory.expiration_timestamp.is_none());
        assert!(memory.views.is_none());
        assert!(memory.text_views.is_none());
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_include_tags() {
        let mut memory = create_memory_for_mask_test();
        let mask = Some(ResultMask {
            include_fields: vec![MemoryField::Tags as i32],
            ..Default::default()
        });
        Database::apply_mask_to_memory(&mut memory, &mask);
        assert!(memory.id.is_empty());
        assert_eq!(memory.tags, vec!["tag1".to_string(), "tag2".to_string()]);
        assert!(memory.content.is_none());
        assert!(memory.created_timestamp.is_none());
        assert!(memory.event_timestamp.is_none());
        assert!(memory.expiration_timestamp.is_none());
        assert!(memory.views.is_none());
        assert!(memory.text_views.is_none());
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_include_content() {
        let mut memory = create_memory_for_mask_test();
        let mask = Some(ResultMask {
            include_fields: vec![MemoryField::Content as i32],
            include_content_fields: vec!["key1".to_string()],
        });
        Database::apply_mask_to_memory(&mut memory, &mask);
        assert!(memory.id.is_empty());
        assert!(memory.tags.is_empty());
        assert!(memory.content.is_some());
        assert_eq!(memory.content.unwrap().contents.len(), 1);
        assert!(memory.created_timestamp.is_none());
        assert!(memory.event_timestamp.is_none());
        assert!(memory.expiration_timestamp.is_none());
        assert!(memory.views.is_none());
        assert!(memory.text_views.is_none());
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_include_timestamps() {
        let mut memory = create_memory_for_mask_test();
        let mask = Some(ResultMask {
            include_fields: vec![
                MemoryField::CreatedTimestamp as i32,
                MemoryField::EventTimestamp as i32,
                MemoryField::ExpirationTimestamp as i32,
            ],
            ..Default::default()
        });
        Database::apply_mask_to_memory(&mut memory, &mask);
        assert!(memory.id.is_empty());
        assert!(memory.tags.is_empty());
        assert!(memory.content.is_none());
        assert!(memory.created_timestamp.is_some());
        assert!(memory.event_timestamp.is_some());
        assert!(memory.expiration_timestamp.is_some());
        assert!(memory.views.is_none());
        assert!(memory.text_views.is_none());
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_include_views() {
        let mut memory = create_memory_for_mask_test();
        let mask = Some(ResultMask {
            include_fields: vec![MemoryField::Views as i32],
            ..Default::default()
        });
        Database::apply_mask_to_memory(&mut memory, &mask);
        assert!(memory.id.is_empty());
        assert!(memory.tags.is_empty());
        assert!(memory.content.is_none());
        assert!(memory.created_timestamp.is_none());
        assert!(memory.event_timestamp.is_none());
        assert!(memory.expiration_timestamp.is_none());
        assert!(memory.views.is_some());
        assert!(memory.text_views.is_none());
    }

    #[test]
    #[allow(deprecated)]
    fn test_apply_mask_to_memory_include_text_views() {
        let mut memory = create_memory_for_mask_test();
        let mask = Some(ResultMask {
            include_fields: vec![MemoryField::TextViews as i32],
            ..Default::default()
        });
        Database::apply_mask_to_memory(&mut memory, &mask);
        assert!(memory.id.is_empty());
        assert!(memory.tags.is_empty());
        assert!(memory.content.is_none());
        assert!(memory.created_timestamp.is_none());
        assert!(memory.event_timestamp.is_none());
        assert!(memory.expiration_timestamp.is_none());
        assert!(memory.views.is_none());
        assert!(memory.text_views.is_some());
    }

    #[tokio::test]
    async fn test_repoint_blobs_attempts_all_and_reports_all_errors() {
        use crate::icing::IcingDatabaseConfig;
        let icing_db = IcingMetaDatabase::new(IcingDatabaseConfig {
            base_dir: IcingTempDir::new("repoint-test-"),
            enable_int8_embedding: true,
        })
        .unwrap();
        let channel = tonic::transport::Channel::from_static("http://[::1]:50051").connect_lazy();
        let mut db = Database::new(
            icing_db,
            Zeroizing::new(vec![0u8; 32]),
            ExternalDbClient::new(channel),
            KeyDerivationInfo::default(),
            0,
            0,
        );
        db.meta_db()
            .add_memory(&Memory { id: "valid".to_string(), ..Default::default() }, "b1".into())
            .unwrap();

        let err = db
            .repoint_blobs(&[
                ("missing_1".into(), "x".into(), "y".into()),
                ("valid".into(), "b1".into(), "b2".into()),
                ("missing_2".into(), "x".into(), "y".into()),
            ])
            .unwrap_err()
            .to_string();

        assert!(err.contains("missing_1"), "{err}");
        assert!(err.contains("missing_2"), "{err}");
        assert_eq!(db.get_all_memory_and_blob_ids().unwrap(), vec![("valid".into(), "b2".into())]);
    }

    fn test_db_from_meta(meta: IcingMetaDatabase) -> anyhow::Result<Database> {
        let initial_size = meta.export()?.encoded_len();
        let channel = tonic::transport::Endpoint::from_static("http://[::1]:0").connect_lazy();
        let client = ExternalDbClient::new(channel);
        Ok(Database::new(
            meta,
            Zeroizing::new(vec![0u8; 32]),
            client,
            KeyDerivationInfo::default(),
            initial_size,
            0,
        ))
    }

    fn test_icing_config() -> IcingDatabaseConfig {
        IcingDatabaseConfig {
            base_dir: IcingTempDir::new("db-test-"),
            enable_int8_embedding: false,
        }
    }

    #[tokio::test]
    async fn database_rebase_discards_mutations_and_resets_to_head() -> anyhow::Result<()> {
        let mut base_meta = IcingMetaDatabase::new(test_icing_config())?;
        base_meta.add_memory(
            &Memory { id: "base_1".into(), name: "base.name".into(), ..Default::default() },
            "blob_base_1".into(),
        )?;
        let base_bytes = base_meta.export()?.encode_to_vec();

        // Session A commits `shared.name` and a disjoint memory in head.
        let mut head_meta = IcingMetaDatabase::import(base_bytes.as_slice(), test_icing_config())?;
        head_meta.add_memory(
            &Memory { id: "head_named".into(), name: "shared.name".into(), ..Default::default() },
            "blob_head_named".into(),
        )?;
        let head_bytes = head_meta.export()?.encode_to_vec();
        let head_expected_size = head_meta.export()?.encoded_len();

        // Session B stages an unrelated memory, a delete, and a conflicting
        // named memory.
        let session_meta = IcingMetaDatabase::import(base_bytes.as_slice(), test_icing_config())?;
        let mut session_db = test_db_from_meta(session_meta)?;
        session_db.meta_db().add_memory(
            &Memory { id: "local_only".into(), ..Default::default() },
            "blob_local_only".into(),
        )?;
        session_db.meta_db().delete_memories(&["base_1".to_string()])?;
        session_db.meta_db().add_memory(
            &Memory { id: "local_named".into(), name: "shared.name".into(), ..Default::default() },
            "blob_local_named".into(),
        )?;
        assert!(session_db.changed());

        let outcome = session_db.rebase(&head_bytes, ConflictPolicy::FailOnWriteConflict)?;
        assert_eq!(
            outcome,
            Err(WriteConflict::new("a memory named shared.name was concurrently created"))
        );
        assert!(!session_db.changed());
        assert!(session_db.meta_db().pending_blob_deletes().is_empty());
        assert_eq!(
            session_db.get_database_metrics()?.storage_info.unwrap().total_storage_bytes,
            head_expected_size as i64
        );
        assert_eq!(
            session_db.meta_db().get_blob_id_by_memory_id("base_1".into())?,
            Some("blob_base_1".into())
        );
        assert_eq!(
            session_db.meta_db().get_memory_by_name("shared.name")?,
            Some("blob_head_named".into())
        );
        assert_eq!(session_db.meta_db().get_blob_id_by_memory_id("local_only".into())?, None);
        Ok(())
    }

    #[tokio::test]
    async fn database_clean_expired_memories_preserves_concurrent_update_on_rebase()
    -> anyhow::Result<()> {
        let past = SystemTime::now() - std::time::Duration::from_secs(3600);
        let future = SystemTime::now() + std::time::Duration::from_secs(3600);

        let mut base_meta = IcingMetaDatabase::new(test_icing_config())?;
        base_meta.add_memory(
            &Memory {
                id: "expiring_updated".into(),
                expiration_timestamp: Some(system_time_to_timestamp(past)),
                ..Default::default()
            },
            "blob_old_updated".into(),
        )?;
        base_meta.add_memory(
            &Memory {
                id: "expiring_stale".into(),
                expiration_timestamp: Some(system_time_to_timestamp(past)),
                ..Default::default()
            },
            "blob_old_stale".into(),
        )?;
        let base_bytes = base_meta.export()?.encode_to_vec();

        // Head extends TTL of `expiring_updated`.
        let mut head_meta = IcingMetaDatabase::import(base_bytes.as_slice(), test_icing_config())?;
        head_meta.add_memory(
            &Memory {
                id: "expiring_updated".into(),
                expiration_timestamp: Some(system_time_to_timestamp(future)),
                ..Default::default()
            },
            "blob_extended".into(),
        )?;
        let head_bytes = head_meta.export()?.encode_to_vec();

        // Session runs expired cleanup and adds a new memory.
        let session_meta = IcingMetaDatabase::import(base_bytes.as_slice(), test_icing_config())?;
        let mut session_db = test_db_from_meta(session_meta)?;
        assert_eq!(session_db.clean_expired_memories().await?, 2);
        session_db.meta_db().add_memory(
            &Memory { id: "new_mem".into(), ..Default::default() },
            "blob_new".into(),
        )?;

        let outcome = session_db.rebase(&head_bytes, ConflictPolicy::FailOnWriteConflict)?;
        assert_eq!(outcome, Ok(0));
        assert_eq!(
            session_db.meta_db().get_blob_id_by_memory_id("expiring_updated".into())?,
            Some("blob_extended".into())
        );
        assert_eq!(session_db.meta_db().get_blob_id_by_memory_id("expiring_stale".into())?, None);
        assert_eq!(session_db.meta_db().pending_blob_deletes(), vec!["blob_old_stale".to_string()]);
        Ok(())
    }
}
