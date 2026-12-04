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

// Enclave stdout and stderr leave the TCB; see `ENCLAVE_LOGGING` in main.rs.
#![deny(clippy::dbg_macro, clippy::print_stdout, clippy::print_stderr)]

use std::{
    collections::HashSet,
    fs,
    io::Cursor,
    path::{Path, PathBuf},
};

use anyhow::{Context, Result, bail};
// Rexport the ffi functions from the bridge.
pub use icing_ffi_bridge::*;
use icing_rust_proto::icing::lib::scoring_spec_proto::ranking_strategy;
pub use icing_rust_proto::icing::lib::*;
pub use sealed_memory_rust_proto::oak::private_memory::IcingGroundTruthFiles;
use walkdir::WalkDir;

use crate::property_proto::VectorProto;

const SCHEMA_PB_PATH: &str = "schema_dir/schema.pb";
const OVERLAY_SCHEMA_PB_PATH: &str = "schema_dir/overlay_schema.pb";
const SCHEMA_STORE_HEADER_PATH: &str = "schema_dir/schema_store_header";
const DOCUMENT_LOG_PATH: &str = "document_dir/document_log_v1";

pub trait IcingGroundTruthFilesHelper {
    fn new(base_dir: &str) -> Result<Self>
    where
        Self: Sized;
    fn migrate(&self, new_path: &str) -> Result<()>;
}

impl IcingGroundTruthFilesHelper for IcingGroundTruthFiles {
    fn new(base_dir: &str) -> Result<Self> {
        let base_dir_path: PathBuf = base_dir.into();
        let base_path = base_dir_path.as_path();
        if !base_path.is_dir() {
            bail!("{} is not a valid directory", base_dir_path.display());
        }
        let schema_pb_path = base_dir_path.join(SCHEMA_PB_PATH);
        let overlay_schema_pb_path = base_dir_path.join(OVERLAY_SCHEMA_PB_PATH);
        let schema_store_header_path = base_dir_path.join(SCHEMA_STORE_HEADER_PATH);
        let document_log_path = base_dir_path.join(DOCUMENT_LOG_PATH);

        if !schema_pb_path.is_file()
            || !schema_store_header_path.is_file()
            || !document_log_path.is_file()
        {
            bail!(
                "Missing some of the required files in {}: {}, {}, {}",
                base_dir_path.display(),
                SCHEMA_PB_PATH,
                SCHEMA_STORE_HEADER_PATH,
                DOCUMENT_LOG_PATH
            );
        }

        // Read ground truth file contents.
        let schema_pb = fs::read(&schema_pb_path)
            .with_context(|| format!("reading {}", schema_pb_path.display()))?;
        let schema_store_header = fs::read(&schema_store_header_path)
            .with_context(|| format!("reading {}", schema_store_header_path.display()))?;
        let document_log = fs::read(&document_log_path)
            .with_context(|| format!("reading {}", document_log_path.display()))?;

        let overlay_schema_pb = if overlay_schema_pb_path.is_file() {
            fs::read(&overlay_schema_pb_path)
                .with_context(|| format!("reading {}", overlay_schema_pb_path.display()))?
        } else {
            vec![]
        };

        // Tar all non-ground-truth files (index, embedding index, etc.) into
        // directory_snapshot so that import can restore them without
        // rebuilding.
        let directory_snapshot =
            create_directory_snapshot(base_path).context("creating directory snapshot")?;

        Ok(Self {
            schema_pb,
            overlay_schema_pb,
            schema_store_header,
            document_log,
            directory_snapshot,
        })
    }

    /// Recreates the database files in the specified new directory path.
    ///
    /// First restores the four ground truth files (fields 1-4). Then, if
    /// `directory_snapshot` is non-empty, extracts the tar archive on top to
    /// restore index files — eliminating the need for Icing to rebuild indices
    /// on `initialize()`.
    fn migrate(&self, new_path: &str) -> Result<()> {
        let new_base_dir = PathBuf::from(new_path);

        // Ensure the target path is empty by removing it if it exists.
        if new_base_dir.exists() {
            if new_base_dir.is_dir() {
                fs::remove_dir_all(&new_base_dir).with_context(|| {
                    format!("removing existing directory {}", new_base_dir.display())
                })?;
            } else {
                fs::remove_file(&new_base_dir).with_context(|| {
                    format!("removing existing file {}", new_base_dir.display())
                })?;
            }
        }

        // Create base directory and subdirectories for ground truth files.
        create_subdir(&new_base_dir, "schema_dir")?;
        create_subdir(&new_base_dir, "document_dir")?;

        // Write ground truth files.
        write_file(&new_base_dir, SCHEMA_PB_PATH, &self.schema_pb)?;
        if !self.overlay_schema_pb.is_empty() {
            write_file(&new_base_dir, OVERLAY_SCHEMA_PB_PATH, &self.overlay_schema_pb)?;
        }
        write_file(&new_base_dir, SCHEMA_STORE_HEADER_PATH, &self.schema_store_header)?;
        write_file(&new_base_dir, DOCUMENT_LOG_PATH, &self.document_log)?;

        // Extract index files from the directory snapshot if present.
        if !self.directory_snapshot.is_empty() {
            extract_directory_snapshot(&new_base_dir, &self.directory_snapshot)
                .context("extracting directory snapshot")?;
        }

        Ok(())
    }
}

fn create_subdir(base_dir: &Path, subdir_name: &str) -> Result<()> {
    fs::create_dir_all(base_dir.join(subdir_name))
        .with_context(|| format!("Failed to create {} in {}", subdir_name, base_dir.display()))
}

fn write_file(base_dir: &Path, relative_path: &str, data: &[u8]) -> Result<()> {
    let target_path = base_dir.join(relative_path);
    fs::write(&target_path, data).with_context(|| format!("writing {}", target_path.display()))
}

/// Ground truth relative paths that are stored in dedicated proto fields and
/// excluded from the tar archive to avoid duplication.
fn ground_truth_paths() -> HashSet<&'static str> {
    HashSet::from([
        SCHEMA_PB_PATH,
        OVERLAY_SCHEMA_PB_PATH,
        SCHEMA_STORE_HEADER_PATH,
        DOCUMENT_LOG_PATH,
    ])
}

/// Creates a tar archive of all regular files in `base_dir` except the ground
/// truth files (which are stored in dedicated proto fields).
///
/// Symlinks are never followed, so the archive cannot pick up files from
/// outside `base_dir`.
fn create_directory_snapshot(base_dir: &Path) -> Result<Vec<u8>> {
    let excluded = ground_truth_paths();
    let mut builder = tar::Builder::new(Vec::new());
    builder.follow_symlinks(false);

    for entry in WalkDir::new(base_dir).into_iter() {
        let entry = entry.context("walking directory")?;
        let path = entry.path();
        // `DirEntry::file_type` describes the entry itself, not a symlink
        // target, unlike `Path::is_file`.
        if !entry.file_type().is_file() {
            continue;
        }
        let relative = path.strip_prefix(base_dir).context("stripping base dir prefix")?;
        let relative_str = relative.to_str().context("non-utf8 path")?;
        if excluded.contains(relative_str) {
            continue;
        }
        builder
            .append_path_with_name(path, relative)
            .with_context(|| format!("archiving {}", relative_str))?;
    }

    builder.finish().context("finishing tar archive")?;
    builder.into_inner().context("extracting tar bytes")
}

/// Extracts a tar archive into `target_dir`, creating parent directories as
/// needed.
///
/// The snapshot comes from untrusted storage, and `create_directory_snapshot`
/// only writes regular files, so only regular files inside `target_dir` are
/// accepted. Any other entry type (such as a symlink, hard link, or device
/// node) fails the whole extraction, because Icing or a later export could
/// otherwise read or write through it to files outside `target_dir`.
fn extract_directory_snapshot(target_dir: &Path, snapshot: &[u8]) -> Result<()> {
    let mut archive = tar::Archive::new(Cursor::new(snapshot));
    for entry in archive.entries().context("reading directory snapshot entries")? {
        let mut entry = entry.context("reading directory snapshot entry")?;
        let entry_type = entry.header().entry_type();
        let path = entry.path().context("reading directory snapshot entry path")?.into_owned();
        if !entry_type.is_file() {
            bail!(
                "directory snapshot entry {} has unsupported type {:?}",
                path.display(),
                entry_type
            );
        }
        let was_unpacked = entry
            .unpack_in(target_dir)
            .with_context(|| format!("unpacking directory snapshot entry {}", path.display()))?;
        if !was_unpacked {
            bail!("directory snapshot entry {} is outside the target directory", path.display());
        }
    }
    Ok(())
}

/// The maximum length, in bytes, of a single indexed term.
///
/// Icing uses this as the normalizer's `max_term_byte_size` (see
/// `icing-search-engine.cc`, where the normalizer is constructed), which
/// truncates terms on both the indexing and the query side. Its default is 30
/// bytes, which is small enough that two distinct values sharing a 30-byte
/// prefix collapse to the same term and a lookup for one can return the other.
///
/// This only applies to `Plain`-tokenized properties. `Verbatim` terms skip the
/// normalizer on both sides, so they are exempt — which is why the ids
/// (`memoryId`, `viewId`) are indexed `Verbatim` rather than relying on this
/// limit being large enough. See `database/SCHEMA_MIGRATION.md`.
///
/// This is deliberately well below `int32::MAX`; very large values can exhaust
/// Icing's lexicon and make indexing fail with `OUT_OF_SPACE`.
const MAX_TOKEN_LENGTH: i32 = 4096;

pub fn get_default_icing_options(base_dir: &str) -> IcingSearchEngineOptions {
    IcingSearchEngineOptions {
        enable_scorable_properties: Some(true),
        build_property_existence_metadata_hits: Some(true),
        base_dir: Some(base_dir.to_string()),
        max_token_length: Some(MAX_TOKEN_LENGTH),
        ..Default::default()
    }
}

pub fn get_default_scoring_spec() -> ScoringSpecProto {
    ScoringSpecProto {
        rank_by: Some(ranking_strategy::Code::DocumentScore.into()),
        ..Default::default()
    }
}

pub fn create_vector_proto(identifier: &str, values: &[f32]) -> VectorProto {
    VectorProto {
        model_signature: Some(identifier.to_string()),
        values: values.to_vec(), // Convert the slice to a Vec<f32>
        ..Default::default()
    }
}

/// Create a `VectorProto` with pre-quantized int8 values.
///
/// Quantizes `values` using the same algorithm as icing's internal
/// `Quantizer` class (see `icing/index/embed/quantizer.h`).
///
/// The serialized format stored in `quantized_values` is:
///
/// `[f32 float_min][f32 scale_factor][u8 × N]`
///
/// where `scale_factor = 255.0 / (max - min)` and
/// `quantized[i] = round((value[i] - float_min) * scale_factor)` clamped to
/// `[0, 255]`.
///
/// This is mutually exclusive with float `values`; when `quantized_values`
/// is set, icing uses the pre-quantized data directly without re-quantizing.
pub fn create_quantized_vector_proto(identifier: &str, values: &[f32]) -> VectorProto {
    let float_min = values.iter().cloned().fold(f32::INFINITY, f32::min);
    let float_max = values.iter().cloned().fold(f32::NEG_INFINITY, f32::max);

    // Match icing's Quantizer::Create: scale_factor = 255 / (max - min).
    // When all values are identical (max ≈ min), scale_factor = 0.
    const K_EPSILON: f32 = 1e-6;
    let scale_factor: f32 =
        if (float_max - float_min) > K_EPSILON { 255.0 / (float_max - float_min) } else { 0.0 };

    // Header: { float float_min_; float scale_factor_; } — matches
    // icing's Quantizer struct layout (memcpy-serialized, LE on x86).
    let mut quantized_bytes: Vec<u8> = Vec::with_capacity(8 + values.len());
    quantized_bytes.extend_from_slice(&float_min.to_le_bytes());
    quantized_bytes.extend_from_slice(&scale_factor.to_le_bytes());

    // Quantize each value: round((value - float_min) * scale_factor).
    for &v in values {
        let normalized: f64 = (v as f64 - float_min as f64) * scale_factor as f64;
        let quantized: f64 = normalized.round().clamp(0.0, 255.0);
        quantized_bytes.push(quantized as u8);
    }

    VectorProto {
        model_signature: Some(identifier.to_string()),
        quantized_values: Some(quantized_bytes),
        ..Default::default()
    }
}
