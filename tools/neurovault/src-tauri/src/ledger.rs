use chrono::Utc;
use rusqlite::{params, Connection, OptionalExtension};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use uuid::Uuid;

pub const GENESIS_HASH: &str = "0000000000000000000000000000000000000000000000000000000000000000";

/// 8 anatomical lobes matching `scripts/brain-mesh/sample_brain.py`.
pub const LOBE_NAMES: [&str; 8] = [
    "Prefrontal",
    "Frontal",
    "Parietal",
    "Occipital",
    "Temporal",
    "Limbic",
    "Cerebellum",
    "Brainstem",
];

/// Strictly separated speaker attribution so AI output is never mixed with human words.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SpeakerRole {
    Human,
    Assistant,
    ThirdParty,
}

impl SpeakerRole {
    pub fn as_str(&self) -> &'static str {
        match self {
            SpeakerRole::Human => "human",
            SpeakerRole::Assistant => "assistant",
            SpeakerRole::ThirdParty => "third_party",
        }
    }

    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "human" | "user" => Ok(SpeakerRole::Human),
            "assistant" | "ai" | "noether" => Ok(SpeakerRole::Assistant),
            "third_party" | "thirdparty" | "system" | "external" => Ok(SpeakerRole::ThirdParty),
            other => Err(format!("invalid speaker_role {:?}", other)),
        }
    }
}

/// Immutable hash-chained memory entry stored in SQLite and exported as plain Markdown.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Entry {
    pub seq: i64,
    pub id: String,
    pub timestamp_utc: String,
    pub speaker_role: SpeakerRole,
    pub source: String,
    pub title: String,
    pub content: String,
    pub parent_version_id: Option<String>,
    pub tags: Vec<String>,
    pub lobe_id: u8,
    pub prev_hash: String,
    pub entry_hash: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NewEntry {
    pub speaker_role: SpeakerRole,
    pub source: String,
    pub title: String,
    pub content: String,
    pub parent_version_id: Option<String>,
    pub tags: Vec<String>,
    pub lobe_id: Option<u8>,
    pub timestamp_utc: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Edge {
    pub src_id: String,
    pub dst_id: String,
    pub kind: String,
    pub weight: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SearchQuery {
    pub query: String,
    pub speaker_role: Option<SpeakerRole>,
    pub source: Option<String>,
    pub date_from: Option<String>,
    pub date_to: Option<String>,
    pub limit: Option<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChainReport {
    pub valid: bool,
    pub entries_checked: usize,
    pub head_hash: String,
    pub merkle_root: String,
    pub errors: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntryWithVersions {
    pub entry: Entry,
    pub versions: Vec<Entry>,
}

/// Compute SHA-256 over canonical sorted JSON of all immutable entry fields + `prev_hash`.
pub fn compute_entry_hash(entry: &Entry) -> String {
    let mut map: BTreeMap<&str, serde_json::Value> = BTreeMap::new();
    map.insert("content", serde_json::json!(entry.content));
    map.insert("id", serde_json::json!(entry.id));
    map.insert("lobe_id", serde_json::json!(entry.lobe_id));
    map.insert(
        "parent_version_id",
        match &entry.parent_version_id {
            Some(p) => serde_json::json!(p),
            None => serde_json::Value::Null,
        },
    );
    map.insert("prev_hash", serde_json::json!(entry.prev_hash));
    map.insert("seq", serde_json::json!(entry.seq));
    map.insert("source", serde_json::json!(entry.source));
    map.insert("speaker_role", serde_json::json!(entry.speaker_role.as_str()));
    let mut sorted_tags = entry.tags.clone();
    sorted_tags.sort();
    map.insert("tags", serde_json::json!(sorted_tags));
    map.insert("timestamp_utc", serde_json::json!(entry.timestamp_utc));
    map.insert("title", serde_json::json!(entry.title));

    let canonical = serde_json::to_vec(&map).expect("canonical JSON serialization");
    let digest = Sha256::digest(&canonical);
    hex::encode(digest)
}

/// Compute binary SHA-256 Merkle root over ordered entry hashes.
pub fn compute_merkle_root(hashes: &[String]) -> String {
    if hashes.is_empty() {
        return GENESIS_HASH.to_string();
    }
    let mut level: Vec<[u8; 32]> = hashes
        .iter()
        .map(|h| {
            let bytes = hex::decode(h).unwrap_or_default();
            if bytes.len() == 32 {
                let mut arr = [0u8; 32];
                arr.copy_from_slice(&bytes);
                arr
            } else {
                let d = Sha256::digest(h.as_bytes());
                let mut arr = [0u8; 32];
                arr.copy_from_slice(&d);
                arr
            }
        })
        .collect();

    while level.len() > 1 {
        let mut next = Vec::with_capacity((level.len() + 1) / 2);
        let mut i = 0;
        while i < level.len() {
            let left = level[i];
            let right = if i + 1 < level.len() {
                level[i + 1]
            } else {
                level[i]
            };
            let mut hasher = Sha256::new();
            hasher.update(left);
            hasher.update(right);
            let d = hasher.finalize();
            let mut arr = [0u8; 32];
            arr.copy_from_slice(&d);
            next.push(arr);
            i += 2;
        }
        level = next;
    }
    hex::encode(level[0])
}

/// Map content/source/tags to one of the 8 anatomical brain lobes.
pub fn infer_lobe_id(source: &str, tags: &[String], content: &str) -> u8 {
    let joined = format!("{} {} {}", source, tags.join(" "), content).to_ascii_lowercase();
    if joined.contains("infinite_theorem")
        || joined.contains("lean 4")
        || joined.contains("forall")
        || joined.contains("conjecture")
    {
        return 0; // Prefrontal: high-level infinite theorems & planning
    }
    if joined.contains("ramsey")
        || joined.contains("vdw")
        || joined.contains("combinat")
        || joined.contains("rado")
        || joined.contains("schur")
    {
        return 1; // Frontal: combinatorics & search
    }
    if joined.contains("sos")
        || joined.contains("poly")
        || joined.contains("algebra")
        || joined.contains("inequal")
        || joined.contains("quartic")
    {
        return 2; // Parietal: algebra & spatial math
    }
    if joined.contains("visual")
        || joined.contains("translate")
        || joined.contains("latex")
        || joined.contains("brain")
        || joined.contains("mesh")
    {
        return 3; // Occipital: visual & language translation
    }
    if joined.contains("refut")
        || joined.contains("counterexample")
        || joined.contains("failure")
        || joined.contains("memory")
        || joined.contains("error")
    {
        return 5; // Limbic: failure memory & refutation salience
    }
    if joined.contains("drat")
        || joined.contains("verify")
        || joined.contains("tcb")
        || joined.contains("cert")
        || joined.contains("kernel")
    {
        return 6; // Cerebellum: verification precision & coordination
    }
    if joined.contains("genesis")
        || joined.contains("ots")
        || joined.contains("opentimestamps")
        || joined.contains("ledger")
        || joined.contains("git")
    {
        return 7; // Brainstem: foundational chain & timestamps
    }
    4 // Temporal: living files, notes, and conversations
}

/// Apply strict owner-only permissions (0700 dirs, 0600 files) on Unix.
pub fn secure_dir(path: &Path) -> std::io::Result<()> {
    fs::create_dir_all(path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o700));
    }
    Ok(())
}

pub fn secure_file(path: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o600));
    }
    Ok(())
}

/// Thread-safe handle to NeuroVault's local SQLite FTS5 ledger + plain Markdown vault.
#[derive(Clone)]
pub struct VaultStore {
    vault_dir: PathBuf,
    conn: Arc<Mutex<Connection>>,
}

impl VaultStore {
    pub fn open(vault_dir: impl AsRef<Path>) -> Result<Self, String> {
        let vault_dir = vault_dir.as_ref().to_path_buf();
        secure_dir(&vault_dir).map_err(|e| format!("create vault dir: {}", e))?;
        let data_dir = vault_dir.join(".neurovault");
        secure_dir(&data_dir).map_err(|e| format!("create .neurovault dir: {}", e))?;
        secure_dir(&vault_dir.join("entries")).map_err(|e| format!("create entries dir: {}", e))?;
        secure_dir(&vault_dir.join("living")).map_err(|e| format!("create living dir: {}", e))?;
        secure_dir(&vault_dir.join("ots")).map_err(|e| format!("create ots dir: {}", e))?;

        let db_path = data_dir.join("vault.sqlite");
        let conn = Connection::open(&db_path).map_err(|e| format!("open sqlite: {}", e))?;
        let _ = secure_file(&db_path);

        conn.execute_batch(
            "PRAGMA journal_mode = WAL;
             PRAGMA foreign_keys = ON;
             CREATE TABLE IF NOT EXISTS entries (
                 seq INTEGER PRIMARY KEY AUTOINCREMENT,
                 id TEXT NOT NULL UNIQUE,
                 timestamp_utc TEXT NOT NULL,
                 speaker_role TEXT NOT NULL CHECK(speaker_role IN ('human','assistant','third_party')),
                 source TEXT NOT NULL,
                 title TEXT NOT NULL,
                 content TEXT NOT NULL,
                 parent_version_id TEXT,
                 tags_json TEXT NOT NULL,
                 lobe_id INTEGER NOT NULL,
                 prev_hash TEXT NOT NULL,
                 entry_hash TEXT NOT NULL
             );
             CREATE VIRTUAL TABLE IF NOT EXISTS entries_fts USING fts5(
                 id UNINDEXED,
                 title,
                 content,
                 tags,
                 source,
                 speaker_role
             );
             CREATE TABLE IF NOT EXISTS edges (
                 src_id TEXT NOT NULL,
                 dst_id TEXT NOT NULL,
                 kind TEXT NOT NULL,
                 weight REAL NOT NULL DEFAULT 1.0,
                 PRIMARY KEY (src_id, dst_id, kind)
             );
             CREATE TABLE IF NOT EXISTS living_files (
                 topic TEXT PRIMARY KEY,
                 rel_path TEXT NOT NULL,
                 updated_at TEXT NOT NULL,
                 entry_count INTEGER NOT NULL
             );
             CREATE TABLE IF NOT EXISTS token_usage (
                 id INTEGER PRIMARY KEY AUTOINCREMENT,
                 day TEXT NOT NULL,
                 month TEXT NOT NULL,
                 provider TEXT NOT NULL,
                 tokens INTEGER NOT NULL
             );",
        )
        .map_err(|e| format!("init schema: {}", e))?;
        crate::attention::init_attention_schema(&conn)?;
        crate::neuro_gate::init_cognitive_schema(&conn)?;

        Ok(Self {
            vault_dir,
            conn: Arc::new(Mutex::new(conn)),
        })
    }

    pub fn vault_dir(&self) -> &Path {
        &self.vault_dir
    }

    pub fn data_dir(&self) -> PathBuf {
        self.vault_dir.join(".neurovault")
    }

    /// Execute a closure with direct access to the SQLite connection (used by tests & OTS/AI modules).
    pub fn with_conn<T, F: FnOnce(&Connection) -> Result<T, String>>(&self, f: F) -> Result<T, String> {
        let guard = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
        f(&guard)
    }

    /// Append a new immutable hash-chained entry and write its Obsidian-compatible Markdown file.
    pub fn append_entry(&self, input: NewEntry) -> Result<Entry, String> {
        let id = Uuid::now_v7().to_string();
        let timestamp_utc = input
            .timestamp_utc
            .unwrap_or_else(|| Utc::now().to_rfc3339());
        let mut tags = input.tags;
        tags.sort();
        tags.dedup();
        let lobe_id = input
            .lobe_id
            .unwrap_or_else(|| infer_lobe_id(&input.source, &tags, &input.content))
            .min(7);

        let entry = {
            let conn = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
            if let Some(ref pid) = input.parent_version_id {
                let exists: bool = conn
                    .query_row(
                        "SELECT EXISTS(SELECT 1 FROM entries WHERE id = ?1)",
                        params![pid],
                        |r| r.get(0),
                    )
                    .map_err(|e| format!("check parent_version_id: {}", e))?;
                if !exists {
                    return Err(format!("parent_version_id {:?} does not exist", pid));
                }
            }

            let (last_seq, prev_hash, prev_lobe): (i64, String, Option<u8>) = conn
                .query_row(
                    "SELECT seq, entry_hash, lobe_id FROM entries ORDER BY seq DESC LIMIT 1",
                    [],
                    |r| {
                        let l: i64 = r.get(2)?;
                        Ok((r.get(0)?, r.get(1)?, Some(l.clamp(0, 7) as u8)))
                    },
                )
                .optional()
                .map_err(|e| format!("query head hash: {}", e))?
                .unwrap_or((0, GENESIS_HASH.to_string(), None));

            let mut e = Entry {
                seq: last_seq + 1,
                id: id.clone(),
                timestamp_utc,
                speaker_role: input.speaker_role,
                source: input.source,
                title: input.title,
                content: input.content,
                parent_version_id: input.parent_version_id,
                tags,
                lobe_id,
                prev_hash,
                entry_hash: String::new(),
            };
            e.entry_hash = compute_entry_hash(&e);

            let tags_json = serde_json::to_string(&e.tags).map_err(|err| err.to_string())?;
            conn.execute(
                "INSERT INTO entries (seq, id, timestamp_utc, speaker_role, source, title, content, parent_version_id, tags_json, lobe_id, prev_hash, entry_hash)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12)",
                params![
                    e.seq,
                    e.id,
                    e.timestamp_utc,
                    e.speaker_role.as_str(),
                    e.source,
                    e.title,
                    e.content,
                    e.parent_version_id,
                    tags_json,
                    e.lobe_id as i64,
                    e.prev_hash,
                    e.entry_hash
                ],
            )
            .map_err(|err| format!("insert entry: {}", err))?;

            conn.execute(
                "INSERT INTO entries_fts (id, title, content, tags, source, speaker_role)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
                params![
                    e.id,
                    e.title,
                    e.content,
                    e.tags.join(" "),
                    e.source,
                    e.speaker_role.as_str()
                ],
            )
            .map_err(|err| format!("insert fts: {}", err))?;

            if let Some(ref pid) = e.parent_version_id {
                conn.execute(
                    "INSERT OR IGNORE INTO edges (src_id, dst_id, kind, weight) VALUES (?1, ?2, 'version_of', 1.0)",
                    params![e.id, pid],
                )
                .map_err(|err| format!("insert version edge: {}", err))?;
            }

            // Automatically link explicit wiki citations [[<uuid>]] found in content.
            for cited in extract_citations(&e.content) {
                let exists: bool = conn
                    .query_row(
                        "SELECT EXISTS(SELECT 1 FROM entries WHERE id = ?1)",
                        params![cited],
                        |r| r.get(0),
                    )
                    .unwrap_or(false);
                if exists && cited != e.id {
                    let _ = conn.execute(
                        "INSERT OR IGNORE INTO edges (src_id, dst_id, kind, weight) VALUES (?1, ?2, 'cites', 1.0)",
                        params![e.id, cited],
                    );
                }
            }
            // Mandatory cognitive gate: EVERY entry passes through AuDHD + HSP analysis & Caudal attention memory.
            crate::neuro_gate::process_ingress(&conn, &e, prev_lobe)?;
            e
        };

        self.write_entry_markdown(&entry)?;
        Ok(entry)
    }

    pub fn get_cognitive_trace(&self, entry_id: &str) -> Result<Option<crate::neuro_gate::CognitiveTrace>, String> {
        self.with_conn(|c| crate::neuro_gate::load_trace(c, entry_id))
    }

    pub fn get_profile(&self) -> Result<crate::neuro_gate::CognitiveProfile, String> {
        self.with_conn(crate::neuro_gate::load_profile)
    }

    pub fn set_profile(&self, profile: &crate::neuro_gate::CognitiveProfile) -> Result<(), String> {
        self.with_conn(|c| crate::neuro_gate::save_profile(c, profile))
    }

    /// Create an immutable edited version referencing `parent_id` (original entry stays untouched).
    pub fn edit_entry(&self, parent_id: &str, new_title: Option<String>, new_content: String, new_tags: Option<Vec<String>>) -> Result<Entry, String> {
        let prev = self
            .get_entry(parent_id, false)?
            .ok_or_else(|| format!("entry {:?} not found", parent_id))?
            .entry;
        self.append_entry(NewEntry {
            speaker_role: prev.speaker_role,
            source: prev.source,
            title: new_title.unwrap_or(prev.title),
            content: new_content,
            parent_version_id: Some(parent_id.to_string()),
            tags: new_tags.unwrap_or(prev.tags),
            lobe_id: Some(prev.lobe_id),
            timestamp_utc: None,
        })
    }

    pub fn add_edge(&self, src_id: &str, dst_id: &str, kind: &str, weight: f64) -> Result<(), String> {
        let conn = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
        conn.execute(
            "INSERT OR REPLACE INTO edges (src_id, dst_id, kind, weight) VALUES (?1, ?2, ?3, ?4)",
            params![src_id, dst_id, kind, weight],
        )
        .map_err(|e| format!("insert edge: {}", e))?;
        Ok(())
    }

    /// Recompute the entire SHA-256 hash chain and report any tampering, reordering, or missing links.
    pub fn verify_chain(&self) -> Result<ChainReport, String> {
        let entries = self.list_all_entries()?;
        let mut errors = Vec::new();
        let mut expected_prev = GENESIS_HASH.to_string();
        let mut seen_ids = HashSet::new();
        let mut hashes = Vec::with_capacity(entries.len());

        for (idx, e) in entries.iter().enumerate() {
            let expected_seq = (idx as i64) + 1;
            if e.seq != expected_seq {
                errors.push(format!(
                    "entry {}: sequence mismatch (got {}, expected {})",
                    e.id, e.seq, expected_seq
                ));
            }
            if e.prev_hash != expected_prev {
                errors.push(format!(
                    "entry seq={} id={}: prev_hash mismatch (got {}, expected {})",
                    e.seq, e.id, e.prev_hash, expected_prev
                ));
            }
            if let Some(ref pid) = e.parent_version_id {
                if !seen_ids.contains(pid) {
                    errors.push(format!(
                        "entry seq={} id={}: missing parent_version_id {}",
                        e.seq, e.id, pid
                    ));
                }
            }
            let recomputed = compute_entry_hash(e);
            if e.entry_hash != recomputed {
                errors.push(format!(
                    "entry seq={} id={}: entry_hash mismatch (tampered record)",
                    e.seq, e.id
                ));
            }
            seen_ids.insert(e.id.clone());
            expected_prev = e.entry_hash.clone();
            hashes.push(e.entry_hash.clone());
        }

        Ok(ChainReport {
            valid: errors.is_empty(),
            entries_checked: entries.len(),
            head_hash: expected_prev,
            merkle_root: compute_merkle_root(&hashes),
            errors,
        })
    }

    pub fn list_all_entries(&self) -> Result<Vec<Entry>, String> {
        let conn = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
        let mut stmt = conn
            .prepare(
                "SELECT seq, id, timestamp_utc, speaker_role, source, title, content, parent_version_id, tags_json, lobe_id, prev_hash, entry_hash
                 FROM entries ORDER BY seq ASC",
            )
            .map_err(|e| format!("prepare list entries: {}", e))?;
        let rows = stmt
            .query_map([], row_to_entry)
            .map_err(|e| format!("query entries: {}", e))?;
        let mut out = Vec::new();
        for r in rows {
            out.push(r.map_err(|e| format!("read entry row: {}", e))?);
        }
        Ok(out)
    }

    pub fn list_edges(&self) -> Result<Vec<Edge>, String> {
        let conn = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
        let mut stmt = conn
            .prepare("SELECT src_id, dst_id, kind, weight FROM edges")
            .map_err(|e| format!("prepare list edges: {}", e))?;
        let rows = stmt
            .query_map([], |r| {
                Ok(Edge {
                    src_id: r.get(0)?,
                    dst_id: r.get(1)?,
                    kind: r.get(2)?,
                    weight: r.get(3)?,
                })
            })
            .map_err(|e| format!("query edges: {}", e))?;
        let mut out = Vec::new();
        for r in rows {
            out.push(r.map_err(|e| format!("read edge: {}", e))?);
        }
        Ok(out)
    }

    pub fn get_entry(&self, id: &str, include_versions: bool) -> Result<Option<EntryWithVersions>, String> {
        let conn = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
        let entry = conn
            .query_row(
                "SELECT seq, id, timestamp_utc, speaker_role, source, title, content, parent_version_id, tags_json, lobe_id, prev_hash, entry_hash
                 FROM entries WHERE id = ?1",
                params![id],
                row_to_entry,
            )
            .optional()
            .map_err(|e| format!("get entry: {}", e))?;

        let Some(entry) = entry else {
            return Ok(None);
        };
        let mut versions = Vec::new();
        if include_versions {
            let mut stmt = conn
                .prepare(
                    "SELECT seq, id, timestamp_utc, speaker_role, source, title, content, parent_version_id, tags_json, lobe_id, prev_hash, entry_hash
                     FROM entries WHERE parent_version_id = ?1 OR id = ?1 ORDER BY seq ASC",
                )
                .map_err(|e| format!("prepare versions: {}", e))?;
            let rows = stmt
                .query_map(params![id], row_to_entry)
                .map_err(|e| format!("query versions: {}", e))?;
            for r in rows {
                versions.push(r.map_err(|e| e.to_string())?);
            }
        }
        Ok(Some(EntryWithVersions { entry, versions }))
    }

    pub fn search_fts(&self, q: &SearchQuery) -> Result<Vec<Entry>, String> {
        let limit = q.limit.unwrap_or(20).clamp(1, 200) as i64;
        let conn = self.conn.lock().map_err(|_| "vault mutex poisoned".to_string())?;
        let trimmed = q.query.trim();

        let mut results = Vec::new();
        if trimmed.is_empty() {
            let mut stmt = conn
                .prepare(
                    "SELECT seq, id, timestamp_utc, speaker_role, source, title, content, parent_version_id, tags_json, lobe_id, prev_hash, entry_hash
                     FROM entries ORDER BY seq DESC LIMIT ?1",
                )
                .map_err(|e| e.to_string())?;
            let rows = stmt.query_map(params![limit * 3], row_to_entry).map_err(|e| e.to_string())?;
            for r in rows {
                results.push(r.map_err(|e| e.to_string())?);
            }
        } else {
            // Quote query tokens safely so punctuation doesn't break FTS5 MATCH syntax.
            let safe_q = trimmed
                .split_whitespace()
                .map(|w| format!("\"{}\"", w.replace('"', "")))
                .collect::<Vec<_>>()
                .join(" ");
            let mut stmt = conn
                .prepare(
                    "SELECT e.seq, e.id, e.timestamp_utc, e.speaker_role, e.source, e.title, e.content, e.parent_version_id, e.tags_json, e.lobe_id, e.prev_hash, e.entry_hash
                     FROM entries_fts f
                     JOIN entries e ON e.id = f.id
                     WHERE entries_fts MATCH ?1
                     ORDER BY rank
                     LIMIT ?2",
                )
                .map_err(|e| format!("prepare fts: {}", e))?;
            let rows = stmt
                .query_map(params![safe_q, limit * 3], row_to_entry)
                .map_err(|e| format!("query fts: {}", e))?;
            for r in rows {
                results.push(r.map_err(|e| e.to_string())?);
            }
        }

        let filtered = results
            .into_iter()
            .filter(|e| {
                if let Some(role) = q.speaker_role {
                    if e.speaker_role != role {
                        return false;
                    }
                }
                if let Some(ref src) = q.source {
                    if !src.is_empty() && !e.source.eq_ignore_ascii_case(src) {
                        return false;
                    }
                }
                if let Some(ref df) = q.date_from {
                    if !df.is_empty() && e.timestamp_utc.as_str() < df.as_str() {
                        return false;
                    }
                }
                if let Some(ref dt) = q.date_to {
                    if !dt.is_empty() && e.timestamp_utc.as_str() > dt.as_str() {
                        return false;
                    }
                }
                true
            })
            .take(limit as usize)
            .collect();

        Ok(filtered)
    }

    /// Breadth-first graph neighbor traversal up to `depth` hops.
    pub fn get_neighbors(&self, entry_id: &str, depth: usize) -> Result<Vec<Entry>, String> {
        let max_depth = depth.clamp(1, 4);
        let edges = self.list_edges()?;
        let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for ed in edges {
            adj.entry(ed.src_id.clone()).or_default().push(ed.dst_id.clone());
            adj.entry(ed.dst_id).or_default().push(ed.src_id);
        }
        let mut visited = HashSet::new();
        visited.insert(entry_id.to_string());
        let mut q = VecDeque::new();
        q.push_back((entry_id.to_string(), 0usize));
        let mut neighbor_ids = Vec::new();

        while let Some((cur, d)) = q.pop_front() {
            if d >= max_depth {
                continue;
            }
            if let Some(ns) = adj.get(&cur) {
                for nxt in ns {
                    if visited.insert(nxt.clone()) {
                        neighbor_ids.push(nxt.clone());
                        q.push_back((nxt.clone(), d + 1));
                    }
                }
            }
        }

        let mut out = Vec::with_capacity(neighbor_ids.len());
        for nid in neighbor_ids {
            if let Some(ev) = self.get_entry(&nid, false)? {
                out.push(ev.entry);
            }
        }
        Ok(out)
    }

    fn write_entry_markdown(&self, entry: &Entry) -> Result<(), String> {
        let day = entry.timestamp_utc.get(0..10).unwrap_or("undated");
        let dir = self.vault_dir.join("entries").join(day);
        secure_dir(&dir).map_err(|e| format!("create entry day dir: {}", e))?;
        let path = dir.join(format!("{}.md", entry.id));

        let tags_yaml = entry
            .tags
            .iter()
            .map(|t| format!("  - {:?}", t))
            .collect::<Vec<_>>()
            .join("\n");
        let md = format!(
            "---\nid: {:?}\nseq: {}\ntimestamp_utc: {:?}\nspeaker_role: {:?}\nsource: {:?}\nlobe: {:?}\nprev_hash: {:?}\nentry_hash: {:?}\ntags:\n{}\n---\n\n# {}\n\n{}\n",
            entry.id,
            entry.seq,
            entry.timestamp_utc,
            entry.speaker_role.as_str(),
            entry.source,
            LOBE_NAMES[entry.lobe_id as usize],
            entry.prev_hash,
            entry.entry_hash,
            if tags_yaml.is_empty() { "  []" } else { &tags_yaml },
            entry.title,
            entry.content
        );
        fs::write(&path, md).map_err(|e| format!("write markdown {:?}: {}", path, e))?;
        let _ = secure_file(&path);
        Ok(())
    }
}

fn row_to_entry(r: &rusqlite::Row<'_>) -> rusqlite::Result<Entry> {
    let role_str: String = r.get(3)?;
    let role = SpeakerRole::parse(&role_str).unwrap_or(SpeakerRole::ThirdParty);
    let tags_json: String = r.get(8)?;
    let tags: Vec<String> = serde_json::from_str(&tags_json).unwrap_or_default();
    let lobe_i64: i64 = r.get(9)?;
    Ok(Entry {
        seq: r.get(0)?,
        id: r.get(1)?,
        timestamp_utc: r.get(2)?,
        speaker_role: role,
        source: r.get(4)?,
        title: r.get(5)?,
        content: r.get(6)?,
        parent_version_id: r.get(7)?,
        tags,
        lobe_id: lobe_i64.clamp(0, 7) as u8,
        prev_hash: r.get(10)?,
        entry_hash: r.get(11)?,
    })
}

pub fn extract_citations(content: &str) -> Vec<String> {
    let re = regex::Regex::new(r"\[\[([A-Za-z0-9\-_]+)\]\]").unwrap();
    re.captures_iter(content)
        .map(|c| c[1].to_string())
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_vault() -> (PathBuf, VaultStore) {
        let dir = std::env::temp_dir().join(format!("nv_ledger_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).expect("open vault");
        (dir, store)
    }

    #[test]
    fn hash_chain_edit_versions_and_fts_search() {
        let (dir, store) = temp_vault();
        let e1 = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Human,
                source: "note".into(),
                title: "Ramsey Thought".into(),
                content: "Check R(3,3) = 6 and R(3,4) = 9 via Noether SAT".into(),
                parent_version_id: None,
                tags: vec!["ramsey".into(), "math".into()],
                lobe_id: None,
                timestamp_utc: None,
            })
            .unwrap();
        let e2 = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Assistant,
                source: "noether-vade".into(),
                title: "Noether Proof".into(),
                content: format!("Verified R(3,3) = 6 citing [[{}]]", e1.id),
                parent_version_id: None,
                tags: vec!["drat".into(), "proof".into()],
                lobe_id: None,
                timestamp_utc: None,
            })
            .unwrap();
        let e1_v2 = store
            .edit_entry(&e1.id, None, "Updated Ramsey note with Lean 4 target".into(), None)
            .unwrap();

        assert_eq!(e1_v2.parent_version_id.as_deref(), Some(e1.id.as_str()));
        let rep = store.verify_chain().unwrap();
        assert!(rep.valid, "expected valid chain: {:?}", rep.errors);
        assert_eq!(rep.entries_checked, 3);

        // Speaker separation check.
        let human_hits = store
            .search_fts(&SearchQuery {
                query: "Ramsey".into(),
                speaker_role: Some(SpeakerRole::Human),
                source: None,
                date_from: None,
                date_to: None,
                limit: Some(10),
            })
            .unwrap();
        assert_eq!(human_hits.len(), 2);

        let ai_hits = store
            .search_fts(&SearchQuery {
                query: "Ramsey".into(),
                speaker_role: Some(SpeakerRole::Assistant),
                source: None,
                date_from: None,
                date_to: None,
                limit: Some(10),
            })
            .unwrap();
        assert_eq!(ai_hits.len(), 0);

        // Neighbor check via [[citation]] and version_of edge.
        let ns = store.get_neighbors(&e1.id, 1).unwrap();
        assert!(ns.iter().any(|x| x.id == e2.id));
        assert!(ns.iter().any(|x| x.id == e1_v2.id));

        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn verify_chain_detects_tampered_content_and_role_spoofing() {
        let (dir, store) = temp_vault();
        let e1 = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Assistant,
                source: "claude".into(),
                title: "AI Response".into(),
                content: "Original assistant text".into(),
                parent_version_id: None,
                tags: vec!["chat".into()],
                lobe_id: None,
                timestamp_utc: None,
            })
            .unwrap();
        store
            .with_conn(|c| {
                c.execute(
                    "UPDATE entries SET speaker_role = 'human', content = 'Spoofed human text' WHERE id = ?1",
                    params![e1.id],
                )
                .map_err(|e| e.to_string())?;
                Ok(())
            })
            .unwrap();

        let rep = store.verify_chain().unwrap();
        assert!(!rep.valid, "tampered DB must fail verify_chain()");
        assert!(rep.errors.iter().any(|e| e.contains("tampered record")));
        let _ = fs::remove_dir_all(dir);
    }
}
