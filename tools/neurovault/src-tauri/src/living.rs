use crate::ledger::{secure_dir, secure_file, Entry, VaultStore};
use chrono::Utc;
use rusqlite::params;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LivingFileMeta {
    pub topic: String,
    pub rel_path: String,
    pub updated_at: String,
    pub entry_count: usize,
}

fn sanitize_slug(s: &str) -> String {
    let slug: String = s
        .to_ascii_lowercase()
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect();
    let trimmed = slug.trim_matches('-').to_string();
    if trimmed.is_empty() {
        "general".to_string()
    } else {
        trimmed
    }
}

/// Regenerate topic-level Obsidian-compatible Markdown summaries with explicit `[[entry-id]]` citations.
pub fn sync_living_files(store: &VaultStore) -> Result<Vec<LivingFileMeta>, String> {
    let entries = store.list_all_entries()?;
    let mut by_topic: BTreeMap<String, Vec<&Entry>> = BTreeMap::new();
    for e in &entries {
        if e.tags.is_empty() {
            by_topic.entry("general".to_string()).or_default().push(e);
        } else {
            for t in &e.tags {
                by_topic.entry(sanitize_slug(t)).or_default().push(e);
            }
        }
    }

    let living_dir = store.vault_dir().join("living");
    secure_dir(&living_dir).map_err(|e| format!("create living dir: {}", e))?;
    let now = Utc::now().to_rfc3339();
    let mut out = Vec::new();

    for (topic, list) in by_topic {
        let rel_path = format!("living/{}.md", topic);
        let full = store.vault_dir().join(&rel_path);
        let mut md = format!(
            "---\ntopic: {:?}\nupdated_at: {:?}\nentry_count: {}\n---\n\n# Living File: {}\n\n",
            topic,
            now,
            list.len(),
            topic
        );
        md.push_str("Synthesized topic index preserving strict speaker separation (`human` / `assistant` / `third_party`) and verifiable citations:\n\n");

        for e in &list {
            let day = e.timestamp_utc.get(0..10).unwrap_or("undated");
            let snippet: String = e.content.replace('\n', " ").chars().take(180).collect();
            md.push_str(&format!(
                "- **{}** [`{}` | `{}`] **{}** — {} (source: [[{}]])\n",
                day,
                e.speaker_role.as_str(),
                e.source,
                e.title,
                snippet,
                e.id
            ));
        }

        fs::write(&full, md).map_err(|err| format!("write living file {:?}: {}", full, err))?;
        let _ = secure_file(&full);

        store.with_conn(|c| {
            c.execute(
                "INSERT OR REPLACE INTO living_files (topic, rel_path, updated_at, entry_count) VALUES (?1, ?2, ?3, ?4)",
                params![topic, rel_path, now, list.len() as i64],
            )
            .map_err(|err| err.to_string())?;
            Ok(())
        })?;

        out.push(LivingFileMeta {
            topic,
            rel_path,
            updated_at: now.clone(),
            entry_count: list.len(),
        });
    }
    Ok(out)
}

pub fn list_living_files(store: &VaultStore) -> Result<Vec<LivingFileMeta>, String> {
    store.with_conn(|c| {
        let mut stmt = c
            .prepare("SELECT topic, rel_path, updated_at, entry_count FROM living_files ORDER BY topic ASC")
            .map_err(|e| e.to_string())?;
        let rows = stmt
            .query_map([], |r| {
                let count: i64 = r.get(3)?;
                Ok(LivingFileMeta {
                    topic: r.get(0)?,
                    rel_path: r.get(1)?,
                    updated_at: r.get(2)?,
                    entry_count: count.max(0) as usize,
                })
            })
            .map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for r in rows {
            out.push(r.map_err(|e| e.to_string())?);
        }
        Ok(out)
    })
}

/// Safely read a living file inside `<vault>/living/` (blocks path traversal).
pub fn read_living_file(store: &VaultStore, rel_path: &str) -> Result<String, String> {
    let p = Path::new(rel_path);
    for comp in p.components() {
        if matches!(comp, Component::ParentDir | Component::RootDir | Component::Prefix(_)) {
            return Err("invalid living file path (traversal forbidden)".into());
        }
    }
    let normalized = if rel_path.starts_with("living/") {
        PathBuf::from(rel_path)
    } else {
        Path::new("living").join(rel_path)
    };
    let full = store.vault_dir().join(&normalized);
    if !full.exists() {
        return Err(format!("living file {:?} not found", normalized));
    }
    fs::read_to_string(&full).map_err(|e| format!("read living file: {}", e))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ledger::{NewEntry, SpeakerRole};
    use uuid::Uuid;

    #[test]
    fn living_files_sync_and_path_traversal_blocked() {
        let dir = std::env::temp_dir().join(format!("nv_living_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).unwrap();
        let e = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Human,
                source: "note".into(),
                title: "SOS Bound".into(),
                content: "Quartic polynomial lower bound synthesized.".into(),
                parent_version_id: None,
                tags: vec!["algebra".into()],
                lobe_id: None,
                timestamp_utc: None,
            })
            .unwrap();

        let files = sync_living_files(&store).unwrap();
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].topic, "algebra");

        let body = read_living_file(&store, &files[0].rel_path).unwrap();
        assert!(body.contains(&format!("[[{}]]", e.id)));
        assert!(read_living_file(&store, "../.neurovault/vault.sqlite").is_err());

        let _ = fs::remove_dir_all(dir);
    }
}
