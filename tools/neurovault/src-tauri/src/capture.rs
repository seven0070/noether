use crate::ledger::{NewEntry, SpeakerRole, VaultStore};
use crate::noether_bridge::{import_ncore_file, import_noether_ledger, ImportSummary};
use notify::{Event, RecommendedWatcher, RecursiveMode, Watcher};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Per-source enable/disable toggles — ALL OFF by default until explicitly enabled by the user.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaptureConfig {
    pub claude_code: bool,
    pub codex_cli: bool,
    pub gemini_cli: bool,
    pub lm_studio: bool,
    pub obsidian_vault: bool,
    pub noether_workspace: bool,
    pub browser_extension: bool,
    pub watch_paths: WatchPaths,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct WatchPaths {
    pub claude_code: Option<PathBuf>,
    pub codex_cli: Option<PathBuf>,
    pub gemini_cli: Option<PathBuf>,
    pub lm_studio: Option<PathBuf>,
    pub obsidian_vault: Option<PathBuf>,
    pub noether_workspace: Option<PathBuf>,
}

/// Manages active `notify` filesystem watchers only for explicitly enabled sources.
pub struct WatcherManager {
    _watcher: Option<RecommendedWatcher>,
    pub active_sources: Vec<String>,
}

impl WatcherManager {
    pub fn start(store: VaultStore, cfg: &CaptureConfig) -> Result<Self, String> {
        let pairs: Vec<(&str, bool, &Option<PathBuf>)> = vec![
            ("claude_code", cfg.claude_code, &cfg.watch_paths.claude_code),
            ("codex_cli", cfg.codex_cli, &cfg.watch_paths.codex_cli),
            ("gemini_cli", cfg.gemini_cli, &cfg.watch_paths.gemini_cli),
            ("lm_studio", cfg.lm_studio, &cfg.watch_paths.lm_studio),
            ("obsidian_vault", cfg.obsidian_vault, &cfg.watch_paths.obsidian_vault),
            ("noether_workspace", cfg.noether_workspace, &cfg.watch_paths.noether_workspace),
        ];

        let mut active_sources = Vec::new();
        let mut to_watch: Vec<(String, PathBuf)> = Vec::new();
        for (name, enabled, path_opt) in pairs {
            if enabled {
                if let Some(p) = path_opt {
                    if p.exists() {
                        active_sources.push(name.to_string());
                        to_watch.push((name.to_string(), p.clone()));
                    }
                }
            }
        }

        if to_watch.is_empty() {
            return Ok(Self {
                _watcher: None,
                active_sources,
            });
        }

        let watch_clone = to_watch.clone();
        let mut watcher = notify::recommended_watcher(move |res: Result<Event, notify::Error>| {
            if let Ok(ev) = res {
                for path in ev.paths {
                    if !path.is_file() {
                        continue;
                    }
                    let src_name = watch_clone
                        .iter()
                        .find(|(_, root)| path.starts_with(root))
                        .map(|(n, _)| n.as_str())
                        .unwrap_or("watcher");
                    let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("");
                    match ext {
                        "md" | "txt" => {
                            if let Ok(text) = fs::read_to_string(&path) {
                                let title = path
                                    .file_stem()
                                    .and_then(|s| s.to_str())
                                    .unwrap_or("note")
                                    .to_string();
                                let _ = store.append_entry(NewEntry {
                                    speaker_role: SpeakerRole::Human,
                                    source: src_name.to_string(),
                                    title,
                                    content: text,
                                    parent_version_id: None,
                                    tags: vec!["watched".to_string(), src_name.to_string()],
                                    lobe_id: None,
                                    timestamp_utc: None,
                                });
                            }
                        }
                        "jsonl" if path.file_name().and_then(|s| s.to_str()) == Some("ledger.jsonl") => {
                            let _ = import_noether_ledger(&store, &path);
                        }
                        "ncore" => {
                            let _ = import_ncore_file(&store, &path);
                        }
                        _ => {}
                    }
                }
            }
        })
        .map_err(|e| format!("create watcher: {}", e))?;

        for (_, p) in &to_watch {
            watcher
                .watch(p, RecursiveMode::Recursive)
                .map_err(|e| format!("watch {:?}: {}", p, e))?;
        }

        Ok(Self {
            _watcher: Some(watcher),
            active_sources,
        })
    }
}

/// Import ChatGPT `conversations.json` export, preserving strict `human` vs `assistant` separation.
pub fn import_chatgpt_json(store: &VaultStore, json_str: &str) -> Result<ImportSummary, String> {
    let v: Value = serde_json::from_str(json_str).map_err(|e| format!("parse chatgpt json: {}", e))?;
    let convs = v
        .as_array()
        .ok_or_else(|| "expected top-level array of conversations".to_string())?;
    let mut imported = 0usize;
    let mut skipped = 0usize;

    for conv in convs {
        let title = conv
            .get("title")
            .and_then(|x| x.as_str())
            .unwrap_or("ChatGPT conversation");
        let Some(mapping) = conv.get("mapping").and_then(|x| x.as_object()) else {
            skipped += 1;
            continue;
        };
        for (_, node) in mapping {
            let Some(msg) = node.get("message") else {
                continue;
            };
            let role_str = msg
                .get("author")
                .and_then(|a| a.get("role"))
                .and_then(|r| r.as_str())
                .unwrap_or("system");
            let role = match role_str {
                "user" => SpeakerRole::Human,
                "assistant" => SpeakerRole::Assistant,
                _ => SpeakerRole::ThirdParty,
            };
            let parts = msg
                .get("content")
                .and_then(|c| c.get("parts"))
                .and_then(|p| p.as_array());
            let text = parts
                .map(|arr| {
                    arr.iter()
                        .filter_map(|x| x.as_str())
                        .collect::<Vec<_>>()
                        .join("\n")
                })
                .unwrap_or_default();
            if text.trim().is_empty() {
                skipped += 1;
                continue;
            }
            store.append_entry(NewEntry {
                speaker_role: role,
                source: "chatgpt".into(),
                title: title.into(),
                content: text,
                parent_version_id: None,
                tags: vec!["import".into(), "chatgpt".into()],
                lobe_id: None,
                timestamp_utc: None,
            })?;
            imported += 1;
        }
    }
    Ok(ImportSummary {
        source: "chatgpt".into(),
        imported,
        skipped,
    })
}

/// Import Claude / Grok / DeepSeek / Cursor chat export JSON (`[{"name": ..., "chat_messages": [...]}]`).
pub fn import_generic_chat_json(store: &VaultStore, source: &str, json_str: &str) -> Result<ImportSummary, String> {
    let v: Value = serde_json::from_str(json_str).map_err(|e| format!("parse {} json: {}", source, e))?;
    let convs = if let Some(arr) = v.as_array() {
        arr.clone()
    } else {
        vec![v]
    };
    let mut imported = 0usize;
    let mut skipped = 0usize;

    for conv in convs {
        let title = conv
            .get("name")
            .or_else(|| conv.get("title"))
            .and_then(|x| x.as_str())
            .unwrap_or(source);
        let msgs = conv
            .get("chat_messages")
            .or_else(|| conv.get("messages"))
            .and_then(|x| x.as_array());
        let Some(msgs) = msgs else {
            skipped += 1;
            continue;
        };
        for m in msgs {
            let sender = m
                .get("sender")
                .or_else(|| m.get("role"))
                .and_then(|x| x.as_str())
                .unwrap_or("assistant");
            let role = match sender.to_ascii_lowercase().as_str() {
                "human" | "user" => SpeakerRole::Human,
                "assistant" | "model" | "ai" | "grok" | "deepseek" => SpeakerRole::Assistant,
                _ => SpeakerRole::ThirdParty,
            };
            let text = m
                .get("text")
                .or_else(|| m.get("content"))
                .and_then(|x| x.as_str())
                .unwrap_or("")
                .trim();
            if text.is_empty() {
                skipped += 1;
                continue;
            }
            store.append_entry(NewEntry {
                speaker_role: role,
                source: source.into(),
                title: title.into(),
                content: text.into(),
                parent_version_id: None,
                tags: vec!["import".into(), source.to_ascii_lowercase()],
                lobe_id: None,
                timestamp_utc: None,
            })?;
            imported += 1;
        }
    }
    Ok(ImportSummary {
        source: source.into(),
        imported,
        skipped,
    })
}

/// Recursively import a folder of Obsidian / Notion / plain Markdown (or `.ncore` / `ledger.jsonl`) files.
pub fn import_markdown_folder(store: &VaultStore, root: &Path) -> Result<ImportSummary, String> {
    if !root.exists() {
        return Err(format!("folder {:?} does not exist", root));
    }
    let mut imported = 0usize;
    let mut skipped = 0usize;
    let mut stack = vec![root.to_path_buf()];

    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else {
            skipped += 1;
            continue;
        };
        for item in rd.flatten() {
            let p = item.path();
            if p.is_dir() {
                if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                    if name.starts_with('.') {
                        continue;
                    }
                }
                stack.push(p);
                continue;
            }
            let ext = p.extension().and_then(|s| s.to_str()).unwrap_or("");
            match ext {
                "md" | "markdown" | "txt" | "html" => {
                    let raw = fs::read_to_string(&p).unwrap_or_default();
                    let text = if ext == "html" {
                        strip_html_tags(&raw)
                    } else {
                        raw
                    };
                    if text.trim().is_empty() {
                        skipped += 1;
                        continue;
                    }
                    let title = p
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("note")
                        .to_string();
                    store.append_entry(NewEntry {
                        speaker_role: SpeakerRole::Human,
                        source: "markdown-folder".into(),
                        title,
                        content: text,
                        parent_version_id: None,
                        tags: vec!["import".into(), "markdown".into()],
                        lobe_id: None,
                        timestamp_utc: None,
                    })?;
                    imported += 1;
                }
                "ncore" => {
                    if let Ok(s) = import_ncore_file(store, &p) {
                        imported += s.imported;
                    }
                }
                "jsonl" if p.file_name().and_then(|s| s.to_str()) == Some("ledger.jsonl") => {
                    if let Ok(s) = import_noether_ledger(store, &p) {
                        imported += s.imported;
                    }
                }
                _ => skipped += 1,
            }
        }
    }
    Ok(ImportSummary {
        source: "markdown-folder".into(),
        imported,
        skipped,
    })
}

/// Extract readable text from a PDF via `pdftotext` if available, or clean-room literal-string extraction fallback.
pub fn import_pdf_file(store: &VaultStore, path: &Path) -> Result<ImportSummary, String> {
    let text = if let Ok(out) = Command::new("pdftotext").arg(path).arg("-").output() {
        if out.status.success() {
            String::from_utf8_lossy(&out.stdout).to_string()
        } else {
            extract_pdf_text_fallback(path)?
        }
    } else {
        extract_pdf_text_fallback(path)?
    };
    if text.trim().is_empty() {
        return Ok(ImportSummary {
            source: "pdf".into(),
            imported: 0,
            skipped: 1,
        });
    }
    let title = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("document")
        .to_string();
    store.append_entry(NewEntry {
        speaker_role: SpeakerRole::ThirdParty,
        source: "pdf".into(),
        title,
        content: text,
        parent_version_id: None,
        tags: vec!["import".into(), "pdf".into()],
        lobe_id: None,
        timestamp_utc: None,
    })?;
    Ok(ImportSummary {
        source: "pdf".into(),
        imported: 1,
        skipped: 0,
    })
}

fn extract_pdf_text_fallback(path: &Path) -> Result<String, String> {
    let bytes = fs::read(path).map_err(|e| format!("read pdf: {}", e))?;
    let lossy = String::from_utf8_lossy(&bytes);
    let re = regex::Regex::new(r"\(([^()\\]{3,200})\)\s*Tj").unwrap();
    let lines: Vec<String> = re.captures_iter(&lossy).map(|c| c[1].to_string()).collect();
    Ok(lines.join("\n"))
}

/// Import recent Git commits from a local repository into the Brainstem lobe.
pub fn import_git_history(store: &VaultStore, repo_dir: &Path, limit: usize) -> Result<ImportSummary, String> {
    let max_n = limit.clamp(1, 500);
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["log", &format!("-n{}", max_n), "--format=%H|%cI|%an|%s"])
        .output()
        .map_err(|e| format!("git log failed: {}", e))?;
    if !out.status.success() {
        return Err(format!(
            "git log returned error: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let mut imported = 0usize;
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        let parts: Vec<&str> = line.splitn(4, '|').collect();
        if parts.len() < 4 {
            continue;
        }
        store.append_entry(NewEntry {
            speaker_role: SpeakerRole::Human,
            source: "git".into(),
            title: format!("commit {}", &parts[0][..parts[0].len().min(8)]),
            content: format!("Author: {}\nCommit: {}\nMessage: {}", parts[2], parts[0], parts[3]),
            parent_version_id: None,
            tags: vec!["import".into(), "git".into()],
            lobe_id: Some(7), // Brainstem
            timestamp_utc: Some(parts[1].to_string()),
        })?;
        imported += 1;
    }
    Ok(ImportSummary {
        source: "git".into(),
        imported,
        skipped: 0,
    })
}

fn strip_html_tags(html: &str) -> String {
    let re = regex::Regex::new(r"<[^>]+>").unwrap();
    re.replace_all(html, " ").split_whitespace().collect::<Vec<_>>().join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;
    use uuid::Uuid;

    #[test]
    fn default_capture_config_is_all_off() {
        let cfg = CaptureConfig::default();
        assert!(!cfg.claude_code);
        assert!(!cfg.codex_cli);
        assert!(!cfg.gemini_cli);
        assert!(!cfg.lm_studio);
        assert!(!cfg.obsidian_vault);
        assert!(!cfg.noether_workspace);
        assert!(!cfg.browser_extension);
    }

    #[test]
    fn importers_preserve_speaker_separation() {
        let dir = std::env::temp_dir().join(format!("nv_capture_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).unwrap();

        let chatgpt = r#"[{"title":"Demo","mapping":{
            "1":{"message":{"author":{"role":"user"},"content":{"parts":["What is R(3,3)?"]}}},
            "2":{"message":{"author":{"role":"assistant"},"content":{"parts":["R(3,3) = 6."]}}}
        }}]"#;
        let s1 = import_chatgpt_json(&store, chatgpt).unwrap();
        assert_eq!(s1.imported, 2);

        let claude = r#"[{"name":"Proof Chat","chat_messages":[
            {"sender":"human","text":"Check SOS bound"},
            {"sender":"assistant","text":"Verified with RuleSOS"}
        ]}]"#;
        let s2 = import_generic_chat_json(&store, "claude", claude).unwrap();
        assert_eq!(s2.imported, 2);

        let notes_dir = dir.join("notes");
        fs::create_dir_all(&notes_dir).unwrap();
        fs::write(notes_dir.join("idea.md"), "# Idea\nUse QTree 6 for proofs").unwrap();
        let s3 = import_markdown_folder(&store, &notes_dir).unwrap();
        assert_eq!(s3.imported, 1);

        let all = store.list_all_entries().unwrap();
        assert_eq!(all.len(), 5);
        assert_eq!(all.iter().filter(|e| e.speaker_role == SpeakerRole::Human).count(), 3);
        assert_eq!(all.iter().filter(|e| e.speaker_role == SpeakerRole::Assistant).count(), 2);

        let rep = store.verify_chain().unwrap();
        assert!(rep.valid);
        let _ = fs::remove_dir_all(dir);
    }
}
