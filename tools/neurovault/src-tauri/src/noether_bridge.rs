use crate::ledger::{NewEntry, SpeakerRole, VaultStore};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ImportSummary {
    pub source: String,
    pub imported: usize,
    pub skipped: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TranslateResult {
    pub target: String,
    pub engine: String,
    pub output: String,
}

/// Import a Noether SHA-256 `ledger.jsonl` into NeuroVault with domain-accurate anatomical lobe mapping.
pub fn import_noether_ledger(store: &VaultStore, ledger_path: &Path) -> Result<ImportSummary, String> {
    let raw = fs::read_to_string(ledger_path)
        .map_err(|e| format!("read noether ledger {:?}: {}", ledger_path, e))?;
    let mut imported = 0usize;
    let mut skipped = 0usize;

    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let v: Value = match serde_json::from_str(trimmed) {
            Ok(val) => val,
            Err(_) => {
                skipped += 1;
                continue;
            }
        };
        let kind = v.get("kind").and_then(|x| x.as_str()).unwrap_or("fact");
        let family = v.get("family").and_then(|x| x.as_str()).unwrap_or("noether");
        let status = v
            .get("epistemic_status")
            .and_then(|x| x.as_str())
            .unwrap_or("UNKNOWN");
        let formula = v.get("formula").and_then(|x| x.as_str()).unwrap_or("");
        let detail = v.get("detail").and_then(|x| x.as_str()).unwrap_or("");
        let exact = v.get("exact_value").and_then(|x| x.as_i64());
        let solver = v.get("solver").and_then(|x| x.as_str()).unwrap_or("noether");
        let ts = v
            .get("timestamp")
            .and_then(|x| x.as_str())
            .map(|s| s.to_string());

        let lobe_id = match kind {
            "infinite_theorem" => 0,                          // Prefrontal
            "graph_ramsey" | "vdw" | "exact_value" => 1,      // Frontal
            "algebra_cert" if status == "PROVED" => 2,        // Parietal
            "conjecture_refuted" => 5,                        // Limbic
            _ if status == "REFUTED" => 5,                    // Limbic
            "bounded" => 6,                                   // Cerebellum
            _ => 7,                                           // Brainstem
        };

        let title = if let Some(val) = exact {
            format!("[{}] {} = {}", status, family, val)
        } else if !formula.is_empty() {
            format!("[{}] {}: {}", status, family, formula)
        } else {
            format!("[{}] {} ({})", status, family, kind)
        };

        let content = format!(
            "Noether verified record ({})\nFamily: {}\nStatus: {}\nFormula: {}\nSolver: {}\nDetail: {}",
            kind, family, status, formula, solver, detail
        );

        store.append_entry(NewEntry {
            speaker_role: SpeakerRole::Assistant,
            source: "noether-ledger".to_string(),
            title,
            content,
            parent_version_id: None,
            tags: vec![
                "noether".to_string(),
                kind.to_string(),
                status.to_ascii_lowercase(),
                family.to_string(),
            ],
            lobe_id: Some(lobe_id),
            timestamp_utc: ts,
        })?;
        imported += 1;
    }

    Ok(ImportSummary {
        source: "noether-ledger".to_string(),
        imported,
        skipped,
    })
}

/// Import a `.ncore` Noether-Core program into NeuroVault as a first-class brain node.
pub fn import_ncore_file(store: &VaultStore, path: &Path) -> Result<ImportSummary, String> {
    let content = fs::read_to_string(path).map_err(|e| format!("read .ncore {:?}: {}", path, e))?;
    let name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("program.ncore");
    store.append_entry(NewEntry {
        speaker_role: SpeakerRole::Human,
        source: "noether-core".to_string(),
        title: name.to_string(),
        content,
        parent_version_id: None,
        tags: vec!["noether".to_string(), "ncore".to_string()],
        lobe_id: Some(3), // Occipital: language & symbolic translation
        timestamp_utc: None,
    })?;
    Ok(ImportSummary {
        source: "noether-core".to_string(),
        imported: 1,
        skipped: 0,
    })
}

/// Translate Noether-Core (`.ncore`) or any memory entry into `english`, `latex`, `lean4`, or `ncore`.
/// Calls `noether translate` if a `.ncore` program & `noether` binary are available; otherwise uses
/// a clean deterministic built-in translator so the brain always speaks fluently offline.
pub fn translate_noether(input: &str, target: &str) -> Result<TranslateResult, String> {
    let tgt = target.trim().to_ascii_lowercase();
    if !matches!(tgt.as_str(), "english" | "latex" | "lean4" | "ncore") {
        return Err(format!(
            "unsupported translation target {:?} (valid: english, latex, lean4, ncore)",
            target
        ));
    }

    let trimmed = input.trim();
    let looks_like_ncore = trimmed.contains("discover")
        || trimmed.contains("claim ")
        || trimmed.contains("evolve ");

    if looks_like_ncore {
        if let Some(bin) = find_noether_bin() {
            let tmp = std::env::temp_dir().join(format!("nv_tx_{}.ncore", uuid::Uuid::now_v7()));
            if fs::write(&tmp, trimmed).is_ok() {
                let out = Command::new(bin)
                    .args(["translate", &format!("--to={}", tgt), tmp.to_str().unwrap_or("")])
                    .output();
                let _ = fs::remove_file(&tmp);
                if let Ok(o) = out {
                    if o.status.success() {
                        return Ok(TranslateResult {
                            target: tgt,
                            engine: "noether-cli".to_string(),
                            output: String::from_utf8_lossy(&o.stdout).to_string(),
                        });
                    }
                }
            }
        }
    }

    // Deterministic built-in translator fallback.
    let output = match tgt.as_str() {
        "english" => format!(
            "Plain-English Summary:\n{}",
            trimmed
                .replace(">=", " is at least ")
                .replace("<=", " is at most ")
                .replace("==", " equals ")
                .replace("forall", "for every")
        ),
        "latex" => format!(
            "% Translated by NeuroVault-Noether Bridge\n\\begin{{quote}}\n{}\n\\end{{quote}}\n",
            trimmed
                .replace('_', "\\_")
                .replace(">=", "$\\ge$")
                .replace("<=", "$\\le$")
                .replace("forall", "$\\forall$")
        ),
        "lean4" => format!(
            "/- Translated by NeuroVault-Noether Bridge -/\nnamespace NeuroVaultThought\n-- {}\nend NeuroVaultThought\n",
            trimmed.replace('\n', "\n-- ")
        ),
        "ncore" => {
            if looks_like_ncore {
                trimmed.to_string()
            } else {
                format!(
                    "// Encoded as Noether-Core note\nworkspace \"neurovault_brain\"\nbackend adaptive\n// {}\n",
                    trimmed.replace('\n', "\n// ")
                )
            }
        }
        _ => trimmed.to_string(),
    };

    Ok(TranslateResult {
        target: tgt,
        engine: "builtin-rust".to_string(),
        output,
    })
}

fn find_noether_bin() -> Option<String> {
    if let Ok(p) = std::env::var("NOETHER_BIN") {
        if Path::new(&p).exists() {
            return Some(p);
        }
    }
    for cand in ["noether", "../../bin/noether", "../../../bin/noether"] {
        if cand == "noether" {
            if Command::new("noether").arg("help").output().is_ok() {
                return Some("noether".to_string());
            }
        } else if Path::new(cand).exists() {
            return Some(cand.to_string());
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use uuid::Uuid;

    #[test]
    fn import_noether_ledger_and_translate() {
        let dir = std::env::temp_dir().join(format!("nv_noether_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).unwrap();
        let ledger = dir.join("ledger.jsonl");
        fs::write(
            &ledger,
            r#"{"seq":1,"kind":"graph_ramsey","family":"ramsey_r33","exact_value":6,"formula":"R(3, 3)","epistemic_status":"PROVED","solver":"tier0:builtin","detail":"exact"}
{"seq":2,"kind":"conjecture_refuted","family":"false_ineq","formula":"x^2 - 6*x + 5 >= 0","epistemic_status":"REFUTED","solver":"noether-kernel","detail":"x=2 gives -3"}
"#,
        )
        .unwrap();

        let sum = import_noether_ledger(&store, &ledger).unwrap();
        assert_eq!(sum.imported, 2);
        let all = store.list_all_entries().unwrap();
        assert_eq!(all[0].lobe_id, 1); // Frontal (Ramsey)
        assert_eq!(all[1].lobe_id, 5); // Limbic (Refuted)

        let tx = translate_noether("x >= 4", "english").unwrap();
        assert!(tx.output.contains("is at least"));
        let tex = translate_noether("forall c >= 0", "latex").unwrap();
        assert!(tex.output.contains(r"$\forall$"));
        assert!(translate_noether("hello", "klingon").is_err());

        let _ = fs::remove_dir_all(dir);
    }
}
