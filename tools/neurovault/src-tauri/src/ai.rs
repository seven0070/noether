use crate::ledger::{infer_lobe_id, VaultStore};
use chrono::Utc;
use regex::Regex;
use rusqlite::params;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "mode", rename_all = "snake_case")]
pub enum AiMode {
    NoAi,
    LocalModel {
        endpoint: String,
        model: String,
    },
    ByokCloud {
        provider: String, // anthropic | openai | gemini | deepseek | mistral
        api_key: String,
        model: String,
        daily_token_cap: i64,
        monthly_token_cap: i64,
    },
}

impl Default for AiMode {
    fn default() -> Self {
        AiMode::NoAi
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RedactionHit {
    pub kind: String, // email | phone | flagged_name
    pub original: String,
    pub replacement: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RedactionDiff {
    pub original: String,
    pub redacted: String,
    pub redactions: Vec<RedactionHit>,
    pub approval_token: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TagSuggestion {
    pub tags: Vec<String>,
    pub lobe_id: u8,
    pub mode_used: String,
    pub tokens_used: i64,
}

/// Zero-token deterministic rule-based tagging (used in No AI mode).
pub fn tag_no_ai(source: &str, content: &str) -> TagSuggestion {
    let low = content.to_ascii_lowercase();
    let mut tags = vec![source.to_ascii_lowercase()];
    for (kw, tag) in [
        ("ramsey", "ramsey"),
        ("vdw", "vdw"),
        ("rado", "rado"),
        ("lean 4", "lean4"),
        ("sos", "sos"),
        ("drat", "drat"),
        ("theorem", "theorem"),
        ("counterexample", "refutation"),
        ("refuted", "refutation"),
        ("ncore", "ncore"),
        ("opentimestamps", "ots"),
        ("mcp", "mcp"),
    ] {
        if low.contains(kw) {
            tags.push(tag.to_string());
        }
    }
    tags.sort();
    tags.dedup();
    let lobe_id = infer_lobe_id(source, &tags, content);
    TagSuggestion {
        tags,
        lobe_id,
        mode_used: "no_ai".to_string(),
        tokens_used: 0,
    }
}

/// Scrub third-party emails, phone numbers, and user-flagged names locally BEFORE any external API call.
pub fn scrub_pii(text: &str, flagged_names: &[String]) -> RedactionDiff {
    let mut redacted = text.to_string();
    let mut redactions = Vec::new();

    let re_email = Regex::new(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}").unwrap();
    let emails: Vec<String> = re_email.find_iter(text).map(|m| m.as_str().to_string()).collect();
    for (i, em) in emails.iter().enumerate() {
        let rep = format!("[REDACTED_EMAIL_{}]", i + 1);
        redacted = redacted.replace(em, &rep);
        redactions.push(RedactionHit {
            kind: "email".into(),
            original: em.clone(),
            replacement: rep,
        });
    }

    let re_phone = Regex::new(r"(\+?\d{1,3}[\s\-]?)?(\(?\d{3}\)?[\s\-])\d{3}[\s\-]\d{4}").unwrap();
    let phones: Vec<String> = re_phone.find_iter(&redacted.clone()).map(|m| m.as_str().to_string()).collect();
    for (i, ph) in phones.iter().enumerate() {
        let rep = format!("[REDACTED_PHONE_{}]", i + 1);
        redacted = redacted.replace(ph, &rep);
        redactions.push(RedactionHit {
            kind: "phone".into(),
            original: ph.clone(),
            replacement: rep,
        });
    }

    for (i, name) in flagged_names.iter().enumerate() {
        let n = name.trim();
        if n.is_empty() {
            continue;
        }
        if redacted.contains(n) {
            let rep = format!("[REDACTED_NAME_{}]", i + 1);
            redacted = redacted.replace(n, &rep);
            redactions.push(RedactionHit {
                kind: "flagged_name".into(),
                original: n.to_string(),
                replacement: rep,
            });
        }
    }

    let approval_token = hex::encode(Sha256::digest(redacted.as_bytes()))[..16].to_string();
    RedactionDiff {
        original: text.to_string(),
        redacted,
        redactions,
        approval_token,
    }
}

/// Enforce daily and monthly token spend caps before any BYOK cloud call.
pub fn check_and_record_tokens(
    store: &VaultStore,
    provider: &str,
    estimated_tokens: i64,
    daily_cap: i64,
    monthly_cap: i64,
) -> Result<(), String> {
    let now = Utc::now();
    let day = now.format("%Y-%m-%d").to_string();
    let month = now.format("%Y-%m").to_string();

    store.with_conn(|c| {
        let used_day: i64 = c
            .query_row(
                "SELECT COALESCE(SUM(tokens), 0) FROM token_usage WHERE day = ?1",
                params![day],
                |r| r.get(0),
            )
            .map_err(|e| e.to_string())?;
        let used_month: i64 = c
            .query_row(
                "SELECT COALESCE(SUM(tokens), 0) FROM token_usage WHERE month = ?1",
                params![month],
                |r| r.get(0),
            )
            .map_err(|e| e.to_string())?;

        if daily_cap > 0 && used_day + estimated_tokens > daily_cap {
            return Err(format!(
                "daily token cap exceeded ({} + {} > {})",
                used_day, estimated_tokens, daily_cap
            ));
        }
        if monthly_cap > 0 && used_month + estimated_tokens > monthly_cap {
            return Err(format!(
                "monthly token cap exceeded ({} + {} > {})",
                used_month, estimated_tokens, monthly_cap
            ));
        }
        c.execute(
            "INSERT INTO token_usage (day, month, provider, tokens) VALUES (?1, ?2, ?3, ?4)",
            params![day, month, provider, estimated_tokens],
        )
        .map_err(|e| e.to_string())?;
        Ok(())
    })
}

/// Privacy-gated cloud preparation: refuses to authorize external transmission unless the user
/// explicitly approved the exact `approval_token` produced by `scrub_pii`.
pub fn authorize_cloud_payload(
    store: &VaultStore,
    mode: &AiMode,
    text: &str,
    flagged_names: &[String],
    user_approval_token: Option<&str>,
    estimated_tokens: i64,
) -> Result<String, String> {
    let AiMode::ByokCloud {
        provider,
        daily_token_cap,
        monthly_token_cap,
        ..
    } = mode
    else {
        return Ok(text.to_string());
    };

    let diff = scrub_pii(text, flagged_names);
    match user_approval_token {
        Some(tok) if tok == diff.approval_token => {}
        _ => {
            return Err(format!(
                "privacy gate blocked cloud request: explicit user approval token {:?} required after PII preview ({} redactions)",
                diff.approval_token,
                diff.redactions.len()
            ));
        }
    }

    check_and_record_tokens(store, provider, estimated_tokens, *daily_token_cap, *monthly_token_cap)?;
    Ok(diff.redacted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use uuid::Uuid;

    #[test]
    fn no_ai_tagging_uses_zero_tokens() {
        let s = tag_no_ai("noether", "Proved Ramsey R(3,3)=6 with DRAT and Lean 4 theorem");
        assert_eq!(s.tokens_used, 0);
        assert!(s.tags.contains(&"ramsey".to_string()));
        assert!(s.tags.contains(&"drat".to_string()));
        assert!(s.tags.contains(&"lean4".to_string()));
    }

    #[test]
    fn privacy_gate_scrubs_pii_and_enforces_approval_and_caps() {
        let dir = std::env::temp_dir().join(format!("nv_ai_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).unwrap();
        let text = "Contact Alice Smith at alice@example.com or 555-123-4567 about the proof.";
        let flagged = vec!["Alice Smith".to_string()];

        let diff = scrub_pii(text, &flagged);
        assert!(!diff.redacted.contains("alice@example.com"));
        assert!(!diff.redacted.contains("555-123-4567"));
        assert!(!diff.redacted.contains("Alice Smith"));
        assert_eq!(diff.redactions.len(), 3);

        let mode = AiMode::ByokCloud {
            provider: "anthropic".into(),
            api_key: "sk-test".into(),
            model: "claude-test".into(),
            daily_token_cap: 100,
            monthly_token_cap: 500,
        };

        // Must fail without approval token.
        assert!(authorize_cloud_payload(&store, &mode, text, &flagged, None, 60).is_err());
        // Must fail with wrong approval token.
        assert!(authorize_cloud_payload(&store, &mode, text, &flagged, Some("bad"), 60).is_err());
        // Succeeds with matching token within cap.
        let safe = authorize_cloud_payload(&store, &mode, text, &flagged, Some(&diff.approval_token), 60).unwrap();
        assert!(!safe.contains("alice@example.com"));
        // Fails when daily cap exceeded (60 + 60 > 100).
        assert!(authorize_cloud_payload(&store, &mode, text, &flagged, Some(&diff.approval_token), 60).is_err());

        let _ = std::fs::remove_dir_all(dir);
    }
}
