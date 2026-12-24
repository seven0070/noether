use crate::attention::{record_events, top_active, AttentionEvent, DEFAULT_SPACE};
use crate::ledger::{Entry, LOBE_NAMES};
use rusqlite::{params, Connection, OptionalExtension};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Tunable AuDHD (ADHD + Autism) + HSP (Highly Sensitive Person) cognitive gate profile.
/// Every memory ingress and every recall egress passes through this gate.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CognitiveProfile {
    pub adhd_salience_weight: f64,
    pub max_chunks: usize,
    pub autism_precision_weight: f64,
    pub hsp_sensitivity_weight: f64,
    pub sensory_load_cap: f64,
    pub calm_mode: bool,
    pub base_half_life_sec: f64,
}

impl Default for CognitiveProfile {
    fn default() -> Self {
        Self {
            adhd_salience_weight: 0.75,
            max_chunks: 4,
            autism_precision_weight: 0.80,
            hsp_sensitivity_weight: 0.80,
            sensory_load_cap: 0.70,
            calm_mode: false,
            base_half_life_sec: 3600.0,
        }
    }
}

/// Persisted AuDHD + HSP cognitive analysis attached to every entry passing through the brain.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveTrace {
    pub entry_id: String,
    // ADHD (novelty, hyperfocus intensity, working-memory chunks)
    pub adhd_salience: f64,
    pub hyperfocus_multiplier: f64,
    pub working_memory_chunks: Vec<String>,
    pub adaptive_half_life_sec: f64,
    // Autism (monotropism continuity, explicit invariants, ambiguity flags)
    pub context_switch: bool,
    pub transition_bridge: Option<String>,
    pub extracted_rules: Vec<String>,
    pub ambiguity_flags: Vec<String>,
    // HSP (sensory/cognitive load, depth of processing, calm regulation)
    pub sensory_load: f64,
    pub depth_of_processing: f64,
    pub calm_mode_recommended: bool,
    pub nuance_tags: Vec<String>,
    // Combined attention intensity fed into Caudal
    pub caudal_intensity: f64,
}

/// Regulated egress payload returned when searching/recalling memory through the AuDHD + HSP gate.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegulatedRecall {
    pub items: Vec<Entry>,
    pub attention_scores: BTreeMap<String, f64>,
    pub sensory_load: f64,
    pub calm_mode_active: bool,
    pub thread_recovery_hint: Option<String>,
    pub deferred_count: usize,
}

pub fn init_cognitive_schema(conn: &Connection) -> Result<(), String> {
    conn.execute_batch(
        "CREATE TABLE IF NOT EXISTS cognitive_traces (
            entry_id TEXT PRIMARY KEY,
            trace_json TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS cognitive_profile (
            id INTEGER PRIMARY KEY CHECK(id = 1),
            profile_json TEXT NOT NULL
        );",
    )
    .map_err(|e| format!("init cognitive schema: {}", e))
}

pub fn load_profile(conn: &Connection) -> Result<CognitiveProfile, String> {
    let raw: Option<String> = conn
        .query_row("SELECT profile_json FROM cognitive_profile WHERE id = 1", [], |r| r.get(0))
        .optional()
        .map_err(|e| format!("load cognitive profile: {}", e))?;
    match raw {
        Some(s) => serde_json::from_str(&s).map_err(|e| format!("parse cognitive profile: {}", e)),
        None => Ok(CognitiveProfile::default()),
    }
}

pub fn save_profile(conn: &Connection, profile: &CognitiveProfile) -> Result<(), String> {
    let s = serde_json::to_string(profile).map_err(|e| e.to_string())?;
    conn.execute(
        "INSERT INTO cognitive_profile (id, profile_json) VALUES (1, ?1)
         ON CONFLICT(id) DO UPDATE SET profile_json = excluded.profile_json",
        params![s],
    )
    .map_err(|e| format!("save cognitive profile: {}", e))?;
    Ok(())
}

pub fn load_trace(conn: &Connection, entry_id: &str) -> Result<Option<CognitiveTrace>, String> {
    let raw: Option<String> = conn
        .query_row(
            "SELECT trace_json FROM cognitive_traces WHERE entry_id = ?1",
            params![entry_id],
            |r| r.get(0),
        )
        .optional()
        .map_err(|e| format!("load cognitive trace: {}", e))?;
    match raw {
        Some(s) => Ok(Some(serde_json::from_str(&s).map_err(|e| e.to_string())?)),
        None => Ok(None),
    }
}

pub fn load_all_traces(conn: &Connection) -> Result<BTreeMap<String, CognitiveTrace>, String> {
    let mut stmt = conn
        .prepare("SELECT entry_id, trace_json FROM cognitive_traces")
        .map_err(|e| format!("prepare load_all_traces: {}", e))?;
    let rows = stmt
        .query_map([], |r| {
            let id: String = r.get(0)?;
            let raw: String = r.get(1)?;
            Ok((id, raw))
        })
        .map_err(|e| format!("query load_all_traces: {}", e))?;
    let mut out = BTreeMap::new();
    for r in rows {
        let (id, raw) = r.map_err(|e| e.to_string())?;
        if let Ok(trace) = serde_json::from_str::<CognitiveTrace>(&raw) {
            out.insert(id, trace);
        }
    }
    Ok(out)
}

/// Analyze an entry through all three lenses — ADHD, Autism (AuDHD), and HSP —
/// without mutating the database.
pub fn analyze_entry(
    profile: &CognitiveProfile,
    entry: &Entry,
    prev_lobe: Option<u8>,
) -> CognitiveTrace {
    let combined = format!("{} {}", entry.title, entry.content);
    let low = combined.to_ascii_lowercase();

    // --- 1. ADHD lens: novelty/interest salience + working-memory anchor chunks ---
    let mut salience = 0.30_f64;
    for kw in [
        "proved", "theorem", "breakthrough", "discovered", "idea", "ramsey", "vdw",
        "lean 4", "sos", "urgent", "focus", "key", "important", "refuted", "counterexample",
    ] {
        if low.contains(kw) {
            salience += 0.14;
        }
    }
    salience += (entry.tags.len() as f64 * 0.04).min(0.20);
    salience = (salience * (0.5 + 0.5 * profile.adhd_salience_weight.clamp(0.0, 1.0))).clamp(0.0, 1.0);

    let hyperfocus_multiplier = 1.0 + salience * 1.5 * profile.adhd_salience_weight.clamp(0.0, 1.0);
    let adaptive_half_life_sec = profile.base_half_life_sec.max(60.0) * hyperfocus_multiplier;

    let max_chunks = profile.max_chunks.clamp(1, 8);
    let working_memory_chunks: Vec<String> = entry
        .content
        .split(['\n', '.', ';'])
        .map(|s| s.trim())
        .filter(|s| s.len() >= 4)
        .take(max_chunks)
        .map(|s| s.chars().take(90).collect())
        .collect();

    // --- 2. Autism lens: monotropism continuity, rule extraction, ambiguity flags ---
    let (context_switch, transition_bridge) = match prev_lobe {
        Some(prev) if prev != entry.lobe_id => (
            true,
            Some(format!(
                "Context switch: {} -> {} (anchor previous thread before diving in)",
                LOBE_NAMES[prev.min(7) as usize],
                LOBE_NAMES[entry.lobe_id.min(7) as usize]
            )),
        ),
        _ => (false, None),
    };

    let mut extracted_rules = Vec::new();
    for line in entry.content.lines() {
        let lt = line.trim();
        let llow = lt.to_ascii_lowercase();
        if lt.contains(">=")
            || lt.contains("<=")
            || lt.contains("==")
            || llow.contains("forall")
            || llow.contains("must ")
            || llow.contains("always ")
            || llow.contains("never ")
            || llow.contains("requires ")
        {
            extracted_rules.push(lt.chars().take(120).collect());
        }
    }
    extracted_rules.truncate(6);

    let mut ambiguity_flags = Vec::new();
    for vague in ["maybe", "somehow", "stuff", "thing", "kind of", "sort of", "etc.", "tbd", "later"] {
        if low.contains(vague) {
            ambiguity_flags.push(vague.to_string());
        }
    }

    // --- 3. HSP lens: sensory/cognitive load, depth of processing, calm regulation ---
    let char_len = entry.content.len() as f64;
    let alpha_count = entry.content.chars().filter(|c| c.is_ascii_alphabetic()).count().max(1) as f64;
    let upper_ratio = entry.content.chars().filter(|c| c.is_ascii_uppercase()).count() as f64 / alpha_count;
    let excl_count = entry.content.chars().filter(|&c| c == '!').count() as f64;
    let nesting = entry.content.chars().filter(|&c| c == '(' || c == '{' || c == '[').count() as f64;

    let mut urgency_hits = 0.0_f64;
    for uw in ["asap", "urgent", "immediately", "critical", "error", "warning", "alarm", "panic", "now!"] {
        if low.contains(uw) {
            urgency_hits += 1.0;
        }
    }

    let raw_load = (char_len / 1200.0).min(0.45)
        + (upper_ratio * 0.55).min(0.28)
        + (excl_count * 0.06).min(0.22)
        + (urgency_hits * 0.14).min(0.28)
        + (nesting / 40.0).min(0.15);
    let sensory_load = (raw_load * (0.65 + 0.55 * profile.hsp_sensitivity_weight.clamp(0.0, 1.0))).clamp(0.0, 1.0);
    let calm_mode_recommended = profile.calm_mode || sensory_load >= profile.sensory_load_cap;

    let depth_of_processing = (0.25
        + (extracted_rules.len() as f64 * 0.12)
        + (if entry.content.contains("[[") { 0.15 } else { 0.0 })
        + (char_len / 800.0).min(0.25))
    .clamp(0.0, 1.0)
        * (0.6 + 0.4 * profile.autism_precision_weight.clamp(0.0, 1.0));

    let mut nuance_tags = Vec::new();
    if sensory_load >= profile.sensory_load_cap {
        nuance_tags.push("high-sensory-load".to_string());
    }
    if context_switch {
        nuance_tags.push("context-switch".to_string());
    }
    if !ambiguity_flags.is_empty() {
        nuance_tags.push("needs-precision".to_string());
    }
    if !extracted_rules.is_empty() {
        nuance_tags.push("rule-dense".to_string());
    }
    if salience >= 0.70 {
        nuance_tags.push("hyperfocus".to_string());
    }

    let caudal_intensity = (1.0 * hyperfocus_multiplier * (1.0 + depth_of_processing * 0.4)).clamp(0.5, 4.0);

    CognitiveTrace {
        entry_id: entry.id.clone(),
        adhd_salience: salience,
        hyperfocus_multiplier,
        working_memory_chunks,
        adaptive_half_life_sec,
        context_switch,
        transition_bridge,
        extracted_rules,
        ambiguity_flags,
        sensory_load,
        depth_of_processing,
        calm_mode_recommended,
        nuance_tags,
        caudal_intensity,
    }
}

/// Mandatory ingress gate: analyzes every new entry through AuDHD + HSP lenses,
/// persists its `CognitiveTrace`, and emits weighted events into Caudal attention memory.
pub fn process_ingress(
    conn: &Connection,
    entry: &Entry,
    prev_lobe: Option<u8>,
) -> Result<CognitiveTrace, String> {
    let profile = load_profile(conn)?;
    let trace = analyze_entry(&profile, entry, prev_lobe);
    let trace_json = serde_json::to_string(&trace).map_err(|e| e.to_string())?;
    conn.execute(
        "INSERT INTO cognitive_traces (entry_id, trace_json) VALUES (?1, ?2)
         ON CONFLICT(entry_id) DO UPDATE SET trace_json = excluded.trace_json",
        params![entry.id, trace_json],
    )
    .map_err(|e| format!("save cognitive trace: {}", e))?;

    let lobe_key = format!("lobe:{}", LOBE_NAMES[entry.lobe_id.min(7) as usize].to_ascii_lowercase());
    let entry_key = format!("entry:{}", entry.id);
    let user_key = format!("speaker:{}", entry.speaker_role.as_str());
    let mut events = vec![
        AttentionEvent {
            src: user_key,
            dst: entry_key.clone(),
            intensity: trace.caudal_intensity,
            timestamp_ms: None,
        },
        AttentionEvent {
            src: lobe_key,
            dst: entry_key.clone(),
            intensity: trace.caudal_intensity,
            timestamp_ms: None,
        },
    ];
    for tag in &entry.tags {
        events.push(AttentionEvent {
            src: format!("topic:{}", tag.to_ascii_lowercase()),
            dst: entry_key.clone(),
            intensity: trace.caudal_intensity * 0.85,
            timestamp_ms: None,
        });
    }
    record_events(conn, DEFAULT_SPACE, &events, trace.adaptive_half_life_sec)?;
    Ok(trace)
}

/// Mandatory egress gate: re-ranks recalled entries using live Caudal attention scores
/// and regulates output size / calm pacing under HSP sensory load caps.
pub fn process_egress(
    conn: &Connection,
    entries: Vec<Entry>,
    as_of_ms: i64,
) -> Result<RegulatedRecall, String> {
    let profile = load_profile(conn)?;
    let active = top_active(conn, DEFAULT_SPACE, 256, as_of_ms)?;
    let mut score_map: BTreeMap<String, f64> = BTreeMap::new();
    for item in active {
        if let Some(eid) = item.id.strip_prefix("entry:") {
            score_map.insert(eid.to_string(), item.score);
        }
    }

    let mut ranked: Vec<(Entry, f64, f64)> = Vec::with_capacity(entries.len());
    let mut total_load = 0.0_f64;
    let mut switch_hint: Option<String> = None;

    for e in entries {
        let attn = *score_map.get(&e.id).unwrap_or(&0.1);
        let tr = load_trace(conn, &e.id)?;
        let load = tr.as_ref().map(|t| t.sensory_load).unwrap_or(0.25);
        total_load += load;
        if switch_hint.is_none() {
            if let Some(ref t) = tr {
                if let Some(ref b) = t.transition_bridge {
                    switch_hint = Some(b.clone());
                }
            }
        }
        ranked.push((e, attn, load));
    }

    let avg_load = if ranked.is_empty() {
        0.0
    } else {
        (total_load / ranked.len() as f64).clamp(0.0, 1.0)
    };
    let calm_active = profile.calm_mode || avg_load >= profile.sensory_load_cap;

    // Rank highest Caudal attention first while keeping deterministic tie-break by seq desc.
    ranked.sort_by(|a, b| {
        b.1.partial_cmp(&a.1)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.0.seq.cmp(&a.0.seq))
    });

    // HSP regulation: cap batch to working-memory chunk limit when calm mode triggers.
    let mut deferred_count = 0usize;
    if calm_active && ranked.len() > profile.max_chunks.max(1) {
        deferred_count = ranked.len() - profile.max_chunks.max(1);
        ranked.truncate(profile.max_chunks.max(1));
    }

    let mut attention_scores = BTreeMap::new();
    let mut items = Vec::with_capacity(ranked.len());
    for (e, attn, _) in ranked {
        attention_scores.insert(e.id.clone(), attn);
        items.push(e);
    }

    Ok(RegulatedRecall {
        items,
        attention_scores,
        sensory_load: avg_load,
        calm_mode_active: calm_active,
        thread_recovery_hint: switch_hint,
        deferred_count,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ledger::{NewEntry, SpeakerRole, VaultStore};
    use uuid::Uuid;

    #[test]
    fn append_entry_always_passes_through_audhd_hsp_gate_and_caudal() {
        let dir = std::env::temp_dir().join(format!("nv_gate_test_{}", Uuid::now_v7()));
        let store = VaultStore::open(&dir).unwrap();

        let e1 = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Human,
                source: "note".into(),
                title: "Theorem Breakthrough".into(),
                content: "Proved forall c >= 0, WR_3(x + y + c = z) >= 13*c + 22.\nMaybe check something later.\nKey anchor line.\nExtra line.\nOverflow line.".into(),
                parent_version_id: None,
                tags: vec!["lean4".into(), "theorem".into()],
                lobe_id: Some(0),
                timestamp_utc: None,
            })
            .unwrap();

        let e2 = store
            .append_entry(NewEntry {
                speaker_role: SpeakerRole::Assistant,
                source: "claude".into(),
                title: "URGENT WARNING!!!".into(),
                content: "CRITICAL ERROR! PANIC! IMMEDIATE ACTION NEEDED!!! CHECK ALL THE THINGS ASAP!!! {{{(((!!!)))}}} ".repeat(6),
                parent_version_id: None,
                tags: vec!["alert".into()],
                lobe_id: Some(5),
                timestamp_utc: None,
            })
            .unwrap();

        // Both entries must have persisted CognitiveTrace records automatically.
        let t1 = store.get_cognitive_trace(&e1.id).unwrap().expect("trace for e1");
        assert!(t1.adhd_salience > 0.5);
        assert_eq!(t1.working_memory_chunks.len(), 4); // capped at default max_chunks=4
        assert!(!t1.extracted_rules.is_empty()); // Autism rule extraction
        assert!(t1.ambiguity_flags.contains(&"maybe".to_string())); // Autism ambiguity detection
        assert!(!t1.context_switch);

        let t2 = store.get_cognitive_trace(&e2.id).unwrap().expect("trace for e2");
        assert!(t2.context_switch); // 0 (Prefrontal) -> 5 (Limbic)
        assert!(t2.transition_bridge.is_some());
        assert!(t2.sensory_load >= 0.70, "expected high sensory load, got {}", t2.sensory_load);
        assert!(t2.calm_mode_recommended);

        // Caudal attention edges must be populated automatically.
        let active = store.with_conn(|c| top_active(c, DEFAULT_SPACE, 10, crate::attention::now_ms())).unwrap();
        assert!(active.iter().any(|x| x.id == format!("entry:{}", e1.id)));
        assert!(active.iter().any(|x| x.id == format!("entry:{}", e2.id)));

        // Egress with HSP calm mode caps batch size to max_chunks.
        let mut p = CognitiveProfile::default();
        p.max_chunks = 1;
        p.calm_mode = true;
        store.set_profile(&p).unwrap();
        let rec = store.with_conn(|c| process_egress(c, vec![e1, e2], crate::attention::now_ms())).unwrap();
        assert!(rec.calm_mode_active);
        assert_eq!(rec.items.len(), 1);
        assert_eq!(rec.deferred_count, 1);

        // Immutable ledger chain must remain 100% valid.
        assert!(store.verify_chain().unwrap().valid);
        let _ = std::fs::remove_dir_all(dir);
    }
}
