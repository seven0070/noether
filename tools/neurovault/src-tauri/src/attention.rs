use chrono::Utc;
use rusqlite::{params, Connection, OptionalExtension};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const DEFAULT_SPACE: &str = "neurovault:main";
pub const DEFAULT_HALF_LIFE_SEC: f64 = 3600.0; // 1 hour default attention half-life

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AttentionEvent {
    pub src: String,
    pub dst: String,
    pub intensity: f64,
    pub timestamp_ms: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ScoredItem {
    pub id: String,
    pub score: f64,
}

/// Clean-room exponential half-life decay formula (inspired by caudal-labs/caudal, Apache 2.0):
/// score(t) = score(t0) * 2^(-dt / half_life)
pub fn decayed_score(score: f64, dt_sec: f64, half_life_sec: f64) -> f64 {
    if score <= 0.0 {
        return 0.0;
    }
    if dt_sec <= 0.0 || half_life_sec <= 0.0 {
        return score;
    }
    score * 2.0_f64.powf(-dt_sec / half_life_sec)
}

pub fn now_ms() -> i64 {
    Utc::now().timestamp_millis()
}

/// Initialize the Caudal temporal relevance table inside SQLite.
pub fn init_attention_schema(conn: &Connection) -> Result<(), String> {
    conn.execute_batch(
        "CREATE TABLE IF NOT EXISTS attention_edges (
            space TEXT NOT NULL,
            src TEXT NOT NULL,
            dst TEXT NOT NULL,
            score REAL NOT NULL,
            updated_at_ms INTEGER NOT NULL,
            half_life_sec REAL NOT NULL,
            PRIMARY KEY (space, src, dst)
        );
        CREATE INDEX IF NOT EXISTS idx_attention_space_src ON attention_edges(space, src);
        CREATE INDEX IF NOT EXISTS idx_attention_space_dst ON attention_edges(space, dst);",
    )
    .map_err(|e| format!("init attention schema: {}", e))
}

/// Record weighted attention events, decaying prior edge scores to each event's timestamp before adding intensity.
pub fn record_events(
    conn: &Connection,
    space: &str,
    events: &[AttentionEvent],
    half_life_sec: f64,
) -> Result<(), String> {
    let hl = if half_life_sec > 0.0 {
        half_life_sec
    } else {
        DEFAULT_HALF_LIFE_SEC
    };
    let tx = conn
        .unchecked_transaction()
        .map_err(|e| format!("attention begin tx: {}", e))?;

    for ev in events {
        let t_ms = ev.timestamp_ms.unwrap_or_else(now_ms);
        let intensity = ev.intensity.max(0.0);
        if intensity == 0.0 {
            continue;
        }
        let existing: Option<(f64, i64, f64)> = tx
            .query_row(
                "SELECT score, updated_at_ms, half_life_sec FROM attention_edges WHERE space = ?1 AND src = ?2 AND dst = ?3",
                params![space, ev.src, ev.dst],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()
            .map_err(|e| format!("attention read edge: {}", e))?;

        let new_score = if let Some((prev_score, prev_ms, prev_hl)) = existing {
            let dt_sec = ((t_ms - prev_ms).max(0) as f64) / 1000.0;
            decayed_score(prev_score, dt_sec, prev_hl) + intensity
        } else {
            intensity
        };

        tx.execute(
            "INSERT INTO attention_edges (space, src, dst, score, updated_at_ms, half_life_sec)
             VALUES (?1, ?2, ?3, ?4, ?5, ?6)
             ON CONFLICT(space, src, dst) DO UPDATE SET
               score = excluded.score,
               updated_at_ms = excluded.updated_at_ms,
               half_life_sec = excluded.half_life_sec",
            params![space, ev.src, ev.dst, new_score, t_ms, hl],
        )
        .map_err(|e| format!("attention upsert edge: {}", e))?;
    }

    tx.commit()
        .map_err(|e| format!("attention commit tx: {}", e))
}

/// Ask Caudal "what follows / matters most from `src` right now?" ranked by live decayed score.
pub fn next(
    conn: &Connection,
    space: &str,
    src: &str,
    k: usize,
    as_of_ms: i64,
) -> Result<Vec<ScoredItem>, String> {
    let mut stmt = conn
        .prepare("SELECT dst, score, updated_at_ms, half_life_sec FROM attention_edges WHERE space = ?1 AND src = ?2")
        .map_err(|e| format!("attention prepare next: {}", e))?;
    let rows = stmt
        .query_map(params![space, src], |r| {
            let dst: String = r.get(0)?;
            let score: f64 = r.get(1)?;
            let updated_ms: i64 = r.get(2)?;
            let hl: f64 = r.get(3)?;
            Ok((dst, score, updated_ms, hl))
        })
        .map_err(|e| format!("attention query next: {}", e))?;

    let mut items = Vec::new();
    for row in rows {
        let (dst, score, updated_ms, hl) = row.map_err(|e| e.to_string())?;
        let dt_sec = ((as_of_ms - updated_ms).max(0) as f64) / 1000.0;
        let s = decayed_score(score, dt_sec, hl);
        if s > 1e-6 {
            items.push(ScoredItem { id: dst, score: s });
        }
    }
    items.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap_or(std::cmp::Ordering::Equal).then_with(|| a.id.cmp(&b.id)));
    items.truncate(k.max(1));
    Ok(items)
}

/// Caudal `recall`: ranks items by combining topic scores + user's own preference scores,
/// so stated choices survive topic jumps and win ties.
pub fn recall(
    conn: &Connection,
    space: &str,
    user: &str,
    topics: &[String],
    k: usize,
    as_of_ms: i64,
) -> Result<Vec<ScoredItem>, String> {
    let mut totals: BTreeMap<String, f64> = BTreeMap::new();
    let user_items = next(conn, space, user, 128, as_of_ms)?;
    for it in user_items {
        *totals.entry(it.id).or_insert(0.0) += it.score;
    }
    for topic in topics {
        let t_items = next(conn, space, topic, 128, as_of_ms)?;
        for it in t_items {
            *totals.entry(it.id).or_insert(0.0) += it.score;
        }
    }
    let mut out: Vec<ScoredItem> = totals
        .into_iter()
        .map(|(id, score)| ScoredItem { id, score })
        .collect();
    out.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap_or(std::cmp::Ordering::Equal).then_with(|| a.id.cmp(&b.id)));
    out.truncate(k.max(1));
    Ok(out)
}

/// Drop all attention edges originating from or targeting a closed topic.
pub fn drop_topic(conn: &Connection, space: &str, topic: &str) -> Result<usize, String> {
    conn.execute(
        "DELETE FROM attention_edges WHERE space = ?1 AND (src = ?2 OR dst = ?2)",
        params![space, topic],
    )
    .map_err(|e| format!("attention drop topic: {}", e))
}

/// Return global top-k active destinations ("what matters right now" across the whole brain).
pub fn top_active(
    conn: &Connection,
    space: &str,
    k: usize,
    as_of_ms: i64,
) -> Result<Vec<ScoredItem>, String> {
    let mut stmt = conn
        .prepare("SELECT dst, score, updated_at_ms, half_life_sec FROM attention_edges WHERE space = ?1")
        .map_err(|e| format!("attention prepare top_active: {}", e))?;
    let rows = stmt
        .query_map(params![space], |r| {
            let dst: String = r.get(0)?;
            let score: f64 = r.get(1)?;
            let updated_ms: i64 = r.get(2)?;
            let hl: f64 = r.get(3)?;
            Ok((dst, score, updated_ms, hl))
        })
        .map_err(|e| format!("attention query top_active: {}", e))?;

    let mut totals: BTreeMap<String, f64> = BTreeMap::new();
    for row in rows {
        let (dst, score, updated_ms, hl) = row.map_err(|e| e.to_string())?;
        let dt_sec = ((as_of_ms - updated_ms).max(0) as f64) / 1000.0;
        let s = decayed_score(score, dt_sec, hl);
        if s > 1e-6 {
            *totals.entry(dst).or_insert(0.0) += s;
        }
    }
    let mut out: Vec<ScoredItem> = totals
        .into_iter()
        .map(|(id, score)| ScoredItem { id, score })
        .collect();
    out.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap_or(std::cmp::Ordering::Equal).then_with(|| a.id.cmp(&b.id)));
    out.truncate(k.max(1));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mem_conn() -> Connection {
        let c = Connection::open_in_memory().unwrap();
        init_attention_schema(&c).unwrap();
        c
    }

    #[test]
    fn score_grows_and_decays_by_half_life() {
        let c = mem_conn();
        let t0 = 1_700_000_000_000i64;
        record_events(
            &c,
            DEFAULT_SPACE,
            &[
                AttentionEvent { src: "topic:math".into(), dst: "item:ramsey".into(), intensity: 1.0, timestamp_ms: Some(t0) },
                AttentionEvent { src: "topic:math".into(), dst: "item:ramsey".into(), intensity: 1.0, timestamp_ms: Some(t0) },
            ],
            100.0,
        )
        .unwrap();

        let at_t0 = next(&c, DEFAULT_SPACE, "topic:math", 5, t0).unwrap();
        assert!((at_t0[0].score - 2.0).abs() < 1e-6);

        let at_half = next(&c, DEFAULT_SPACE, "topic:math", 5, t0 + 100_000).unwrap();
        assert!((at_half[0].score - 1.0).abs() < 1e-6);
    }

    #[test]
    fn recall_preserves_preferred_item_across_topic_jumps() {
        let c = mem_conn();
        let t0 = 1_700_000_000_000i64;
        record_events(
            &c,
            DEFAULT_SPACE,
            &[
                AttentionEvent { src: "user:me".into(), dst: "entry:koala".into(), intensity: 2.0, timestamp_ms: Some(t0) },
                AttentionEvent { src: "topic:strollers".into(), dst: "entry:koala".into(), intensity: 2.0, timestamp_ms: Some(t0) },
                AttentionEvent { src: "topic:strollers".into(), dst: "entry:brisa".into(), intensity: 1.0, timestamp_ms: Some(t0 + 20_000) },
            ],
            3600.0,
        )
        .unwrap();

        let ranked = recall(&c, DEFAULT_SPACE, "user:me", &["topic:strollers".into()], 2, t0 + 30_000).unwrap();
        assert_eq!(ranked[0].id, "entry:koala");
        assert!(ranked[0].score > ranked[1].score);
    }

    #[test]
    fn drop_topic_removes_edges() {
        let c = mem_conn();
        let t0 = 1_700_000_000_000i64;
        record_events(
            &c,
            DEFAULT_SPACE,
            &[AttentionEvent { src: "topic:old".into(), dst: "entry:1".into(), intensity: 1.5, timestamp_ms: Some(t0) }],
            3600.0,
        )
        .unwrap();
        assert_eq!(next(&c, DEFAULT_SPACE, "topic:old", 5, t0).unwrap().len(), 1);
        drop_topic(&c, DEFAULT_SPACE, "topic:old").unwrap();
        assert!(next(&c, DEFAULT_SPACE, "topic:old", 5, t0).unwrap().is_empty());
    }
}
