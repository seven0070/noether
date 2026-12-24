// Clean-room ESM port of NeuroVault's SHA-256 hash-chained ledger,
// Caudal-inspired exponential half-life attention (caudal-labs/caudal, Apache 2.0),
// and mandatory AuDHD (ADHD + Autism) & HSP cognitive gate for V8 / workerd Durable Objects.
// Zero external dependencies; relies only on Web Crypto and SQLite exec(sql, ...params).

export const GENESIS_HASH =
  "0000000000000000000000000000000000000000000000000000000000000000";

export const DEFAULT_SPACE = "noether:symbiote";

export const DEFAULT_PROFILE = Object.freeze({
  adhd_salience_weight: 0.75,
  max_chunks: 4,
  autism_precision_weight: 0.8,
  hsp_sensitivity_weight: 0.8,
  sensory_load_cap: 0.7,
  calm_mode: false,
  base_half_life_sec: 3600.0,
});

const AMBIGUITY_PATTERNS = [
  "maybe",
  "probably",
  "perhaps",
  "roughly",
  "sort of",
  "kind of",
  "approx",
  "approximately",
  "somehow",
  "etc.",
  "todo",
  "tbd",
  "unclear",
];

const RULE_MARKERS = [
  "must",
  "never",
  "always",
  "invariant",
  "proved",
  "refuted",
  "bounded",
  "theorem",
  "lemma",
  "axiom",
  ">=",
  "<=",
  "==",
  "!=",
  "sha-256",
  "drat",
];

const SALIENCE_MARKERS = [
  "proved",
  "refuted",
  "theorem",
  "conjecture",
  "discovery",
  "breakthrough",
  "counterexample",
  "q-sos",
  "drat",
  "lrat",
  "ramsey",
  "rado",
  "urgent",
  "critical",
  "invariant",
];

const encoder = new TextEncoder();

export async function sha256Hex(text) {
  const bytes = encoder.encode(text);
  const digest = await globalThis.crypto.subtle.digest("SHA-256", bytes);
  const view = new Uint8Array(digest);
  let out = "";
  for (let i = 0; i < view.length; i++) {
    out += view[i].toString(16).padStart(2, "0");
  }
  return out;
}

/** Canonical JSON over fixed ordered fields matching NeuroVault hash-chain guarantees. */
export function canonicalEntryPayload(entry) {
  return JSON.stringify({
    id: entry.id,
    seq: entry.seq,
    timestamp_utc: entry.timestamp_utc,
    speaker_role: entry.speaker_role,
    source: entry.source,
    topic: entry.topic,
    content: entry.content,
    parent_version_id: entry.parent_version_id ?? null,
    prev_hash: entry.prev_hash,
  });
}

/** Clean-room Caudal half-life decay: score(t) = score(t0) * 2^(-dt / half_life). */
export function decayedScore(score, dtSec, halfLifeSec) {
  if (score <= 0) return 0;
  if (dtSec <= 0 || halfLifeSec <= 0) return score;
  return score * Math.pow(2, -dtSec / halfLifeSec);
}

function clamp01(v) {
  if (v < 0) return 0;
  if (v > 1) return 1;
  return Math.round(v * 10000) / 10000;
}

function splitWorkingMemoryChunks(content, maxChunks) {
  const cap = Math.max(1, Math.floor(maxChunks || 4));
  const rawParts = content
    .split(/\n+|(?<=[.!?;:])\s+/)
    .map((s) => s.trim())
    .filter((s) => s.length > 0);
  if (rawParts.length === 0) {
    return content.trim() ? [content.trim().slice(0, 140)] : [];
  }
  const chunks = [];
  for (const part of rawParts) {
    if (chunks.length >= cap) break;
    chunks.push(part.length > 160 ? part.slice(0, 157) + "..." : part);
  }
  return chunks;
}

/**
 * Mandatory AuDHD (ADHD + Autism) + HSP cognitive gate.
 * Every entry entering the Durable Object Brain passes through this function.
 */
export function analyzeAuDHDHSP(entry, prevTopic, profile = DEFAULT_PROFILE) {
  const p = { ...DEFAULT_PROFILE, ...profile };
  const text = String(entry.content || "");
  const lower = text.toLowerCase();
  const topic = String(entry.topic || "general").trim() || "general";
  const words = text.split(/\s+/).filter(Boolean);

  // --- ADHD: salience, hyperfocus multiplier, chunk cap, adaptive half-life ---
  let markerHits = 0;
  for (const m of SALIENCE_MARKERS) {
    if (lower.includes(m)) markerHits++;
  }
  const exclamations = (text.match(/[!?]/g) || []).length;
  const noveltyBonus = prevTopic && prevTopic !== topic ? 0.18 : 0.0;
  const rawSalience =
    0.25 +
    Math.min(0.45, markerHits * 0.12) +
    Math.min(0.15, exclamations * 0.05) +
    noveltyBonus;
  const adhd_salience = clamp01(rawSalience * (0.5 + 0.5 * p.adhd_salience_weight));
  const hyperfocus_multiplier =
    Math.round((1.0 + adhd_salience * 1.5) * 1000) / 1000;
  const working_memory_chunks = splitWorkingMemoryChunks(text, p.max_chunks);
  const adaptive_half_life_sec = Math.round(
    p.base_half_life_sec * (0.6 + hyperfocus_multiplier * 0.7)
  );

  // --- Autism: monotropism continuity, transition bridge, invariants, ambiguities ---
  const context_switch = Boolean(prevTopic && prevTopic !== topic);
  const transition_bridge = context_switch
    ? `Context shift: "${prevTopic}" -> "${topic}". Anchor current invariant before branching.`
    : null;

  const sentences = text
    .split(/\n+|(?<=[.!?])\s+/)
    .map((s) => s.trim())
    .filter(Boolean);

  const extracted_rules = [];
  for (const s of sentences) {
    const sl = s.toLowerCase();
    if (RULE_MARKERS.some((rm) => sl.includes(rm))) {
      extracted_rules.push(s.length > 180 ? s.slice(0, 177) + "..." : s);
      if (extracted_rules.length >= 6) break;
    }
  }

  const ambiguity_flags = [];
  for (const pat of AMBIGUITY_PATTERNS) {
    const re = new RegExp(`\\b${pat.replace(".", "\\.")}\\b`, "i");
    if (re.test(text) || (pat === "etc." && lower.includes("etc."))) {
      ambiguity_flags.push(pat);
    }
  }

  // --- HSP: sensory/cognitive load, depth of processing, Calm Mode recommendation ---
  const letters = text.replace(/[^a-zA-Z]/g, "");
  const upperCount = (letters.match(/[A-Z]/g) || []).length;
  const capsDensity = letters.length > 12 ? upperCount / letters.length : 0;
  const lengthLoad = Math.min(0.42, words.length / 240);
  const punctLoad = Math.min(0.22, exclamations * 0.055);
  const ambigLoad = Math.min(0.22, ambiguity_flags.length * 0.08);
  const switchLoad = context_switch ? 0.14 : 0.0;
  const capsLoad = capsDensity > 0.35 ? 0.18 : 0.0;
  const rawLoad = lengthLoad + punctLoad + ambigLoad + switchLoad + capsLoad;
  const sensory_load = clamp01(rawLoad * (0.55 + 0.45 * p.hsp_sensitivity_weight));
  const depth_of_processing = clamp01(
    0.2 +
      Math.min(0.4, extracted_rules.length * 0.12) +
      Math.min(0.25, words.length / 180) +
      (lower.includes("proof") || lower.includes("verify") ? 0.15 : 0)
  );
  const calm_mode_recommended = p.calm_mode || sensory_load >= p.sensory_load_cap;

  const nuance_tags = [];
  if (depth_of_processing >= 0.6) nuance_tags.push("deep-processing");
  if (calm_mode_recommended) nuance_tags.push("calm-regulation");
  if (ambiguity_flags.length > 0) nuance_tags.push("needs-precision");
  if (extracted_rules.length > 0) nuance_tags.push("invariant-bearing");
  if (context_switch) nuance_tags.push("transition-bridge");

  const caudal_intensity =
    Math.round(
      Math.max(
        0.1,
        adhd_salience * 1.4 +
          depth_of_processing * 0.6 +
          (extracted_rules.length > 0 ? 0.35 : 0) -
          (sensory_load > 0.85 ? 0.2 : 0)
      ) * 10000
    ) / 10000;

  return {
    entry_id: entry.id,
    adhd_salience,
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
  };
}

function rowsOf(cursorOrArray) {
  if (Array.isArray(cursorOrArray)) return cursorOrArray;
  if (cursorOrArray && typeof cursorOrArray.toArray === "function") {
    return cursorOrArray.toArray();
  }
  if (cursorOrArray && typeof cursorOrArray[Symbol.iterator] === "function") {
    return Array.from(cursorOrArray);
  }
  return [];
}

function validateSpeakerRole(role) {
  const allowed = new Set(["human", "assistant", "third_party"]);
  return allowed.has(role) ? role : "assistant";
}

function makeUUIDv7Like(nowMs = Date.now()) {
  const hexTime = Math.floor(nowMs).toString(16).padStart(12, "0").slice(-12);
  const rand = new Uint8Array(10);
  globalThis.crypto.getRandomValues(rand);
  const h = Array.from(rand, (b) => b.toString(16).padStart(2, "0")).join("");
  return `${hexTime.slice(0, 8)}-${hexTime.slice(8, 12)}-7${h.slice(0, 3)}-${((parseInt(h[3], 16) & 0x3) | 0x8).toString(16)}${h.slice(4, 7)}-${h.slice(7, 19)}`;
}

/**
 * Storage engine wrapping either Cloudflare Durable Object `ctx.storage.sql`
 * or any compatible `{ exec(sql, ...params) }` adapter.
 */
export class BrainStorageEngine {
  constructor(sql) {
    this.sql = sql;
    this.initialized = false;
  }

  init() {
    if (this.initialized) return;
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS entries (
        seq INTEGER PRIMARY KEY AUTOINCREMENT,
        id TEXT UNIQUE NOT NULL,
        timestamp_utc TEXT NOT NULL,
        speaker_role TEXT NOT NULL,
        source TEXT NOT NULL,
        topic TEXT NOT NULL,
        content TEXT NOT NULL,
        parent_version_id TEXT,
        prev_hash TEXT NOT NULL,
        entry_hash TEXT NOT NULL
      )
    `);
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS attention_edges (
        space TEXT NOT NULL,
        src TEXT NOT NULL,
        dst TEXT NOT NULL,
        score REAL NOT NULL,
        updated_at_ms INTEGER NOT NULL,
        half_life_sec REAL NOT NULL,
        PRIMARY KEY (space, src, dst)
      )
    `);
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS cognitive_traces (
        entry_id TEXT PRIMARY KEY,
        trace_json TEXT NOT NULL
      )
    `);
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS cognitive_profile (
        id INTEGER PRIMARY KEY CHECK(id = 1),
        profile_json TEXT NOT NULL
      )
    `);
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS mutant_genomes (
        generation INTEGER PRIMARY KEY,
        genome_hash TEXT NOT NULL,
        genome_json TEXT NOT NULL,
        created_at TEXT NOT NULL
      )
    `);
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS mutant_tasks (
        task_id TEXT PRIMARY KEY,
        family TEXT NOT NULL,
        total_cubes INTEGER NOT NULL,
        status TEXT NOT NULL,
        payload_json TEXT NOT NULL,
        created_at TEXT NOT NULL
      )
    `);
    this.sql.exec(`
      CREATE TABLE IF NOT EXISTS mutant_cubes (
        task_id TEXT NOT NULL,
        cube_index INTEGER NOT NULL,
        status TEXT NOT NULL,
        proof_digest TEXT NOT NULL,
        worker_id TEXT NOT NULL,
        updated_at TEXT NOT NULL,
        PRIMARY KEY (task_id, cube_index)
      )
    `);
    this.initialized = true;
  }

  getProfile() {
    this.init();
    const rows = rowsOf(
      this.sql.exec("SELECT profile_json FROM cognitive_profile WHERE id = 1")
    );
    if (rows.length === 0) return { ...DEFAULT_PROFILE };
    try {
      return { ...DEFAULT_PROFILE, ...JSON.parse(rows[0].profile_json) };
    } catch {
      return { ...DEFAULT_PROFILE };
    }
  }

  setProfile(patch) {
    this.init();
    const current = this.getProfile();
    const next = { ...current };
    for (const key of Object.keys(DEFAULT_PROFILE)) {
      if (patch && Object.prototype.hasOwnProperty.call(patch, key)) {
        if (typeof DEFAULT_PROFILE[key] === "boolean") {
          next[key] = Boolean(patch[key]);
        } else {
          const n = Number(patch[key]);
          if (Number.isFinite(n)) next[key] = n;
        }
      }
    }
    next.max_chunks = Math.max(1, Math.min(12, Math.floor(next.max_chunks)));
    next.base_half_life_sec = Math.max(10, next.base_half_life_sec);
    this.sql.exec(
      `INSERT INTO cognitive_profile (id, profile_json) VALUES (1, ?)
       ON CONFLICT(id) DO UPDATE SET profile_json = excluded.profile_json`,
      JSON.stringify(next)
    );
    return next;
  }

  async appendEntry(input) {
    this.init();
    if (!input || typeof input.content !== "string" || !input.content.trim()) {
      throw new Error("content must be a non-empty string");
    }

    const nowMs =
      typeof input.timestamp_ms === "number" && Number.isFinite(input.timestamp_ms)
        ? Math.floor(input.timestamp_ms)
        : Date.now();
    const timestamp_utc =
      typeof input.timestamp_utc === "string" && input.timestamp_utc
        ? input.timestamp_utc
        : new Date(nowMs).toISOString();

    const prevRows = rowsOf(
      this.sql.exec(
        "SELECT seq, topic, entry_hash FROM entries ORDER BY seq DESC LIMIT 1"
      )
    );
    const seq = prevRows.length > 0 ? Number(prevRows[0].seq) + 1 : 1;
    const prev_hash = prevRows.length > 0 ? prevRows[0].entry_hash : GENESIS_HASH;
    const prevTopic = prevRows.length > 0 ? prevRows[0].topic : null;

    const entry = {
      id: typeof input.id === "string" && input.id ? input.id : makeUUIDv7Like(nowMs),
      seq,
      timestamp_utc,
      speaker_role: validateSpeakerRole(input.speaker_role),
      source: String(input.source || "symbiote-worker"),
      topic: String(input.topic || "general").trim() || "general",
      content: input.content,
      parent_version_id: input.parent_version_id ?? null,
      prev_hash,
    };
    entry.entry_hash = await sha256Hex(canonicalEntryPayload(entry));

    this.sql.exec(
      `INSERT INTO entries (seq, id, timestamp_utc, speaker_role, source, topic, content, parent_version_id, prev_hash, entry_hash)
       VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)`,
      entry.seq,
      entry.id,
      entry.timestamp_utc,
      entry.speaker_role,
      entry.source,
      entry.topic,
      entry.content,
      entry.parent_version_id,
      entry.prev_hash,
      entry.entry_hash
    );

    // Mandatory AuDHD + HSP cognitive gate runs on every ingress entry.
    const profile = this.getProfile();
    const trace = analyzeAuDHDHSP(entry, prevTopic, profile);
    this.sql.exec(
      `INSERT INTO cognitive_traces (entry_id, trace_json) VALUES (?, ?)
       ON CONFLICT(entry_id) DO UPDATE SET trace_json = excluded.trace_json`,
      entry.id,
      JSON.stringify(trace)
    );

    // Record Caudal temporal attention edges for both topic->entry and global focus.
    const space = String(input.space || DEFAULT_SPACE);
    this._recordEdge(space, `topic:${entry.topic}`, entry.id, trace.caudal_intensity, nowMs, trace.adaptive_half_life_sec);
    this._recordEdge(space, "focus:all", entry.id, trace.caudal_intensity, nowMs, trace.adaptive_half_life_sec);

    return { entry, trace };
  }

  _recordEdge(space, src, dst, intensity, tMs, halfLifeSec) {
    if (intensity <= 0) return;
    const rows = rowsOf(
      this.sql.exec(
        `SELECT score, updated_at_ms, half_life_sec FROM attention_edges
         WHERE space = ? AND src = ? AND dst = ?`,
        space,
        src,
        dst
      )
    );
    let score = intensity;
    if (rows.length > 0) {
      const prev = rows[0];
      const dtSec = Math.max(0, tMs - Number(prev.updated_at_ms)) / 1000;
      score = decayedScore(Number(prev.score), dtSec, Number(prev.half_life_sec)) + intensity;
    }
    this.sql.exec(
      `INSERT INTO attention_edges (space, src, dst, score, updated_at_ms, half_life_sec)
       VALUES (?, ?, ?, ?, ?, ?)
       ON CONFLICT(space, src, dst) DO UPDATE SET
         score = excluded.score,
         updated_at_ms = excluded.updated_at_ms,
         half_life_sec = excluded.half_life_sec`,
      space,
      src,
      dst,
      score,
      tMs,
      halfLifeSec
    );
  }

  async verifyChain() {
    this.init();
    const rows = rowsOf(
      this.sql.exec(
        `SELECT seq, id, timestamp_utc, speaker_role, source, topic, content, parent_version_id, prev_hash, entry_hash
         FROM entries ORDER BY seq ASC`
      )
    );
    let expectedPrev = GENESIS_HASH;
    for (let i = 0; i < rows.length; i++) {
      const row = rows[i];
      if (row.prev_hash !== expectedPrev) {
        return {
          valid: false,
          entries: rows.length,
          broken_at_seq: Number(row.seq),
          broken_at_id: row.id,
          error: `prev_hash mismatch at seq ${row.seq}`,
        };
      }
      const recomputed = await sha256Hex(canonicalEntryPayload({
        id: row.id,
        seq: Number(row.seq),
        timestamp_utc: row.timestamp_utc,
        speaker_role: row.speaker_role,
        source: row.source,
        topic: row.topic,
        content: row.content,
        parent_version_id: row.parent_version_id ?? null,
        prev_hash: row.prev_hash,
      }));
      if (recomputed !== row.entry_hash) {
        return {
          valid: false,
          entries: rows.length,
          broken_at_seq: Number(row.seq),
          broken_at_id: row.id,
          error: `entry_hash mismatch at seq ${row.seq} (content tampered)`,
        };
      }
      expectedPrev = row.entry_hash;
    }
    return {
      valid: true,
      entries: rows.length,
      head_hash: rows.length > 0 ? expectedPrev : GENESIS_HASH,
    };
  }

  focusNow({ space = DEFAULT_SPACE, topic = null, k = 5, asOfMs = Date.now() } = {}) {
    this.init();
    const src = topic ? `topic:${topic}` : "focus:all";
    const rows = rowsOf(
      this.sql.exec(
        `SELECT dst, score, updated_at_ms, half_life_sec FROM attention_edges
         WHERE space = ? AND src = ?`,
        space,
        src
      )
    );
    const profile = this.getProfile();
    const scored = rows
      .map((r) => {
        const dtSec = Math.max(0, asOfMs - Number(r.updated_at_ms)) / 1000;
        const score = decayedScore(Number(r.score), dtSec, Number(r.half_life_sec));
        return { id: r.dst, score: Math.round(score * 10000) / 10000 };
      })
      .filter((x) => x.score > 0)
      .sort((a, b) => b.score - a.score);

    const limit = Math.max(1, Math.min(20, Math.floor(k || 5)));
    const cap = profile.calm_mode ? Math.min(limit, profile.max_chunks) : limit;
    const selected = scored.slice(0, cap);

    const items = selected.map((s) => {
      const entry = this.getEntry(s.id);
      const trace = this.getTrace(s.id);
      return { id: s.id, score: s.score, entry, trace };
    });

    const maxSensory = items.reduce(
      (m, it) => Math.max(m, it.trace ? it.trace.sensory_load : 0),
      0
    );

    return {
      src,
      as_of_ms: asOfMs,
      items,
      deferred_count: Math.max(0, scored.length - selected.length),
      sensory_load: Math.round(maxSensory * 10000) / 10000,
      calm_mode_active: profile.calm_mode || maxSensory >= profile.sensory_load_cap,
    };
  }

  getEntry(id) {
    this.init();
    const rows = rowsOf(
      this.sql.exec(
        `SELECT seq, id, timestamp_utc, speaker_role, source, topic, content, parent_version_id, prev_hash, entry_hash
         FROM entries WHERE id = ?`,
        id
      )
    );
    return rows.length > 0 ? rows[0] : null;
  }

  getTrace(entryId) {
    this.init();
    const rows = rowsOf(
      this.sql.exec(
        "SELECT trace_json FROM cognitive_traces WHERE entry_id = ?",
        entryId
      )
    );
    if (rows.length === 0) return null;
    try {
      return JSON.parse(rows[0].trace_json);
    } catch {
      return null;
    }
  }

  searchMemory({ query = "", speakerRole = null, source = null, limit = 8 } = {}) {
    this.init();
    const profile = this.getProfile();
    const q = String(query || "").trim().toLowerCase();
    const rows = rowsOf(
      this.sql.exec(
        `SELECT seq, id, timestamp_utc, speaker_role, source, topic, content, parent_version_id, prev_hash, entry_hash
         FROM entries ORDER BY seq DESC`
      )
    );
    const matched = rows.filter((r) => {
      if (speakerRole && r.speaker_role !== speakerRole) return false;
      if (source && r.source !== source) return false;
      if (!q) return true;
      return (
        r.content.toLowerCase().includes(q) ||
        r.topic.toLowerCase().includes(q)
      );
    });
    const maxItems = Math.max(1, Math.min(50, Math.floor(limit || 8)));
    const cap = profile.calm_mode ? Math.min(maxItems, profile.max_chunks) : maxItems;
    const sliced = matched.slice(0, cap);
    return {
      items: sliced.map((e) => ({ ...e, trace: this.getTrace(e.id) })),
      deferred_count: Math.max(0, matched.length - sliced.length),
      calm_mode_active: profile.calm_mode,
    };
  }

  async registerGenome(genome) {
    this.init();
    if (!genome || typeof genome.genome_hash !== "string" || !genome.genome_hash) {
      throw new Error("genome.genome_hash is required");
    }
    const generation = Number.isInteger(genome.generation) ? genome.generation : 0;
    const created_at =
      typeof genome.updated_at === "string" && genome.updated_at
        ? genome.updated_at
        : new Date().toISOString();

    this.sql.exec(
      `INSERT INTO mutant_genomes (generation, genome_hash, genome_json, created_at)
       VALUES (?, ?, ?, ?)
       ON CONFLICT(generation) DO UPDATE SET
         genome_hash = excluded.genome_hash,
         genome_json = excluded.genome_json,
         created_at = excluded.created_at`,
      generation,
      genome.genome_hash,
      JSON.stringify(genome),
      created_at
    );

    const { entry, trace } = await this.appendEntry({
      topic: "mutant-genome",
      speaker_role: "assistant",
      source: "noether-mutant",
      content: `PROVED mutant genome gen=${generation} hash=${genome.genome_hash.slice(0, 12)} symmetry=${genome.symmetry_mode || "wlog-lex"} fitness=${genome.fitness ?? 1.0}`,
    });

    return { genome, entry, trace };
  }

  getLatestGenome() {
    this.init();
    const rows = rowsOf(
      this.sql.exec(
        "SELECT generation, genome_hash, genome_json, created_at FROM mutant_genomes ORDER BY generation DESC LIMIT 1"
      )
    );
    if (rows.length === 0) return null;
    try {
      return JSON.parse(rows[0].genome_json);
    } catch {
      return null;
    }
  }

  async dispatchSwarmTask({ task_id, family, cubes, payload = {} } = {}) {
    this.init();
    if (!task_id || !family) {
      throw new Error("task_id and family are required");
    }
    const total_cubes = Math.max(1, Math.floor(Number(cubes) || 1));
    const created_at = new Date().toISOString();

    this.sql.exec(
      `INSERT INTO mutant_tasks (task_id, family, total_cubes, status, payload_json, created_at)
       VALUES (?, ?, ?, 'DISPATCHED', ?, ?)
       ON CONFLICT(task_id) DO UPDATE SET
         family = excluded.family,
         total_cubes = excluded.total_cubes,
         status = 'DISPATCHED',
         payload_json = excluded.payload_json`,
      String(task_id),
      String(family),
      total_cubes,
      JSON.stringify(payload),
      created_at
    );

    const { entry, trace } = await this.appendEntry({
      topic: "mutant-swarm",
      speaker_role: "assistant",
      source: "noether-mutant",
      content: `Dispatched cube-and-conquer task ${task_id} for family ${family} (${total_cubes} cubes).`,
    });

    return { task: this.getSwarmTask(String(task_id)), entry, trace };
  }

  async submitCubeResult({
    task_id,
    cube_index,
    status,
    proof_digest = "",
    worker_id = "worker",
  } = {}) {
    this.init();
    if (!task_id || !Number.isInteger(cube_index) || cube_index < 0) {
      throw new Error("task_id and non-negative integer cube_index are required");
    }
    const taskRows = rowsOf(
      this.sql.exec("SELECT total_cubes, family FROM mutant_tasks WHERE task_id = ?", String(task_id))
    );
    if (taskRows.length === 0) {
      throw new Error(`task not found: ${task_id}`);
    }
    const total = Number(taskRows[0].total_cubes);
    const normStatus = String(status || "VERIFIED").toUpperCase();
    const updated_at = new Date().toISOString();

    this.sql.exec(
      `INSERT INTO mutant_cubes (task_id, cube_index, status, proof_digest, worker_id, updated_at)
       VALUES (?, ?, ?, ?, ?, ?)
       ON CONFLICT(task_id, cube_index) DO UPDATE SET
         status = excluded.status,
         proof_digest = excluded.proof_digest,
         worker_id = excluded.worker_id,
         updated_at = excluded.updated_at`,
      String(task_id),
      cube_index,
      normStatus,
      String(proof_digest),
      String(worker_id),
      updated_at
    );

    const verifiedRows = rowsOf(
      this.sql.exec(
        "SELECT COUNT(*) AS cnt FROM mutant_cubes WHERE task_id = ? AND status = 'VERIFIED'",
        String(task_id)
      )
    );
    const verifiedCount = verifiedRows.length > 0 ? Number(verifiedRows[0].cnt) : 0;
    if (verifiedCount >= total) {
      this.sql.exec(
        "UPDATE mutant_tasks SET status = 'COMPLETE' WHERE task_id = ?",
        String(task_id)
      );
      await this.appendEntry({
        topic: "mutant-swarm",
        speaker_role: "assistant",
        source: "noether-mutant",
        content: `PROVED swarm task ${task_id} (${taskRows[0].family}) COMPLETE: ${verifiedCount}/${total} cubes verified.`,
      });
    }

    return this.getSwarmTask(String(task_id));
  }

  getSwarmTask(taskId) {
    this.init();
    const rows = rowsOf(
      this.sql.exec(
        "SELECT task_id, family, total_cubes, status, payload_json, created_at FROM mutant_tasks WHERE task_id = ?",
        String(taskId)
      )
    );
    if (rows.length === 0) return null;
    const t = rows[0];
    const cubes = rowsOf(
      this.sql.exec(
        "SELECT cube_index, status, proof_digest, worker_id, updated_at FROM mutant_cubes WHERE task_id = ? ORDER BY cube_index ASC",
        String(taskId)
      )
    );
    const verified_count = cubes.filter((c) => c.status === "VERIFIED").length;
    let payload = {};
    try {
      payload = JSON.parse(t.payload_json);
    } catch {
      payload = {};
    }
    return {
      task_id: t.task_id,
      family: t.family,
      total_cubes: Number(t.total_cubes),
      verified_count,
      status: t.status,
      payload,
      created_at: t.created_at,
      cubes,
    };
  }
}
