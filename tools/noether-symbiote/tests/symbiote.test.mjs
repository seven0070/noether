import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { fileURLToPath } from "node:url";

import { initNoetherWasm } from "../worker/wasm_bridge.mjs";
import {
  BrainStorageEngine,
  decayedScore,
  analyzeAuDHDHSP,
  DEFAULT_PROFILE,
} from "../worker/brain_core.mjs";

const __dirname = dirname(fileURLToPath(import.meta.url));
const SYMBIOTE_ROOT = resolve(__dirname, "..");
const REPO_ROOT = resolve(SYMBIOTE_ROOT, "../..");

function createSqliteAdapter() {
  const db = new DatabaseSync(":memory:");
  return {
    raw: db,
    exec(sql, ...params) {
      const trimmed = sql.trim();
      const stmt = db.prepare(trimmed);
      if (/^(SELECT|PRAGMA|WITH)\b/i.test(trimmed)) {
        const rows = stmt.all(...params);
        return {
          toArray() {
            return rows;
          },
          [Symbol.iterator]() {
            return rows[Symbol.iterator]();
          },
        };
      }
      stmt.run(...params);
      return {
        toArray() {
          return [];
        },
        [Symbol.iterator]() {
          return [][Symbol.iterator]();
        },
      };
    },
  };
}

let bridge;

test("load compiled noether.wasm in V8 via wasm_exec.js", async () => {
  const wasmPath = resolve(SYMBIOTE_ROOT, "wasm/noether.wasm");
  const wasmExecPath = resolve(SYMBIOTE_ROOT, "wasm/wasm_exec.js");
  const wasmBytes = readFileSync(wasmPath);
  const wasmExecSource = readFileSync(wasmExecPath, "utf8");
  bridge = await initNoetherWasm(wasmBytes, { wasmExecSource });
  assert.equal(globalThis.__noetherWasmReady, true);
});

test("Wasm kernel verifies valid Q-SOS cert and rejects tampered cert", () => {
  const certText = readFileSync(
    resolve(REPO_ROOT, "discoveries/vade_v7/out/algebra/quartic_auto.cert.json"),
    "utf8"
  );
  const ok = bridge.verifyCert(certText);
  assert.equal(ok.valid, true);
  assert.equal(ok.status, "PROVED");
  assert.equal(ok.schema, "cert/v1");
  assert.equal(ok.obligations, 1);
  assert.ok(ok.digest && ok.digest.length === 64);

  const tampered = JSON.parse(certText);
  tampered.obligations[0].evidence.lower_bound = "999";
  const bad = bridge.verifyCert(JSON.stringify(tampered));
  assert.equal(bad.valid, false);
  assert.ok(bad.error);
});

test("Wasm DRAT checker verifies Ramsey R(3,3) proof and rejects corrupted proof", () => {
  const cnf = readFileSync(
    resolve(REPO_ROOT, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.cnf"),
    "utf8"
  );
  const drat = readFileSync(
    resolve(REPO_ROOT, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.drat"),
    "utf8"
  );
  const ok = bridge.verifyDRAT(cnf, drat);
  assert.equal(ok.valid, true);
  assert.ok(ok.num_vars > 0);
  assert.ok(ok.clauses > 0);
  assert.ok(ok.steps > 0);

  const bad = bridge.verifyDRAT(cnf, "d 1 2 3 0\n");
  assert.equal(bad.valid, false);
});

test("Wasm Noether-Core translator converts .ncore to english and latex", () => {
  const ncore = readFileSync(
    resolve(REPO_ROOT, "examples/15_v7_multi_domain_discovery.ncore"),
    "utf8"
  );
  const en = bridge.translate(ncore, "english");
  assert.equal(en.ok, true);
  assert.equal(en.target, "english");
  assert.ok(en.output.length > 40);

  const tex = bridge.translate(ncore, "latex");
  assert.equal(tex.ok, true);
  assert.equal(tex.target, "latex");
  assert.ok(tex.output.length > 40);
});

test("Wasm VADE ledger verifier passes vade_v7 ledger and catches tampering", () => {
  const jsonl = readFileSync(
    resolve(REPO_ROOT, "discoveries/vade_v7/out/ledger.jsonl"),
    "utf8"
  );
  const ok = bridge.auditLedger(jsonl);
  assert.equal(ok.valid, true);
  assert.equal(ok.entries, 6);
  assert.ok(ok.head_hash && ok.head_hash.length === 64);

  const lines = jsonl.trim().split("\n");
  const entry = JSON.parse(lines[2]);
  entry.exact_value = 9999;
  lines[2] = JSON.stringify(entry);
  const bad = bridge.auditLedger(lines.join("\n"));
  assert.equal(bad.valid, false);
});

test("BrainStorageEngine maintains SQLite SHA-256 hash chain and catches tampering", async () => {
  const sql = createSqliteAdapter();
  const engine = new BrainStorageEngine(sql);
  const t0 = 1_766_560_000_000;

  const r1 = await engine.appendEntry({
    topic: "ramsey",
    speaker_role: "assistant",
    content: "PROVED theorem: R(3,3) = 6 verified by DRAT proof in Wasm.",
    timestamp_ms: t0,
  });
  const r2 = await engine.appendEntry({
    topic: "ramsey",
    speaker_role: "human",
    content: "Keep this invariant: never mark a bounded search as proved.",
    timestamp_ms: t0 + 1000,
  });
  const r3 = await engine.appendEntry({
    topic: "workerd",
    speaker_role: "assistant",
    content: "Transition to V8 Durable Object SQLite storage checks.",
    timestamp_ms: t0 + 2000,
  });

  assert.equal(r1.entry.seq, 1);
  assert.equal(r2.entry.prev_hash, r1.entry.entry_hash);
  assert.equal(r3.entry.prev_hash, r2.entry.entry_hash);

  const ok = await engine.verifyChain();
  assert.equal(ok.valid, true);
  assert.equal(ok.entries, 3);
  assert.equal(ok.head_hash, r3.entry.entry_hash);

  // Tamper directly in SQLite.
  sql.raw.prepare("UPDATE entries SET content = ? WHERE seq = 2").run("TAMPERED");
  const bad = await engine.verifyChain();
  assert.equal(bad.valid, false);
  assert.equal(bad.broken_at_seq, 2);
});

test("Caudal half-life decay and focusNow ranking over elapsed time", async () => {
  assert.equal(decayedScore(10, 0, 3600), 10);
  assert.equal(decayedScore(10, 3600, 3600), 5);
  assert.equal(decayedScore(10, 7200, 3600), 2.5);

  const sql = createSqliteAdapter();
  const engine = new BrainStorageEngine(sql);
  const t0 = 1_766_560_000_000;

  const oldEntry = await engine.appendEntry({
    topic: "math",
    content: "Routine note about geometry.",
    timestamp_ms: t0,
  });
  const freshEntry = await engine.appendEntry({
    topic: "math",
    content: "PROVED theorem: R(3,4) = 9 breakthrough discovery with DRAT certificate!",
    timestamp_ms: t0 + 3600_000,
  });

  const focus = engine.focusNow({ topic: "math", k: 5, asOfMs: t0 + 3600_000 });
  assert.equal(focus.items.length, 2);
  assert.equal(focus.items[0].id, freshEntry.entry.id);
  assert.ok(focus.items[0].score > focus.items[1].score);
  assert.equal(focus.items[1].id, oldEntry.entry.id);
});

test("Mandatory AuDHD + HSP cognitive gate regulates chunks, transitions, ambiguity, and Calm Mode", async () => {
  const sql = createSqliteAdapter();
  const engine = new BrainStorageEngine(sql);
  const profile = engine.setProfile({ max_chunks: 3, sensory_load_cap: 0.55 });
  assert.equal(profile.max_chunks, 3);
  assert.equal(engine.getProfile().sensory_load_cap, 0.55);

  const first = await engine.appendEntry({
    topic: "proofs",
    content: "Invariant: every result must include a certificate. PROVED Q-SOS bound >= 4.",
  });
  assert.equal(first.trace.context_switch, false);
  assert.ok(first.trace.extracted_rules.length >= 1);
  assert.ok(first.trace.adhd_salience > 0.4);

  const noisyLong =
    "URGENT! WAIT! Maybe this roughly works somehow? Probably we should check everything, etc.! " +
    "TBD TODO unclear step one! Unclear step two! ".repeat(8);
  const second = await engine.appendEntry({
    topic: "deployment",
    content: noisyLong,
  });
  // Autism monotropism transition bridge & ambiguity detection
  assert.equal(second.trace.context_switch, true);
  assert.match(second.trace.transition_bridge, /proofs.*deployment/);
  assert.ok(second.trace.ambiguity_flags.includes("maybe"));
  assert.ok(second.trace.ambiguity_flags.includes("roughly"));
  // ADHD chunk cap
  assert.ok(second.trace.working_memory_chunks.length <= 3);
  // HSP Calm Mode recommendation under high load
  assert.equal(second.trace.calm_mode_recommended, true);
  assert.ok(second.trace.sensory_load >= 0.55);

  // Calm Mode caps recall egress and reports deferred_count
  await engine.appendEntry({ topic: "deployment", content: "Extra item A." });
  await engine.appendEntry({ topic: "deployment", content: "Extra item B." });
  await engine.appendEntry({ topic: "deployment", content: "Extra item C." });
  engine.setProfile({ calm_mode: true, max_chunks: 2 });
  const search = engine.searchMemory({ query: "", limit: 10 });
  assert.equal(search.calm_mode_active, true);
  assert.equal(search.items.length, 2);
  assert.ok(search.deferred_count >= 3);

  const direct = analyzeAuDHDHSP(
    { id: "x", topic: "t", content: "Simple note." },
    null,
    DEFAULT_PROFILE
  );
  assert.equal(direct.calm_mode_recommended, false);
});

test("Mutant genome registry and cube-and-conquer swarm coordinator flow through AuDHD/HSP gate", async () => {
  const sql = createSqliteAdapter();
  const engine = new BrainStorageEngine(sql);

  const gRes = await engine.registerGenome({
    generation: 2,
    genome_hash: "a".repeat(64),
    symmetry_mode: "canon-orbit",
    cube_depth: 4,
    worker_concurrency: 4,
    fitness: 1.97,
  });
  assert.equal(gRes.trace.extracted_rules.length >= 1, true);
  assert.equal(engine.getLatestGenome().generation, 2);
  assert.equal(engine.getLatestGenome().symmetry_mode, "canon-orbit");

  const dRes = await engine.dispatchSwarmTask({
    task_id: "swarm-test-001",
    family: "wr3_x_plus_3y_3c",
    cubes: 2,
    payload: { genome_hash: "a".repeat(64) },
  });
  assert.equal(dRes.task.status, "DISPATCHED");
  assert.equal(dRes.task.verified_count, 0);

  const c0 = await engine.submitCubeResult({
    task_id: "swarm-test-001",
    cube_index: 0,
    status: "VERIFIED",
    proof_digest: "b".repeat(64),
    worker_id: "unkernel-node-0",
  });
  assert.equal(c0.status, "DISPATCHED");
  assert.equal(c0.verified_count, 1);

  const c1 = await engine.submitCubeResult({
    task_id: "swarm-test-001",
    cube_index: 1,
    status: "VERIFIED",
    proof_digest: "c".repeat(64),
    worker_id: "unkernel-node-1",
  });
  assert.equal(c1.status, "COMPLETE");
  assert.equal(c1.verified_count, 2);

  const chain = await engine.verifyChain();
  assert.equal(chain.valid, true);
  assert.equal(chain.entries, 3);
});

test("unkernel overlay POSIX scripts, worker ESM syntax, and wrangler.json are valid", () => {
  execFileSync("sh", [
    "-n",
    resolve(SYMBIOTE_ROOT, "unkernel-overlay/noether-gate.sh"),
  ]);
  execFileSync("sh", [
    "-n",
    resolve(SYMBIOTE_ROOT, "unkernel-overlay/super-linux.sh"),
  ]);
  execFileSync("sh", [
    "-n",
    resolve(SYMBIOTE_ROOT, "unkernel-overlay/profile-noether-symbiote.sh"),
  ]);
  execFileSync("node", [
    "--check",
    resolve(SYMBIOTE_ROOT, "unkernel-overlay/boot_symbiote.mjs"),
  ]);
  execFileSync("node", ["--check", resolve(SYMBIOTE_ROOT, "worker/index.mjs")]);
  execFileSync("node", ["--check", resolve(SYMBIOTE_ROOT, "worker/brain_do.mjs")]);

  const wrangler = JSON.parse(
    readFileSync(resolve(SYMBIOTE_ROOT, "worker/wrangler.json"), "utf8")
  );
  assert.equal(wrangler.exports.NeuroVaultBrain.type, "durable-object");
  assert.equal(wrangler.exports.NeuroVaultBrain.storage, "sqlite");
});
