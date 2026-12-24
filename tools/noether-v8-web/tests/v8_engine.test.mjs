import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { Worker } from "node:worker_threads";
import { fileURLToPath } from "node:url";

import { createServer } from "../server.mjs";
import { WebV8IsolateEngine } from "../public/engine.mjs";
import { CloudflareSandboxAdapter } from "../cloudflare_sandbox_adapter.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const WEB_ROOT = path.resolve(__dirname, "..");
const REPO_ROOT = path.resolve(WEB_ROOT, "..", "..");
const WASM_DIR = path.join(REPO_ROOT, "tools", "noether-symbiote", "wasm");
const WORKER_SRC_PATH = path.join(WEB_ROOT, "public", "isolate_worker.mjs");

function makeNodeWorkerAdapter(workerSource) {
  // Bind pure Web Worker self.* globals onto node:worker_threads parentPort
  // and execute the exact production isolate_worker.mjs source unmodified.
  const bootstrap = `
    const { parentPort } = require("node:worker_threads");
    const listeners = [];
    globalThis.self = {
      addEventListener(type, fn) {
        if (type === "message") listeners.push(fn);
      },
      postMessage(msg) {
        parentPort.postMessage(msg);
      },
    };
    parentPort.on("message", (data) => {
      for (const fn of listeners) {
        fn({ data });
      }
    });
    ${workerSource}
  `;
  return () => new Worker(bootstrap, { eval: true });
}

test("server serves UI, COOP/COEP headers, wasm artifacts, and real fixtures", async () => {
  const server = createServer();
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address();
  const base = `http://127.0.0.1:${port}`;

  try {
    const rootResp = await fetch(`${base}/`);
    assert.equal(rootResp.status, 200);
    assert.equal(rootResp.headers.get("cross-origin-opener-policy"), "same-origin");
    assert.equal(rootResp.headers.get("cross-origin-embedder-policy"), "require-corp");
    const html = await rootResp.text();
    assert.match(html, /Noether Web V8 Isolate Engine/);

    const healthResp = await fetch(`${base}/health`);
    assert.equal(healthResp.status, 200);
    const health = await healthResp.json();
    assert.equal(health.ok, true);
    assert.equal(health.wasmExists, true);
    assert.ok(health.wasmBytes > 1_000_000, `expected wasm > 1MB, got ${health.wasmBytes}`);
    assert.equal(health.fixturesReady, true);

    const wasmResp = await fetch(`${base}/wasm/noether.wasm`);
    assert.equal(wasmResp.status, 200);
    assert.equal(wasmResp.headers.get("content-type"), "application/wasm");
    const wasmBuf = await wasmResp.arrayBuffer();
    assert.ok(wasmBuf.byteLength > 1_000_000);

    const execResp = await fetch(`${base}/wasm/wasm_exec.js`);
    assert.equal(execResp.status, 200);
    const execText = await execResp.text();
    assert.match(execText, /Go/);

    const fixResp = await fetch(`${base}/api/fixtures`);
    assert.equal(fixResp.status, 200);
    const fixtures = await fixResp.json();
    assert.ok(fixtures.quartic_auto.includes("lower_bound"));
    assert.ok(fixtures.ramsey_r33.cnf.length > 0);
    assert.ok(fixtures.ramsey_r33.drat.length > 0);
    assert.ok(fixtures.ncore_v7.length > 0);
    assert.ok(fixtures.ledger_v7.length > 0);

    // Path traversal guard check
    const travResp = await fetch(`${base}/%2e%2e/server.mjs`);
    assert.ok(travResp.status === 403 || travResp.status === 404);
  } finally {
    await new Promise((resolve) => server.close(resolve));
  }
});

test("WebV8IsolateEngine runs real Wasm in 6 V8 isolates with fair work-stealing, monitors, and lifecycle", async () => {
  const wasmBytes = fs.readFileSync(path.join(WASM_DIR, "noether.wasm"));
  const wasmExecSource = fs.readFileSync(path.join(WASM_DIR, "wasm_exec.js"), "utf8");
  const workerSource = fs.readFileSync(WORKER_SRC_PATH, "utf8");
  const wasmModule = await WebAssembly.compile(wasmBytes);

  const validCert = fs.readFileSync(
    path.join(REPO_ROOT, "discoveries/vade_v7/out/algebra/quartic_auto.cert.json"),
    "utf8"
  );
  const tamperedObj = JSON.parse(validCert);
  tamperedObj.obligations[0].evidence.lower_bound = "5";
  const tamperedCert = JSON.stringify(tamperedObj);

  const cnf = fs.readFileSync(
    path.join(REPO_ROOT, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.cnf"),
    "utf8"
  );
  const drat = fs.readFileSync(
    path.join(REPO_ROOT, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.drat"),
    "utf8"
  );
  const ncore = fs.readFileSync(
    path.join(REPO_ROOT, "examples/15_v7_multi_domain_discovery.ncore"),
    "utf8"
  );
  const ledger = fs.readFileSync(
    path.join(REPO_ROOT, "discoveries/vade_v7/out/ledger.jsonl"),
    "utf8"
  );

  const engine = new WebV8IsolateEngine({
    wasmModule,
    wasmExecSource,
    workerFactory: makeNodeWorkerAdapter(workerSource),
  });

  try {
    const booted = await engine.spawn(6);
    assert.equal(booted.length, 6);
    assert.equal(engine.getActiveIsolates().length, 6);

    const tasks = [
      { kind: "verify_cert", cert: validCert },
      { kind: "verify_drat", cnf, drat },
      { kind: "translate", source: ncore, target: "english" },
      { kind: "audit_ledger", jsonl: ledger },
      { kind: "verify_cert", cert: validCert },
      { kind: "verify_cert", cert: tamperedCert }, // 1 tampered cert -> quarantined
      { kind: "verify_drat", cnf, drat },
      { kind: "translate", source: ncore, target: "english" },
      { kind: "audit_ledger", jsonl: ledger },
      { kind: "verify_cert", cert: validCert },
      { kind: "verify_drat", cnf, drat },
      { kind: "translate", source: ncore, target: "english" },
    ];

    const report = await engine.runSwarm(tasks, { monitorMode: "separate" });
    assert.equal(report.tasksTotal, 12);
    assert.equal(report.tasksCompleted, 12);
    assert.equal(report.tasksSucceeded, 11);
    assert.equal(report.tasksQuarantined, 1);

    for (let i = 0; i < 6; i++) {
      const id = `v8-${i}`;
      assert.ok(
        (report.perIsolateTasks[id] || 0) >= 1,
        `expected ${id} to run >= 1 task, got ${report.perIsolateTasks[id]}`
      );
    }

    const sepMon = await engine.monitorAll({ mode: "separate" });
    assert.equal(sepMon.monitorCount, 6);
    assert.equal(sepMon.allHealthy, true);

    const combMon = await engine.monitorAll({ mode: "combined" });
    assert.equal(combMon.monitorCount, 1);
    assert.equal(combMon.allHealthy, true);

    const chain = await engine.verifyAuditChain();
    assert.equal(chain.valid, true);
    assert.ok(chain.entries >= 13);

    // Dynamic lifecycle checks: spawnOne, terminateOne, terminateAll
    await engine.spawnOne();
    assert.equal(engine.getActiveIsolates().length, 7);

    const killed = engine.terminateOne("v8-0");
    assert.equal(killed, true);
    assert.equal(engine.getActiveIsolates().length, 6);

    engine.terminateAll();
    assert.equal(engine.getActiveIsolates().length, 0);
  } finally {
    engine.terminateAll();
  }
});

test("unused-isolate scanner classifies, reuses, guards booting isolates, and checkpoints before reclaim", async () => {
  const wasmBytes = fs.readFileSync(path.join(WASM_DIR, "noether.wasm"));
  const wasmExecSource = fs.readFileSync(path.join(WASM_DIR, "wasm_exec.js"), "utf8");
  const workerSource = fs.readFileSync(WORKER_SRC_PATH, "utf8");
  const wasmModule = await WebAssembly.compile(wasmBytes);

  const engine = new WebV8IsolateEngine({
    wasmModule,
    wasmExecSource,
    workerFactory: makeNodeWorkerAdapter(workerSource),
    idleAfterMs: 5000,
    bootGraceMs: 15_000,
  });

  try {
    await engine.spawn(4);

    // Initially all 4 isolates have never run a task -> unused_never_run.
    const initialScan = engine.scanUnusedIsolates();
    assert.equal(initialScan.total, 4);
    assert.equal(initialScan.unusedNeverRunIds.length, 4);
    assert.equal(initialScan.reusableIds.length, 4);
    assert.equal(initialScan.orphanedIds.length, 0);

    // acquireSandbox must REUSE an unused isolate instead of spawning a 5th one.
    const leaseA = await engine.acquireSandbox("session-alpha");
    assert.equal(leaseA.reused, true);
    assert.equal(leaseA.reuseCount, 1);
    assert.equal(engine.getActiveIsolates().length, 4);

    // Acquiring the same owner again reuses the exact same isolate.
    const leaseA2 = await engine.acquireSandbox("session-alpha");
    assert.equal(leaseA2.reused, true);
    assert.equal(leaseA2.isolateId, leaseA.isolateId);
    assert.equal(leaseA2.reuseCount, 2);

    // Pin v8-1 (keepAlive) so scanner treats it as active.
    assert.equal(engine.setPinned("v8-1", true), true);

    // Simulate a booting isolate inside grace window (must NOT be flagged orphaned)
    // and one errored isolate (must be flagged orphaned).
    const r2 = engine.isolates.get("v8-2");
    r2.state = "booting";
    r2.createdAt = Date.now() - 1000;
    const r3 = engine.isolates.get("v8-3");
    r3.state = "error";
    r3.error = "simulated crash";

    const midScan = engine.scanUnusedIsolates();
    assert.ok(midScan.activeIds.includes(leaseA.isolateId), "leased isolate should be active");
    assert.ok(midScan.activeIds.includes("v8-1"), "pinned isolate should be active");
    assert.ok(midScan.activeIds.includes("v8-2"), "booting isolate within grace window must not be torn down");
    assert.deepEqual(midScan.orphanedIds, ["v8-3"]);

    // Restore v8-2 to idle (having run 1 task, idle 10s ago) and release alpha.
    r2.state = "ready";
    r2.tasksRun = 1;
    r2.lastActiveAt = Date.now() - 10_000;
    assert.equal(engine.releaseSandbox(leaseA.isolateId), true);
    const alphaRec = engine.isolates.get(leaseA.isolateId);
    alphaRec.tasksRun = 1;
    alphaRec.lastActiveAt = Date.now() - 10_000;

    // Reclaim unused + orphaned, keeping 1 warm isolate and checkpointing before kill.
    const reclaim = engine.reclaimUnusedIsolates({ idleAfterMs: 5000, maxKeepWarm: 1 });
    assert.equal(reclaim.keptWarmIds.length, 1);
    assert.ok(reclaim.reclaimedIds.includes("v8-3"), "orphaned isolate must be reclaimed");
    assert.equal(reclaim.reclaimedIds.length, 2, "expected orphaned + 1 idle isolate reclaimed");
    assert.equal(reclaim.checkpoints.length, 2);
    assert.equal(engine.isolates.get("v8-1").state, "ready", "pinned isolate must survive reclaim");

    const chain = await engine.verifyAuditChain();
    assert.equal(chain.valid, true);
  } finally {
    engine.terminateAll();
  }
});

test("CloudflareSandboxAdapter matches v1.0 Durable Object + Files + enableInternet:false contract", async () => {
  const destroyed = [];
  const stubs = new Map();
  const ns = {
    getByName(name) {
      const stub = {
        name,
        async destroy() {
          destroyed.push(name);
        },
      };
      stubs.set(name, stub);
      return stub;
    },
  };

  let written = null;
  let startedOpts = null;
  let execArgs = null;
  class MockFiles {
    constructor(container) {
      this.container = container;
    }
    async writeFile(p, content) {
      written = { path: p, content };
    }
  }
  const container = {
    running: false,
    images: { sandbox: "cloudflare/sandbox:test" },
    start(opts) {
      startedOpts = opts;
      this.running = true;
    },
    async exec(cmd, opts) {
      execArgs = { cmd, opts };
      return {
        async output() {
          return { exitCode: 0, stdout: new TextEncoder().encode("ok\n") };
        },
      };
    },
  };

  const adapter = new CloudflareSandboxAdapter({
    sandboxNamespace: ns,
    FilesClass: MockFiles,
    idleAfterMs: 5000,
    enableInternet: false,
  });

  const run = await adapter.runInContainer({ container, script: "echo ok\n" });
  assert.equal(run.exitCode, 0);
  assert.equal(run.stdout, "ok\n");
  assert.equal(startedOpts.enableInternet, false);
  assert.equal(written.path, "/workspace/task.sh");
  assert.deepEqual(execArgs.cmd, ["sh", "task.sh"]);

  const a1 = adapter.acquire("user-1", { now: 1000 });
  assert.equal(a1.reused, false);
  adapter.release("user-1", { now: 2000 });

  // Second owner reuses the released unused sandbox instead of creating a new DO stub.
  const a2 = adapter.acquire("user-2", { now: 3000 });
  assert.equal(a2.reused, true);
  assert.equal(stubs.size, 1);

  adapter.release("user-1", { now: 4000 });
  const rec = await adapter.reclaimUnused({ now: 10_000, idleAfterMs: 5000, maxKeepWarm: 0 });
  assert.equal(rec.reclaimed.length, 1);
  assert.equal(destroyed.length, 1);
  assert.equal(adapter.checkpoints.length, 1);
});

test("all web V8 isolate JS modules pass node --check", () => {
  const files = [
    path.join(WEB_ROOT, "server.mjs"),
    path.join(WEB_ROOT, "cloudflare_sandbox_adapter.mjs"),
    path.join(WEB_ROOT, "public", "engine.mjs"),
    path.join(WEB_ROOT, "public", "isolate_worker.mjs"),
    path.join(WEB_ROOT, "public", "app.mjs"),
  ];
  for (const file of files) {
    execFileSync(process.execPath, ["--check", file], { stdio: "pipe" });
  }
});
