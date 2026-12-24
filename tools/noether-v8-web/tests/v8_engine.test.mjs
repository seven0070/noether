import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { execFileSync } from "node:child_process";
import { Worker } from "node:worker_threads";
import { fileURLToPath } from "node:url";

import { createServer } from "../server.mjs";
import { WebV8IsolateEngine } from "../public/engine.mjs";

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

test("all web V8 isolate JS modules pass node --check", () => {
  const files = [
    path.join(WEB_ROOT, "server.mjs"),
    path.join(WEB_ROOT, "public", "engine.mjs"),
    path.join(WEB_ROOT, "public", "isolate_worker.mjs"),
    path.join(WEB_ROOT, "public", "app.mjs"),
  ];
  for (const file of files) {
    execFileSync(process.execPath, ["--check", file], { stdio: "pipe" });
  }
});
