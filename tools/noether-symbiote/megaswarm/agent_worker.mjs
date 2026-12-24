// Real V8 isolate + Super-Linux Mutant agent worker for the Noether Mega Swarm.
// Zero external dependencies; uses Node 22 built-ins and existing Symbiote ESM modules.

import { execFileSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { parentPort, workerData } from "node:worker_threads";

import { BrainStorageEngine } from "../worker/brain_core.mjs";
import { initNoetherWasm } from "../worker/wasm_bridge.mjs";

if (!parentPort) {
  throw new Error("agent_worker.mjs must run inside a node:worker_threads Worker");
}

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

function runMutant(mutantBin, args) {
  try {
    const stdout = execFileSync(mutantBin, args, {
      encoding: "utf8",
      maxBuffer: 16 * 1024 * 1024,
    });
    let json = null;
    try {
      json = stdout && stdout.trim() ? JSON.parse(stdout) : null;
    } catch {
      json = { rawStdout: stdout };
    }
    return { exitCode: 0, json, stdout, stderr: "" };
  } catch (err) {
    const exitCode = typeof err?.status === "number" ? err.status : 1;
    const stdout =
      typeof err?.stdout === "string"
        ? err.stdout
        : err?.stdout
          ? err.stdout.toString("utf8")
          : "";
    const stderr =
      typeof err?.stderr === "string"
        ? err.stderr
        : err?.stderr
          ? err.stderr.toString("utf8")
          : err?.message || "";
    let json = null;
    try {
      json = stdout && stdout.trim() ? JSON.parse(stdout) : null;
    } catch {
      json = null;
    }
    return { exitCode, json, stdout, stderr };
  }
}

const {
  agentId,
  isolateId,
  workDir,
  mutantBin,
  wasmModule,
  wasmPath,
  wasmExecPath,
  monitorId,
} = workerData ?? {};

const agentRoot = join(String(workDir), String(agentId));
let bridge = null;
let sqlAdapter = null;
let brain = null;

async function boot() {
  if (!agentId || !isolateId || !workDir || !mutantBin) {
    throw new Error(
      "workerData requires agentId, isolateId, workDir, and mutantBin"
    );
  }
  if (!wasmModule && !wasmPath) {
    throw new Error("workerData requires wasmModule or wasmPath");
  }
  if (!wasmExecPath) {
    throw new Error("workerData requires wasmExecPath");
  }

  const wasmSource = wasmModule || readFileSync(wasmPath);
  const wasmExecSource = readFileSync(wasmExecPath, "utf8");
  bridge = await initNoetherWasm(wasmSource, { wasmExecSource });

  mkdirSync(agentRoot, { recursive: true });
  const initRes = runMutant(mutantBin, ["init", "--root", agentRoot, "--json"]);
  if (initRes.exitCode !== 0) {
    throw new Error(
      `noether-mutant init failed (exit ${initRes.exitCode}): ${initRes.stderr || initRes.stdout}`
    );
  }

  sqlAdapter = createSqliteAdapter();
  brain = new BrainStorageEngine(sqlAdapter);
  brain.init();

  parentPort.postMessage({
    type: "ready",
    agentId,
    isolateId,
    monitorId,
    agentRoot,
  });
}

async function handleTask(task) {
  const start = performance.now();
  const safeTask = task && typeof task === "object" ? task : {};
  const taskId = safeTask.task_id ?? safeTask.taskId ?? "unknown";
  const kind = String(safeTask.kind ?? "unknown");

  let ok = false;
  let wasmResult = null;
  let mutantResult = null;
  let taskError = null;

  try {
    switch (kind) {
      case "verify_cert": {
        let certText;
        let certPath = safeTask.certPath;
        let tempDir = null;

        try {
          if (certPath) {
            certText = readFileSync(certPath, "utf8");
          } else if (safeTask.certJson !== undefined) {
            certText =
              typeof safeTask.certJson === "string"
                ? safeTask.certJson
                : JSON.stringify(safeTask.certJson);
            tempDir = mkdtempSync(join(tmpdir(), "noether-cert-"));
            certPath = join(tempDir, "cert.json");
            writeFileSync(certPath, certText, "utf8");
          } else {
            throw new Error("verify_cert requires certPath or certJson");
          }

          wasmResult = bridge.verifyCert(certText);
          const admitRes = runMutant(mutantBin, [
            "admit",
            "--root",
            agentRoot,
            "--cert",
            certPath,
            "--json",
          ]);
          mutantResult =
            admitRes.json ?? {
              status: admitRes.exitCode === 0 ? "VERIFIED" : "QUARANTINED",
              error: admitRes.stderr || "noether-mutant admit failed",
            };
          ok = Boolean(wasmResult?.valid && admitRes.exitCode === 0);
        } finally {
          if (tempDir) {
            try {
              rmSync(tempDir, { recursive: true, force: true });
            } catch {
              // ignore cleanup errors
            }
          }
        }
        break;
      }

      case "verify_drat": {
        if (!safeTask.cnfPath || !safeTask.dratPath) {
          throw new Error("verify_drat requires cnfPath and dratPath");
        }
        const cnfText = readFileSync(safeTask.cnfPath, "utf8");
        const dratText = readFileSync(safeTask.dratPath, "utf8");
        wasmResult = bridge.verifyDRAT(cnfText, dratText);
        const admitRes = runMutant(mutantBin, [
          "admit",
          "--root",
          agentRoot,
          "--dimacs",
          safeTask.cnfPath,
          "--drat",
          safeTask.dratPath,
          "--json",
        ]);
        mutantResult =
          admitRes.json ?? {
            status: admitRes.exitCode === 0 ? "VERIFIED" : "QUARANTINED",
            error: admitRes.stderr || "noether-mutant admit failed",
          };
        ok = Boolean(wasmResult?.valid && admitRes.exitCode === 0);
        break;
      }

      case "evolve": {
        const generations =
          Number.isFinite(Number(safeTask.generations)) &&
          Number(safeTask.generations) > 0
            ? Math.floor(Number(safeTask.generations))
            : 1;
        const seed =
          safeTask.seed !== undefined &&
          safeTask.seed !== null &&
          Number.isFinite(Number(safeTask.seed))
            ? Math.floor(Number(safeTask.seed))
            : 42;

        const args = ["evolve", "--root", agentRoot];
        if (safeTask.certPath) {
          args.push("--cert", safeTask.certPath);
        } else if (safeTask.cnfPath && safeTask.dratPath) {
          args.push("--dimacs", safeTask.cnfPath, "--drat", safeTask.dratPath);
        } else {
          throw new Error("evolve requires certPath or (cnfPath and dratPath)");
        }
        args.push(
          "--generations",
          String(generations),
          "--seed",
          String(seed),
          "--json"
        );

        const evolveRes = runMutant(mutantBin, args);
        mutantResult =
          evolveRes.json ?? {
            ok: false,
            error: evolveRes.stderr || "noether-mutant evolve failed",
          };
        ok = Boolean(evolveRes.exitCode === 0 && mutantResult?.ok);
        break;
      }

      case "translate": {
        let source;
        if (typeof safeTask.source === "string") {
          source = safeTask.source;
        } else if (safeTask.ncorePath) {
          source = readFileSync(safeTask.ncorePath, "utf8");
        } else {
          throw new Error("translate requires ncorePath or source");
        }
        const target = safeTask.target || "english";
        wasmResult = bridge.translate(source, target);
        ok = Boolean(wasmResult?.ok);
        break;
      }

      default: {
        taskError = `unknown task kind: ${kind}`;
        wasmResult = { valid: false, ok: false, error: taskError };
        ok = false;
        break;
      }
    }
  } catch (err) {
    taskError = err?.message || String(err);
    if (!wasmResult && (kind === "verify_cert" || kind === "verify_drat" || kind === "translate")) {
      wasmResult = { valid: false, ok: false, error: taskError };
    }
    ok = false;
  }

  const elapsedMs = Math.round((performance.now() - start) * 1000) / 1000;

  try {
    const verdict = ok ? "PROVED" : "REFUTED";
    const summaryDetail = taskError ? ` error=${taskError}` : "";
    await brain.appendEntry({
      topic: `megaswarm:${kind}`,
      speaker_role: "assistant",
      source: String(agentId),
      content: `${verdict} task ${taskId} kind=${kind} agent=${agentId} elapsedMs=${elapsedMs}${summaryDetail}`,
    });
  } catch (err) {
    taskError = taskError || `brain appendEntry failed: ${err?.message || String(err)}`;
    ok = false;
  }

  const auditRes = runMutant(mutantBin, ["audit", "--root", agentRoot, "--json"]);
  const auditOk = Boolean(auditRes.exitCode === 0 && auditRes.json?.valid === true);

  const quarantined = Boolean(
    !ok && (kind === "verify_cert" || kind === "verify_drat")
  );

  parentPort.postMessage({
    type: "task_result",
    agentId,
    isolateId,
    taskId,
    kind,
    ok,
    quarantined,
    wasmResult,
    mutantResult,
    auditOk,
    elapsedMs,
    ...(taskError ? { error: taskError } : {}),
  });

  parentPort.postMessage({
    type: "ready",
    agentId,
    isolateId,
    monitorId,
    agentRoot,
  });
}

async function handleHealthPing(msg) {
  const auditRes = runMutant(mutantBin, ["audit", "--root", agentRoot, "--json"]);
  const auditOk = Boolean(auditRes.exitCode === 0 && auditRes.json?.valid === true);

  const statusRes = runMutant(mutantBin, ["status", "--root", agentRoot, "--json"]);
  const status =
    statusRes.json ?? {
      error: statusRes.stderr || "noether-mutant status failed",
    };

  let localChainValid = false;
  try {
    const chain = await brain.verifyChain();
    localChainValid = Boolean(chain?.valid === true);
  } catch {
    localChainValid = false;
  }

  const rssBytes = process.memoryUsage().rss;

  parentPort.postMessage({
    type: "health_pong",
    pingId: msg.pingId,
    agentId,
    isolateId,
    monitorId,
    auditOk,
    localChainValid,
    status,
    rssBytes,
  });
}

function handleShutdown() {
  if (sqlAdapter?.raw && typeof sqlAdapter.raw.close === "function") {
    try {
      sqlAdapter.raw.close();
    } catch {
      // ignore close errors during shutdown
    }
  }
  parentPort.postMessage({
    type: "shutdown_ack",
    agentId,
  });
  process.exit(0);
}

const bootPromise = boot().catch((err) => {
  parentPort.postMessage({
    type: "error",
    agentId,
    isolateId,
    monitorId,
    error: err?.stack || err?.message || String(err),
  });
  process.exit(1);
});

// Serialize message execution so SQLite hash-chain appends and Super-Linux root
// mutations never race across concurrent async awaits inside this isolate.
let messageQueue = bootPromise;

parentPort.on("message", (msg) => {
  messageQueue = messageQueue.then(async () => {
    try {
      if (!msg || typeof msg !== "object") {
        return;
      }
      if (msg.type === "task") {
        await handleTask(msg.task);
      } else if (msg.type === "health_ping") {
        await handleHealthPing(msg);
      } else if (msg.type === "shutdown") {
        handleShutdown();
      }
    } catch (err) {
      parentPort.postMessage({
        type: "error",
        agentId,
        isolateId,
        monitorId,
        error: err?.message || String(err),
      });
    }
  });
});
