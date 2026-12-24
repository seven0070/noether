// Noether-Mastered Mega Swarm orchestrator.
// Coordinates N real V8 isolate workers paired with N Super-Linux Mutant roots,
// supervised by separate (N) or combined (1) Linux monitors and a master SQLite ledger.
// Zero external dependencies; uses Node 22 built-ins and existing Symbiote ESM modules.

import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { fileURLToPath } from "node:url";
import { Worker } from "node:worker_threads";

import { BrainStorageEngine } from "../worker/brain_core.mjs";
import { LinuxMonitor } from "./monitor.mjs";

const __dirname = dirname(fileURLToPath(import.meta.url));
const SYMBIOTE_ROOT = resolve(__dirname, "..");
const REPO_ROOT = resolve(SYMBIOTE_ROOT, "../..");
const DEFAULT_MUTANT_BIN = resolve(REPO_ROOT, "bin/noether-mutant");
const DEFAULT_WASM_PATH = resolve(SYMBIOTE_ROOT, "wasm/noether.wasm");
const DEFAULT_WASM_EXEC_PATH = resolve(SYMBIOTE_ROOT, "wasm/wasm_exec.js");
const WORKER_PATH = resolve(__dirname, "agent_worker.mjs");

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

function sha256HexSync(value) {
  return createHash("sha256").update(String(value)).digest("hex");
}

function extractProofDigest(msg) {
  const candidate =
    msg?.wasmResult?.digest ||
    msg?.mutantResult?.receipt_hash ||
    msg?.mutantResult?.digest ||
    msg?.mutantResult?.ledger_head;
  if (typeof candidate === "string" && candidate.length > 0) {
    return candidate;
  }
  return sha256HexSync(JSON.stringify(msg ?? {}));
}

export class NoetherMegaSwarm {
  constructor({
    rootDir,
    n = 0,
    mega = true,
    family = "symbiote_mega_swarm",
    monitorMode = "separate",
    mutantBin = DEFAULT_MUTANT_BIN,
    wasmPath = DEFAULT_WASM_PATH,
    wasmExecPath = DEFAULT_WASM_EXEC_PATH,
    tasks = [],
    pingTimeoutMs = 15000,
    shutdownTimeoutMs = 5000,
  } = {}) {
    if (monitorMode !== "separate" && monitorMode !== "combined") {
      throw new Error(
        `Invalid monitorMode "${monitorMode}"; expected "separate" or "combined"`
      );
    }

    this.rootDir = rootDir
      ? resolve(rootDir)
      : mkdtempSync(join(tmpdir(), "noether-megaswarm-"));
    this.n = Number.isFinite(Number(n)) && Number(n) >= 0 ? Math.floor(Number(n)) : 0;
    this.mega = Boolean(mega);
    this.family = String(family || "symbiote_mega_swarm");
    this.monitorMode = monitorMode;
    this.mutantBin = resolve(mutantBin);
    this.wasmPath = resolve(wasmPath);
    this.wasmExecPath = resolve(wasmExecPath);
    this.tasks = Array.isArray(tasks) ? tasks : [];
    this.pingTimeoutMs =
      Number.isFinite(Number(pingTimeoutMs)) && Number(pingTimeoutMs) > 0
        ? Math.floor(Number(pingTimeoutMs))
        : 15000;
    this.shutdownTimeoutMs =
      Number.isFinite(Number(shutdownTimeoutMs)) && Number(shutdownTimeoutMs) > 0
        ? Math.floor(Number(shutdownTimeoutMs))
        : 5000;
  }

  async run() {
    const startTime = performance.now();

    const mutantRoot = join(this.rootDir, "master");
    const agentsWorkDir = join(this.rootDir, "agents");
    mkdirSync(mutantRoot, { recursive: true });
    mkdirSync(agentsWorkDir, { recursive: true });

    // 1. Initialize master mutant root.
    const initRes = runMutant(this.mutantBin, [
      "init",
      "--root",
      mutantRoot,
      "--json",
    ]);
    if (initRes.exitCode !== 0) {
      throw new Error(
        `master noether-mutant init failed (exit ${initRes.exitCode}): ${initRes.stderr || initRes.stdout}`
      );
    }

    // 2. Ask Noether to plan N agents, monitor mapping, and work division.
    const planArgs = [
      "mega-plan",
      "--root",
      mutantRoot,
      "--family",
      this.family,
      "--n",
      String(this.n),
    ];
    if (this.mega) {
      planArgs.push("--mega");
    }
    planArgs.push(
      "--tasks",
      String(this.tasks.length || this.n),
      "--monitor-mode",
      this.monitorMode,
      "--json"
    );

    const planRes = runMutant(this.mutantBin, planArgs);
    if (planRes.exitCode !== 0 || !planRes.json?.plan_id) {
      throw new Error(
        `noether-mutant mega-plan failed (exit ${planRes.exitCode}): ${planRes.stderr || planRes.stdout}`
      );
    }
    const plan = planRes.json;
    const assignments = Array.isArray(plan.assignments) ? plan.assignments : [];

    // 3. Initialize Master SQLite BrainStorageEngine and dispatch swarm task.
    const sqlAdapter = createSqliteAdapter();
    const brain = new BrainStorageEngine(sqlAdapter);
    brain.init();

    const tasksTotal = this.tasks.length;
    const dispatchCubes = tasksTotal > 0 ? tasksTotal : Math.max(1, plan.n || 1);
    await brain.dispatchSwarmTask({
      task_id: plan.plan_id,
      family: this.family,
      cubes: dispatchCubes,
      payload: {
        plan_id: plan.plan_id,
        n: plan.n,
        monitor_mode: this.monitorMode,
        genome_hash: plan.genome_hash,
        generation: plan.generation,
      },
    });

    // 4. Compile noether.wasm ONCE into a WebAssembly.Module (fallback to wasmPath).
    let wasmModule = null;
    try {
      const wasmBytes = readFileSync(this.wasmPath);
      wasmModule = await WebAssembly.compile(wasmBytes);
    } catch {
      wasmModule = null;
    }

    // Prepare round-robin task queues from plan.assignments + shared overflow queue.
    const assignedIndices = new Set();
    const agentQueues = new Map();
    for (const a of assignments) {
      const queue = [];
      for (const planTask of Array.isArray(a.tasks) ? a.tasks : []) {
        const idx = Number(planTask.task_index);
        if (
          Number.isInteger(idx) &&
          idx >= 0 &&
          idx < tasksTotal &&
          !assignedIndices.has(idx)
        ) {
          assignedIndices.add(idx);
          const inputTask = this.tasks[idx];
          queue.push({
            ...inputTask,
            task_id: inputTask.task_id ?? inputTask.taskId ?? planTask.task_id,
            _cubeIndex: idx,
          });
        }
      }
      agentQueues.set(a.agent_id, queue);
    }

    const overflowQueue = [];
    for (let i = 0; i < tasksTotal; i++) {
      if (!assignedIndices.has(i)) {
        const inputTask = this.tasks[i];
        overflowQueue.push({
          ...inputTask,
          task_id:
            inputTask.task_id ?? inputTask.taskId ?? `${plan.plan_id}-t${i}`,
          _cubeIndex: i,
        });
      }
    }

    let tasksCompleted = 0;
    let tasksSucceeded = 0;
    let tasksRejected = 0;
    let shuttingDown = false;
    let pingSeq = 0;
    let brainChain = Promise.resolve();

    const agentRecords = [];
    const agentMap = new Map();
    const pendingPings = new Map();

    let resolveAllBooted;
    const allBootedPromise = new Promise((resolve) => {
      resolveAllBooted = resolve;
    });
    let bootedCount = 0;
    let dispatchEnabled = false;

    let resolveAllTasks;
    const allTasksPromise = new Promise((resolve) => {
      resolveAllTasks = resolve;
    });

    const maybeFinishTasks = () => {
      if (tasksCompleted >= tasksTotal) {
        resolveAllTasks();
        return;
      }
      const anyAlive = agentRecords.some((r) => !r.crashed);
      if (!anyAlive) {
        resolveAllTasks();
      }
    };

    const recordCubeResult = (cubeIndex, status, proofDigest, workerId) => {
      brainChain = brainChain
        .then(() =>
          brain.submitCubeResult({
            task_id: plan.plan_id,
            cube_index: cubeIndex,
            status,
            proof_digest: proofDigest,
            worker_id: workerId,
          })
        )
        .catch(() => {
          // Avoid unhandled rejections on SQLite write chain.
        });
    };

    const rejectAgentPings = (agentId, reason) => {
      for (const [pingId, entry] of pendingPings.entries()) {
        if (entry.agentId === agentId) {
          clearTimeout(entry.timer);
          pendingPings.delete(pingId);
          entry.reject(new Error(reason));
        }
      }
    };

    const markBooted = (record) => {
      if (!record.bootSettled) {
        record.bootSettled = true;
        bootedCount++;
        if (bootedCount >= assignments.length) {
          resolveAllBooted();
        }
      }
    };

    const claimNextTask = (record) => {
      if (record.queue.length > 0) {
        return record.queue.shift();
      }
      if (overflowQueue.length > 0) {
        return overflowQueue.shift();
      }
      // Work-stealing: take from crashed peers or peers that already started (>= 1 task run),
      // so fast isolates never starve a healthy peer of its initial assigned task.
      let donor = null;
      for (const other of agentRecords) {
        if (other.agentId === record.agentId || other.queue.length === 0) continue;
        const canSteal =
          other.crashed || (other.bootSettled && other.stats.tasksRun >= 1);
        if (!canSteal) continue;
        if (!donor || other.queue.length > donor.queue.length) {
          donor = other;
        }
      }
      if (donor && donor.queue.length > 0) {
        return donor.queue.shift();
      }
      return null;
    };

    const dispatchNext = (record) => {
      if (
        !dispatchEnabled ||
        shuttingDown ||
        record.crashed ||
        record.busy ||
        !record.ready
      ) {
        return;
      }
      const nextTask = claimNextTask(record);
      if (!nextTask) {
        return;
      }
      record.busy = true;
      record.currentTask = nextTask;
      const { _cubeIndex, ...wireTask } = nextTask;
      record.worker.postMessage({ type: "task", task: wireTask });
    };

    const dispatchAllIdle = () => {
      for (const rec of agentRecords) {
        dispatchNext(rec);
      }
    };

    const handleWorkerFailure = (record, errMessage) => {
      if (record.crashed) return;
      record.crashed = true;
      record.ready = false;
      record.stats.crashed = true;
      record.stats.auditOk = false;
      record.error = errMessage;
      markBooted(record);
      rejectAgentPings(record.agentId, errMessage);

      if (record.currentTask) {
        const failedTask = record.currentTask;
        record.currentTask = null;
        record.busy = false;
        record.stats.tasksRun++;
        record.stats.rejected++;
        tasksCompleted++;
        tasksRejected++;
        recordCubeResult(
          failedTask._cubeIndex,
          "FAILED",
          sha256HexSync(`${failedTask.task_id}:FAILED:${errMessage}`),
          record.agentId
        );
      }

      if (record.queue.length > 0) {
        overflowQueue.push(...record.queue);
        record.queue.length = 0;
      }

      dispatchAllIdle();
      maybeFinishTasks();
    };

    const pingAgent = (agentId) => {
      const record = agentMap.get(agentId);
      if (!record || record.crashed) {
        return Promise.reject(
          new Error(`Agent ${agentId} is unavailable (${record?.error || "crashed"})`)
        );
      }
      const pingId = `${agentId}-${++pingSeq}`;
      return new Promise((resolve, reject) => {
        const timer = setTimeout(() => {
          pendingPings.delete(pingId);
          reject(
            new Error(
              `health_pong timeout after ${this.pingTimeoutMs}ms for ${agentId}`
            )
          );
        }, this.pingTimeoutMs);
        if (typeof timer.unref === "function") {
          timer.unref();
        }
        pendingPings.set(pingId, {
          agentId,
          resolve,
          reject,
          timer,
        });
        try {
          record.worker.postMessage({ type: "health_ping", pingId });
        } catch (err) {
          clearTimeout(timer);
          pendingPings.delete(pingId);
          reject(err);
        }
      });
    };

    const shutdownWorkers = async () => {
      shuttingDown = true;
      await Promise.all(
        agentRecords.map(
          (record) =>
            new Promise((resolveExit) => {
              if (record.exited) {
                resolveExit();
                return;
              }
              let settled = false;
              const finish = () => {
                if (settled) return;
                settled = true;
                clearTimeout(timer);
                resolveExit();
              };

              const timer = setTimeout(() => {
                Promise.resolve(record.worker.terminate())
                  .catch(() => {})
                  .finally(finish);
              }, this.shutdownTimeoutMs);
              if (typeof timer.unref === "function") {
                timer.unref();
              }

              record.worker.once("exit", finish);
              try {
                record.worker.postMessage({ type: "shutdown" });
              } catch {
                Promise.resolve(record.worker.terminate())
                  .catch(() => {})
                  .finally(finish);
              }
            })
        )
      );
    };

    try {
      // 5. Spawn N real Worker V8 isolates paired with N Super-Linux roots.
      for (const a of assignments) {
        const agentId = String(a.agent_id);
        const isolateId = String(a.v8_isolate_id ?? `v8-isolate-${a.index}`);
        const monitorId =
          this.monitorMode === "combined"
            ? "monitor-combined"
            : String(a.monitor_id || `monitor-${a.index}`);
        const agentRoot = join(agentsWorkDir, agentId);
        mkdirSync(agentRoot, { recursive: true });

        const workerData = {
          agentId,
          isolateId,
          workDir: agentsWorkDir,
          mutantBin: this.mutantBin,
          wasmPath: this.wasmPath,
          wasmExecPath: this.wasmExecPath,
          monitorId,
        };
        if (wasmModule) {
          workerData.wasmModule = wasmModule;
        }

        const worker = new Worker(WORKER_PATH, { workerData });

        const record = {
          index: a.index,
          agentId,
          isolateId,
          monitorId,
          agentRoot,
          worker,
          queue: agentQueues.get(agentId) || [],
          currentTask: null,
          busy: false,
          ready: false,
          bootSettled: false,
          crashed: false,
          exited: false,
          shutdownAcked: false,
          error: null,
          stats: {
            agentId,
            isolateId,
            monitorId,
            agentRoot,
            tasksRun: 0,
            succeeded: 0,
            rejected: 0,
            quarantined: 0,
            auditOk: true,
            crashed: false,
            elapsedMs: 0,
          },
        };

        agentRecords.push(record);
        agentMap.set(agentId, record);

        worker.on("message", (msg) => {
          if (!msg || typeof msg !== "object") return;

          if (msg.type === "ready") {
            record.ready = true;
            markBooted(record);
            dispatchNext(record);
          } else if (msg.type === "task_result") {
            const finishedTask = record.currentTask;
            record.currentTask = null;
            record.busy = false;

            record.stats.tasksRun++;
            record.stats.elapsedMs += Number(msg.elapsedMs) || 0;
            record.stats.auditOk = Boolean(
              record.stats.auditOk && msg.auditOk === true
            );

            let cubeStatus;
            if (msg.ok) {
              record.stats.succeeded++;
              tasksSucceeded++;
              cubeStatus = "VERIFIED";
            } else {
              record.stats.rejected++;
              tasksRejected++;
              if (msg.quarantined) {
                record.stats.quarantined++;
                cubeStatus = "QUARANTINED";
              } else {
                cubeStatus = "FAILED";
              }
            }

            tasksCompleted++;
            if (finishedTask && Number.isInteger(finishedTask._cubeIndex)) {
              recordCubeResult(
                finishedTask._cubeIndex,
                cubeStatus,
                extractProofDigest(msg),
                record.agentId
              );
            }

            maybeFinishTasks();
          } else if (msg.type === "health_pong") {
            const pending = pendingPings.get(msg.pingId);
            if (pending) {
              clearTimeout(pending.timer);
              pendingPings.delete(msg.pingId);
              pending.resolve(msg);
            }
          } else if (msg.type === "shutdown_ack") {
            record.shutdownAcked = true;
          } else if (msg.type === "error") {
            handleWorkerFailure(record, msg.error || "worker reported error");
          }
        });

        worker.on("error", (err) => {
          handleWorkerFailure(record, err?.message || String(err));
        });

        worker.on("exit", (code) => {
          record.exited = true;
          if (!shuttingDown && !record.shutdownAcked) {
            handleWorkerFailure(record, `worker exited unexpectedly with code ${code}`);
          } else {
            markBooted(record);
            rejectAgentPings(record.agentId, `worker exited with code ${code}`);
          }
        });
      }

      // 6. Create LinuxMonitor in "separate" (N) or "combined" (1) mode.
      const monitor = new LinuxMonitor({
        mode: this.monitorMode,
        agents: agentRecords.map((r) => ({
          agentId: r.agentId,
          isolateId: r.isolateId,
          agentRoot: r.agentRoot,
          monitorId: r.monitorId,
        })),
        mutantBin: this.mutantBin,
        pingAgent,
        pingTimeoutMs: this.pingTimeoutMs,
      });

      // 7. Wait for all workers to finish booting BEFORE dispatching so fast
      //    isolates cannot starve slower peers of their initial tasks.
      if (assignments.length === 0) {
        resolveAllBooted();
      }
      await allBootedPromise;

      dispatchEnabled = true;
      dispatchAllIdle();

      if (tasksTotal === 0) {
        resolveAllTasks();
      }
      await allTasksPromise;
      await brainChain;

      // 8. Run final monitor audit across all N agents while isolates are alive.
      await monitor.pollAll();
      const monitorReport = monitor.getReport();

      // 9. Verify Master's BrainStorageEngine hash chain.
      const masterChain = await brain.verifyChain();

      // 10. Shut down all N V8 isolates cleanly.
      await shutdownWorkers();

      // 11. Audit master mutant root.
      const masterAuditRes = runMutant(this.mutantBin, [
        "audit",
        "--root",
        mutantRoot,
        "--json",
      ]);
      const masterAudit = masterAuditRes.json ?? {
        valid: false,
        error: masterAuditRes.stderr || "noether-mutant audit failed",
      };

      const elapsedMs = Math.round((performance.now() - startTime) * 1000) / 1000;

      return {
        master: "noether",
        planId: plan.plan_id,
        family: this.family,
        n: plan.n,
        monitorMode: this.monitorMode,
        monitorCount: monitorReport.monitorCount,
        tasksTotal,
        tasksCompleted,
        tasksSucceeded,
        tasksRejected,
        agentStats: agentRecords.map((r) => ({
          ...r.stats,
          elapsedMs: Math.round(r.stats.elapsedMs * 1000) / 1000,
        })),
        monitorReport,
        masterChainValid: Boolean(masterChain?.valid === true),
        masterAudit,
        elapsedMs,
      };
    } finally {
      await shutdownWorkers();
      try {
        sqlAdapter.raw.close();
      } catch {
        // ignore close errors
      }
    }
  }
}
