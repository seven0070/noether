// Noether Web V8 Isolate Engine controller.
// Compiles noether.wasm ONCE and transfers the WebAssembly.Module to N real
// Web Worker V8 isolates (or injectable WorkerFactory for Node.js tests).
// Zero external dependencies; pure standard Web APIs.

export const GENESIS_HASH =
  "0000000000000000000000000000000000000000000000000000000000000000";
export const MAX_ISOLATES = 16;

const encoder = new TextEncoder();

export async function sha256Hex(text) {
  const digest = await globalThis.crypto.subtle.digest("SHA-256", encoder.encode(text));
  const bytes = new Uint8Array(digest);
  let hex = "";
  for (let i = 0; i < bytes.length; i++) {
    hex += bytes[i].toString(16).padStart(2, "0");
  }
  return hex;
}

function defaultWorkerFactory(workerUrl) {
  return new Worker(workerUrl, { type: "module" });
}

export class WebV8IsolateEngine {
  constructor(options = {}) {
    this.workerUrl = options.workerUrl || "./isolate_worker.mjs";
    this.wasmUrl = options.wasmUrl || "/wasm/noether.wasm";
    this.wasmExecUrl = options.wasmExecUrl || "/wasm/wasm_exec.js";
    this.workerFactory = options.workerFactory || defaultWorkerFactory;
    this.wasmModule = options.wasmModule || null;
    this.wasmExecSource = options.wasmExecSource || null;
    this.pingTimeoutMs = options.pingTimeoutMs || 5000;
    this.defaultIdleAfterMs = options.idleAfterMs ?? 30_000;
    this.bootGraceMs = options.bootGraceMs ?? 15_000;

    this.onStateChange = options.onStateChange || (() => {});
    this.onTaskResult = options.onTaskResult || (() => {});
    this.onLog = options.onLog || (() => {});
    this.onScan = options.onScan || (() => {});

    this.isolates = new Map();
    this.checkpoints = [];
    this.nextSeq = 0;
    this.pingSeq = 0;
    this.reusedTotal = 0;
    this.reclaimedTotal = 0;
    this.lastScan = null;
    this._scannerTimer = null;
    this.pendingPings = new Map();
    this.pendingSingle = new Map();
    this.auditLog = [];
    this._logChain = Promise.resolve();
    this._activeSwarm = null;
  }

  async ensureWasmCompiled() {
    if (!this.wasmExecSource) {
      const resp = await fetch(this.wasmExecUrl);
      if (!resp.ok) throw new Error(`Failed to fetch ${this.wasmExecUrl}: ${resp.status}`);
      this.wasmExecSource = await resp.text();
    }
    if (!this.wasmModule) {
      const resp = await fetch(this.wasmUrl);
      if (!resp.ok) throw new Error(`Failed to fetch ${this.wasmUrl}: ${resp.status}`);
      if (typeof WebAssembly.compileStreaming === "function") {
        try {
          this.wasmModule = await WebAssembly.compileStreaming(resp.clone());
        } catch {
          const buf = await resp.arrayBuffer();
          this.wasmModule = await WebAssembly.compile(buf);
        }
      } else {
        const buf = await resp.arrayBuffer();
        this.wasmModule = await WebAssembly.compile(buf);
      }
    }
    return this.wasmModule;
  }

  getActiveIsolates() {
    return Array.from(this.isolates.values()).filter(
      (rec) => rec.state !== "terminated" && rec.state !== "error"
    );
  }

  _classifyIsolate(rec, now = Date.now(), idleAfterMs = this.defaultIdleAfterMs, includeNeverUsed = true, includeOrphans = true) {
    const idleMs = Math.max(0, now - (rec.lastActiveAt || rec.createdAt || now));
    if (rec.state === "terminated") {
      return { classification: "terminated", unused: false, idleMs, reason: "already terminated" };
    }
    if (rec.state === "error") {
      return {
        classification: "orphaned",
        unused: includeOrphans,
        idleMs,
        reason: rec.error ? `error: ${rec.error}` : "errored isolate",
      };
    }
    // Never tear down a booting isolate inside its boot grace window
    // (lesson from cloudflare/sandbox-sdk#928).
    if (rec.state === "booting") {
      const bootAgeMs = Math.max(0, now - (rec.createdAt || now));
      if (bootAgeMs < this.bootGraceMs) {
        return { classification: "active", unused: false, idleMs, reason: "booting within grace window" };
      }
      return {
        classification: "orphaned",
        unused: includeOrphans,
        idleMs: bootAgeMs,
        reason: `stuck booting > ${this.bootGraceMs}ms`,
      };
    }
    if (rec.busy || rec.state === "working") {
      return { classification: "active", unused: false, idleMs, reason: "executing task" };
    }
    if (rec.pinned) {
      return { classification: "active", unused: false, idleMs, reason: "pinned (keepAlive)" };
    }
    if (rec.ownerId) {
      return { classification: "active", unused: false, idleMs, reason: `leased to ${rec.ownerId}` };
    }
    if (includeNeverUsed && rec.tasksRun === 0) {
      return { classification: "unused_never_run", unused: true, idleMs, reason: "never ran a task" };
    }
    if (idleMs >= idleAfterMs) {
      return {
        classification: "unused_idle",
        unused: true,
        idleMs,
        reason: `idle ${idleMs}ms >= ${idleAfterMs}ms`,
      };
    }
    return { classification: "active", unused: false, idleMs, reason: `recently active (${idleMs}ms ago)` };
  }

  snapshot() {
    const now = Date.now();
    return Array.from(this.isolates.values()).map((rec) => {
      const info = this._classifyIsolate(rec, now, this.defaultIdleAfterMs, true, true);
      return {
        isolateId: rec.isolateId,
        state: rec.state,
        bootMs: rec.bootMs,
        tasksRun: rec.tasksRun,
        verifiedCount: rec.verifiedCount,
        quarantinedCount: rec.quarantinedCount,
        lastLatencyMs: rec.lastLatencyMs,
        monitorId: rec.monitorId,
        lastHeartbeat: rec.lastHeartbeat,
        error: rec.error,
        ownerId: rec.ownerId || null,
        leased: Boolean(rec.ownerId),
        pinned: Boolean(rec.pinned),
        reuseCount: rec.reuseCount || 0,
        idleMs: info.idleMs,
        unused: info.unused,
        classification: info.classification,
        classificationReason: info.reason,
      };
    });
  }

  _emitState() {
    this.onStateChange(this.snapshot());
  }

  _appendLog(event) {
    this._logChain = this._logChain.then(async () => {
      const seq = this.auditLog.length + 1;
      const prev_hash =
        this.auditLog.length > 0 ? this.auditLog[this.auditLog.length - 1].entry_hash : GENESIS_HASH;
      const entry = {
        seq,
        timestamp: new Date().toISOString(),
        type: event.type,
        isolateId: event.isolateId || "master",
        taskId: event.taskId || null,
        ok: event.ok ?? true,
        summary: event.summary || "",
        prev_hash,
      };
      entry.entry_hash = await sha256Hex(JSON.stringify(entry));
      this.auditLog.push(entry);
      this.onLog(entry);
      return entry;
    });
    return this._logChain;
  }

  async verifyAuditChain() {
    await this._logChain;
    let expectedPrev = GENESIS_HASH;
    for (let i = 0; i < this.auditLog.length; i++) {
      const row = this.auditLog[i];
      if (row.prev_hash !== expectedPrev) {
        return { valid: false, entries: this.auditLog.length, brokenAtSeq: row.seq };
      }
      const { entry_hash, ...rest } = row;
      const recomputed = await sha256Hex(JSON.stringify(rest));
      if (recomputed !== entry_hash) {
        return { valid: false, entries: this.auditLog.length, brokenAtSeq: row.seq };
      }
      expectedPrev = entry_hash;
    }
    return { valid: true, entries: this.auditLog.length, headHash: expectedPrev };
  }

  async spawn(n) {
    const count = Math.floor(Number(n));
    if (!Number.isFinite(count) || count < 1 || count > MAX_ISOLATES) {
      throw new Error(`Isolate count N must be between 1 and ${MAX_ISOLATES}`);
    }
    this.terminateAll();
    this.nextSeq = 0;
    await this.ensureWasmCompiled();

    const created = [];
    for (let i = 0; i < count; i++) {
      created.push(this._createIsolateRecord());
    }
    // Wait for ALL N V8 isolates to finish booting (allBooted barrier).
    await Promise.all(created.map((rec) => rec.bootPromise));
    await this._appendLog({
      type: "SPAWN",
      ok: true,
      summary: `Spawned ${count} real V8 isolates sharing compiled noether.wasm`,
    });
    return this.snapshot();
  }

  async spawnOne() {
    const active = this.getActiveIsolates();
    if (active.length >= MAX_ISOLATES) {
      throw new Error(`Maximum ${MAX_ISOLATES} active isolates reached`);
    }
    await this.ensureWasmCompiled();
    const rec = this._createIsolateRecord();
    await rec.bootPromise;
    await this._appendLog({
      type: "SPAWN_ONE",
      isolateId: rec.isolateId,
      ok: true,
      summary: `Spawned ${rec.isolateId} (${rec.bootMs}ms boot)`,
    });
    return this.snapshot();
  }

  _createIsolateRecord() {
    const idx = this.nextSeq++;
    const isolateId = `v8-${idx}`;
    const worker = this.workerFactory(this.workerUrl, { isolateId });

    let resolveBoot;
    let rejectBoot;
    const bootPromise = new Promise((resolve, reject) => {
      resolveBoot = resolve;
      rejectBoot = reject;
    });

    const now = Date.now();
    const rec = {
      isolateId,
      index: idx,
      worker,
      state: "booting",
      bootMs: 0,
      tasksRun: 0,
      verifiedCount: 0,
      quarantinedCount: 0,
      lastLatencyMs: 0,
      monitorId: `monitor-${idx}`,
      lastHeartbeat: null,
      error: null,
      createdAt: now,
      lastActiveAt: now,
      ownerId: null,
      leasedAt: null,
      pinned: false,
      reuseCount: 0,
      busy: false,
      ready: false,
      bootSettled: false,
      queue: [],
      bootPromise,
      _resolveBoot: resolveBoot,
      _rejectBoot: rejectBoot,
    };

    const onMessage = (raw) => {
      const msg = raw && raw.data ? raw.data : raw;
      if (!msg || typeof msg !== "object") return;

      if (msg.type === "ready") {
        rec.ready = true;
        if (!rec.bootSettled) {
          rec.bootSettled = true;
          rec.bootMs = Number(msg.bootMs || 0);
          rec.state = "ready";
          rec.lastActiveAt = Date.now();
          rec._resolveBoot(rec);
        } else if (rec.state !== "terminated") {
          rec.state = "ready";
        }
        this._emitState();
        if (this._activeSwarm) {
          this._activeSwarm.dispatchNext(rec);
        }
        return;
      }

      if (msg.type === "task_result") {
        rec.busy = false;
        rec.lastActiveAt = Date.now();
        rec.tasksRun = Number(msg.tasksRun ?? rec.tasksRun + 1);
        rec.verifiedCount = Number(msg.verifiedCount ?? rec.verifiedCount);
        rec.quarantinedCount = Number(msg.quarantinedCount ?? rec.quarantinedCount);
        rec.lastLatencyMs = Number(msg.elapsedMs || 0);
        rec.state = msg.quarantined ? "quarantined" : "ready";
        this._emitState();
        this.onTaskResult(msg);
        this._appendLog({
          type: msg.ok ? "VERIFIED" : msg.quarantined ? "QUARANTINED" : "FAILED",
          isolateId,
          taskId: msg.taskId,
          ok: Boolean(msg.ok),
          summary: `${msg.kind} (${msg.elapsedMs}ms) -> ${msg.ok ? "PASS" : msg.result?.error || "REJECTED"}`,
        });

        const single = this.pendingSingle.get(msg.taskId);
        if (single) {
          this.pendingSingle.delete(msg.taskId);
          single.resolve(msg);
        } else if (this._activeSwarm) {
          this._activeSwarm.onResult(rec, msg);
        }
        return;
      }

      if (msg.type === "pong") {
        rec.lastHeartbeat = new Date().toISOString();
        const pending = this.pendingPings.get(msg.pingId);
        if (pending) {
          clearTimeout(pending.timer);
          this.pendingPings.delete(msg.pingId);
          pending.resolve(msg);
        }
        this._emitState();
        return;
      }

      if (msg.type === "error") {
        rec.state = "error";
        rec.error = msg.error || "isolate error";
        rec.busy = false;
        rec.ready = false;
        if (!rec.bootSettled) {
          rec.bootSettled = true;
          rec._rejectBoot(new Error(rec.error));
        }
        this._emitState();
        this._appendLog({
          type: "ERROR",
          isolateId,
          ok: false,
          summary: rec.error,
        });
        if (this._activeSwarm) {
          this._activeSwarm.onFailure(rec, rec.error);
        }
      }
    };

    const onError = (err) => {
      onMessage({ type: "error", error: err?.message || String(err) });
    };

    if (typeof worker.addEventListener === "function") {
      worker.addEventListener("message", onMessage);
      worker.addEventListener("error", onError);
    } else if (typeof worker.on === "function") {
      worker.on("message", onMessage);
      worker.on("error", onError);
    }

    this.isolates.set(isolateId, rec);
    this._emitState();

    worker.postMessage({
      type: "init",
      isolateId,
      wasmModule: this.wasmModule,
      wasmExecSource: this.wasmExecSource,
    });

    return rec;
  }

  terminateOne(isolateId) {
    const rec = this.isolates.get(isolateId);
    if (!rec) return false;
    try {
      rec.worker.terminate();
    } catch {
      // Ignore already-terminated workers.
    }
    rec.state = "terminated";
    rec.ownerId = null;
    rec.leasedAt = null;
    rec.ready = false;
    rec.busy = false;
    this._emitState();
    this._appendLog({
      type: "TERMINATE",
      isolateId,
      ok: true,
      summary: `Terminated ${isolateId}`,
    });
    return true;
  }

  terminateAll() {
    this.stopIdleScanner();
    for (const id of Array.from(this.isolates.keys())) {
      const rec = this.isolates.get(id);
      if (rec && rec.state !== "terminated") {
        try {
          rec.worker.terminate();
        } catch {
          // Ignore already-terminated workers.
        }
        rec.state = "terminated";
        rec.ownerId = null;
        rec.leasedAt = null;
        rec.ready = false;
        rec.busy = false;
      }
    }
    this.isolates.clear();
    for (const pending of this.pendingPings.values()) {
      clearTimeout(pending.timer);
      pending.reject(new Error("engine terminated"));
    }
    this.pendingPings.clear();
    for (const pending of this.pendingSingle.values()) {
      pending.reject(new Error("engine terminated"));
    }
    this.pendingSingle.clear();
    this._activeSwarm = null;
    this._emitState();
  }

  pingIsolate(isolateId) {
    const rec = this.isolates.get(isolateId);
    if (!rec || rec.state === "terminated" || rec.state === "error") {
      return Promise.reject(new Error(`Isolate ${isolateId} is unavailable`));
    }
    const pingId = `ping-${++this.pingSeq}`;
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        this.pendingPings.delete(pingId);
        reject(new Error(`Monitor ping timeout for ${isolateId}`));
      }, this.pingTimeoutMs);
      if (typeof timer.unref === "function") timer.unref();
      this.pendingPings.set(pingId, { resolve, reject, timer });
      rec.worker.postMessage({ type: "ping", pingId });
    });
  }

  async monitorAll({ mode = "separate" } = {}) {
    const active = this.getActiveIsolates();
    const monitorCount = mode === "combined" ? 1 : active.length;
    const checks = await Promise.all(
      active.map(async (rec) => {
        const monitorId = mode === "combined" ? "monitor-combined" : `monitor-${rec.index}`;
        rec.monitorId = monitorId;
        try {
          const pong = await this.pingIsolate(rec.isolateId);
          return {
            isolateId: rec.isolateId,
            monitorId,
            healthy: Boolean(pong.wasmReady),
            tasksRun: pong.tasksRun,
            verifiedCount: pong.verifiedCount,
            quarantinedCount: pong.quarantinedCount,
            uptimeMs: pong.uptimeMs,
          };
        } catch (err) {
          return {
            isolateId: rec.isolateId,
            monitorId,
            healthy: false,
            error: err?.message || String(err),
          };
        }
      })
    );
    return {
      mode,
      monitorCount,
      allHealthy: checks.every((c) => c.healthy),
      checks,
    };
  }

  dispatchSingle(isolateId, task) {
    const rec = this.isolates.get(isolateId);
    if (!rec || rec.state === "terminated" || rec.state === "error") {
      return Promise.reject(new Error(`Isolate ${isolateId} is unavailable`));
    }
    const taskId = task.taskId || `single-${Date.now()}-${Math.floor(Math.random() * 1000)}`;
    const fullTask = { ...task, taskId };
    return new Promise((resolve, reject) => {
      this.pendingSingle.set(taskId, { resolve, reject });
      rec.busy = true;
      rec.state = "working";
      this._emitState();
      rec.worker.postMessage({ type: "task", task: fullTask });
    });
  }

  async runSwarm(tasks, { monitorMode = "separate" } = {}) {
    const active = this.getActiveIsolates();
    if (active.length === 0) {
      throw new Error("No active V8 isolates; call spawn(n) first");
    }
    const t0 = Date.now();
    for (const rec of active) {
      rec.queue = [];
      rec.monitorId = monitorMode === "combined" ? "monitor-combined" : `monitor-${rec.index}`;
    }

    const overflow = [];
    tasks.forEach((task, idx) => {
      const target = active[idx % active.length];
      target.queue.push({ ...task, taskId: task.taskId || `task-${idx}` });
    });

    const results = [];
    const perIsolateRun = new Map(active.map((r) => [r.isolateId, 0]));
    let completed = 0;
    let succeeded = 0;
    let quarantined = 0;

    let resolveDone;
    const donePromise = new Promise((resolve) => {
      resolveDone = resolve;
    });

    const claimNext = (rec) => {
      if (rec.queue.length > 0) return rec.queue.shift();
      if (overflow.length > 0) return overflow.shift();
      // Fair work-stealing: never steal initial task from a healthy peer with 0 tasks run.
      let donor = null;
      for (const other of active) {
        if (other.isolateId === rec.isolateId || other.queue.length === 0) continue;
        const canSteal =
          other.state === "error" ||
          other.state === "terminated" ||
          (perIsolateRun.get(other.isolateId) || 0) >= 1;
        if (!canSteal) continue;
        if (!donor || other.queue.length > donor.queue.length) {
          donor = other;
        }
      }
      return donor ? donor.queue.shift() : null;
    };

    const dispatchNext = (rec) => {
      if (rec.busy || !rec.ready || rec.state === "terminated" || rec.state === "error") return;
      const next = claimNext(rec);
      if (!next) return;
      rec.busy = true;
      rec.state = "working";
      this._emitState();
      rec.worker.postMessage({ type: "task", task: next });
    };

    this._activeSwarm = {
      dispatchNext,
      onResult: (rec, msg) => {
        results.push(msg);
        completed += 1;
        perIsolateRun.set(rec.isolateId, (perIsolateRun.get(rec.isolateId) || 0) + 1);
        if (msg.ok) succeeded += 1;
        if (msg.quarantined) quarantined += 1;
        if (completed >= tasks.length) {
          resolveDone();
        }
      },
      onFailure: (rec) => {
        if (rec.queue.length > 0) {
          overflow.push(...rec.queue);
          rec.queue.length = 0;
        }
        for (const other of active) dispatchNext(other);
        if (active.every((r) => r.state === "error" || r.state === "terminated")) {
          resolveDone();
        }
      },
    };

    for (const rec of active) {
      dispatchNext(rec);
    }

    if (tasks.length === 0) resolveDone();
    await donePromise;
    this._activeSwarm = null;

    const monitorReport = await this.monitorAll({ mode: monitorMode });
    const chain = await this.verifyAuditChain();

    return {
      isolateCount: active.length,
      monitorMode,
      monitorCount: monitorReport.monitorCount,
      tasksTotal: tasks.length,
      tasksCompleted: completed,
      tasksSucceeded: succeeded,
      tasksQuarantined: quarantined,
      perIsolateTasks: Object.fromEntries(perIsolateRun),
      monitorReport,
      chain,
      elapsedMs: Date.now() - t0,
      results,
    };
  }

  scanUnusedIsolates({
    now = Date.now(),
    idleAfterMs = this.defaultIdleAfterMs,
    includeNeverUsed = true,
    includeOrphans = true,
    log = true,
  } = {}) {
    const activeIds = [];
    const unusedNeverRunIds = [];
    const unusedIdleIds = [];
    const orphanedIds = [];
    const pinnedIds = [];
    const entries = [];

    for (const rec of this.isolates.values()) {
      const info = this._classifyIsolate(rec, now, idleAfterMs, includeNeverUsed, includeOrphans);
      if (rec.pinned && rec.state !== "terminated") pinnedIds.push(rec.isolateId);
      if (info.classification === "active") activeIds.push(rec.isolateId);
      else if (info.classification === "unused_never_run") unusedNeverRunIds.push(rec.isolateId);
      else if (info.classification === "unused_idle") unusedIdleIds.push(rec.isolateId);
      else if (info.classification === "orphaned") orphanedIds.push(rec.isolateId);

      if (rec.state !== "terminated") {
        entries.push({
          isolateId: rec.isolateId,
          state: rec.state,
          classification: info.classification,
          unused: info.unused,
          idleMs: info.idleMs,
          tasksRun: rec.tasksRun,
          ownerId: rec.ownerId || null,
          pinned: Boolean(rec.pinned),
          reuseCount: rec.reuseCount || 0,
          reason: info.reason,
        });
      }
    }

    // Reusable pool: prefer never-run isolates first, then longest-idle isolates.
    const idleSorted = unusedIdleIds.slice().sort((a, b) => {
      const ra = this.isolates.get(a);
      const rb = this.isolates.get(b);
      return (ra?.lastActiveAt || 0) - (rb?.lastActiveAt || 0);
    });
    const reusableIds = [...unusedNeverRunIds, ...idleSorted];
    const reclaimableIds = [
      ...(includeOrphans ? orphanedIds : []),
      ...reusableIds,
    ];

    const report = {
      scannedAt: new Date(now).toISOString(),
      idleAfterMs,
      total: entries.length,
      activeIds,
      pinnedIds,
      unusedNeverRunIds,
      unusedIdleIds,
      orphanedIds,
      reusableIds,
      reclaimableIds,
      reusedTotal: this.reusedTotal,
      reclaimedTotal: this.reclaimedTotal,
      entries,
    };

    this.lastScan = report;
    this.onScan(report);
    if (log) {
      this._appendLog({
        type: "SCAN",
        ok: true,
        summary: `Scanned ${entries.length} isolates: ${reusableIds.length} unused, ${orphanedIds.length} orphaned, ${activeIds.length} active`,
      });
    }
    return report;
  }

  setPinned(isolateId, pinned) {
    const rec = this.isolates.get(isolateId);
    if (!rec || rec.state === "terminated") return false;
    rec.pinned = Boolean(pinned);
    this._emitState();
    this._appendLog({
      type: rec.pinned ? "PIN" : "UNPIN",
      isolateId,
      ok: true,
      summary: rec.pinned ? `Pinned ${isolateId} (keepAlive)` : `Unpinned ${isolateId}`,
    });
    return true;
  }

  releaseSandbox(isolateId) {
    const rec = this.isolates.get(isolateId);
    if (!rec || rec.state === "terminated") return false;
    const prevOwner = rec.ownerId;
    rec.ownerId = null;
    rec.leasedAt = null;
    rec.lastActiveAt = Date.now();
    this._emitState();
    this._appendLog({
      type: "RELEASE",
      isolateId,
      ok: true,
      summary: prevOwner ? `Released ${isolateId} from ${prevOwner}` : `Released ${isolateId} to unused pool`,
    });
    return true;
  }

  // Acquire a named V8 isolate sandbox (modeled on cloudflare/sandbox-sdk getByName):
  // reuses an existing matching or unused isolate BEFORE spawning a new one.
  async acquireSandbox(ownerId, { idleAfterMs = 0, allowSpawn = true, now = Date.now() } = {}) {
    const name = String(ownerId || "").trim();
    if (!name) {
      throw new Error("Sandbox owner name must be non-empty");
    }

    // 1. Reuse if this owner already holds a healthy isolate.
    for (const rec of this.isolates.values()) {
      if (rec.ownerId === name && rec.state !== "terminated" && rec.state !== "error") {
        rec.lastActiveAt = now;
        rec.reuseCount += 1;
        this.reusedTotal += 1;
        this._emitState();
        await this._appendLog({
          type: "REUSE",
          isolateId: rec.isolateId,
          ok: true,
          summary: `Reused ${rec.isolateId} for owner "${name}" (reuse #${rec.reuseCount})`,
        });
        return { reused: true, isolateId: rec.isolateId, ownerId: name, reuseCount: rec.reuseCount };
      }
    }

    // 2. Scan pool for unused isolates and reuse the best candidate (zero cold compile/boot).
    const scan = this.scanUnusedIsolates({
      now,
      idleAfterMs,
      includeNeverUsed: true,
      includeOrphans: false,
      log: false,
    });
    if (scan.reusableIds.length > 0) {
      const targetId = scan.reusableIds[0];
      const rec = this.isolates.get(targetId);
      if (rec && rec.state !== "terminated" && rec.state !== "error") {
        rec.ownerId = name;
        rec.leasedAt = now;
        rec.lastActiveAt = now;
        rec.reuseCount += 1;
        this.reusedTotal += 1;
        this._emitState();
        await this._appendLog({
          type: "REUSE",
          isolateId: rec.isolateId,
          ok: true,
          summary: `Reused unused ${rec.isolateId} for owner "${name}" (reuse #${rec.reuseCount})`,
        });
        return { reused: true, isolateId: rec.isolateId, ownerId: name, reuseCount: rec.reuseCount };
      }
    }

    // 3. No unused isolate available -> spawn a new one if allowed.
    if (!allowSpawn) {
      throw new Error(`No unused V8 isolates available for owner "${name}"`);
    }
    const before = new Set(this.isolates.keys());
    await this.spawnOne();
    const created = Array.from(this.isolates.values()).find((r) => !before.has(r.isolateId));
    if (!created) {
      throw new Error("Failed to acquire newly spawned isolate");
    }
    created.ownerId = name;
    created.leasedAt = Date.now();
    created.lastActiveAt = created.leasedAt;
    this._emitState();
    await this._appendLog({
      type: "LEASE",
      isolateId: created.isolateId,
      ok: true,
      summary: `Leased new ${created.isolateId} to owner "${name}"`,
    });
    return { reused: false, isolateId: created.isolateId, ownerId: name, reuseCount: 0 };
  }

  // Reclaim unused and orphaned isolates, saving a checkpoint snapshot first
  // (analogous to cloudflare/sandbox-sdk DirectoryBackup before teardown).
  reclaimUnusedIsolates({
    now = Date.now(),
    idleAfterMs = this.defaultIdleAfterMs,
    maxKeepWarm = 0,
    includeNeverUsed = true,
    includeOrphans = true,
    dryRun = false,
  } = {}) {
    const scan = this.scanUnusedIsolates({
      now,
      idleAfterMs,
      includeNeverUsed,
      includeOrphans,
      log: false,
    });
    const warmLimit = Math.max(0, Math.floor(Number(maxKeepWarm) || 0));
    // Prefer keeping already-warm idle isolates (or lowest-seq unused isolates) up to maxKeepWarm.
    const keptWarm = scan.reusableIds.slice(0, warmLimit);
    const keepSet = new Set(keptWarm);

    const toReclaim = [
      ...(includeOrphans ? scan.orphanedIds : []),
      ...scan.reusableIds.filter((id) => !keepSet.has(id)),
    ];

    const reclaimedIds = [];
    const createdCheckpoints = [];

    if (!dryRun) {
      for (const id of toReclaim) {
        const rec = this.isolates.get(id);
        if (!rec || rec.state === "terminated") continue;
        const info = this._classifyIsolate(rec, now, idleAfterMs, includeNeverUsed, includeOrphans);
        const cp = {
          isolateId: rec.isolateId,
          state: rec.state,
          classification: info.classification,
          reason: info.reason,
          tasksRun: rec.tasksRun,
          verifiedCount: rec.verifiedCount,
          quarantinedCount: rec.quarantinedCount,
          reuseCount: rec.reuseCount || 0,
          idleMs: info.idleMs,
          checkpointedAt: new Date(now).toISOString(),
        };
        this.checkpoints.push(cp);
        createdCheckpoints.push(cp);

        try {
          rec.worker.terminate();
        } catch {
          // Ignore already-terminated workers.
        }
        rec.state = "terminated";
        rec.ownerId = null;
        rec.leasedAt = null;
        rec.ready = false;
        rec.busy = false;
        reclaimedIds.push(id);
        this.reclaimedTotal += 1;
      }
      this._emitState();
    }

    this._appendLog({
      type: dryRun ? "SCAN" : "RECLAIM",
      ok: true,
      summary: dryRun
        ? `Dry-run scan: ${toReclaim.length} reclaimable, keeping ${keptWarm.length} warm`
        : `Reclaimed ${reclaimedIds.length} unused/orphaned isolates (kept ${keptWarm.length} warm)`,
    });

    return {
      dryRun,
      scan,
      reclaimedIds: dryRun ? toReclaim : reclaimedIds,
      keptWarmIds: keptWarm,
      checkpoints: createdCheckpoints,
      reclaimedTotal: this.reclaimedTotal,
    };
  }

  startIdleScanner({
    intervalMs = 5000,
    idleAfterMs = this.defaultIdleAfterMs,
    maxKeepWarm = 1,
    autoReclaim = false,
  } = {}) {
    this.stopIdleScanner();
    const every = Math.max(250, Math.floor(Number(intervalMs) || 5000));
    this._scannerTimer = setInterval(() => {
      if (this.isolates.size === 0) return;
      if (autoReclaim) {
        this.reclaimUnusedIsolates({ idleAfterMs, maxKeepWarm, dryRun: false });
      } else {
        this.scanUnusedIsolates({ idleAfterMs, log: false });
      }
    }, every);
    if (typeof this._scannerTimer.unref === "function") {
      this._scannerTimer.unref();
    }
    return true;
  }

  stopIdleScanner() {
    if (this._scannerTimer) {
      clearInterval(this._scannerTimer);
      this._scannerTimer = null;
    }
  }
}
