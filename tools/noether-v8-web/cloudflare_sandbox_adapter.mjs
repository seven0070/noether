// Optional Cloudflare Sandbox SDK v1.0 adapter (zero npm deps in core).
// Matches @cloudflare/sandbox 1.x architecture:
//   - Durable Object owns `this.ctx.container`
//   - `container.start({ image: container.images.sandbox, enableInternet: false })`
//   - `new Files(container)` streams files in/out of the Linux sandbox
//   - Named routing via `env.SANDBOX.getByName(ownerId)`
//
// Honest distinction:
//   - @cloudflare/sandbox v1.0 runs Linux sandboxes (Durable Object + Container).
//   - Browser Web Workers / Cloudflare Dynamic Workers run JS/Wasm V8 isolates.
//   - This adapter lets Noether reuse unused named sandboxes, scan for idle or
//     orphaned instances (guarding booting sandboxes per cloudflare/sandbox-sdk#928),
//     and keep outbound internet disabled by default.

export class CloudflareSandboxAdapter {
  constructor(options = {}) {
    this.sandboxNamespace = options.sandboxNamespace || null;
    this.FilesClass = options.FilesClass || null;
    this.idleAfterMs = options.idleAfterMs ?? 30_000;
    this.bootGraceMs = options.bootGraceMs ?? 15_000;
    this.enableInternet = Boolean(options.enableInternet ?? false);
    this.registry = new Map();
    this.checkpoints = [];
  }

  _requireNamespace() {
    if (!this.sandboxNamespace || typeof this.sandboxNamespace.getByName !== "function") {
      throw new Error(
        "Missing Cloudflare Durable Object namespace with getByName(name) binding"
      );
    }
    return this.sandboxNamespace;
  }

  // Acquire a named sandbox (reusing an existing unused entry when available).
  acquire(name, { now = Date.now() } = {}) {
    if (!name || typeof name !== "string") {
      throw new Error("Sandbox name must be a non-empty string");
    }
    const ns = this._requireNamespace();
    const existing = this.registry.get(name);
    if (existing && !existing.destroyed) {
      existing.lastActiveAt = now;
      existing.leased = true;
      existing.reuseCount += 1;
      return { reused: true, record: { ...existing } };
    }

    // Reuse any unused/released registry entry before allocating a new stub.
    for (const entry of this.registry.values()) {
      if (!entry.destroyed && !entry.leased && !entry.pinned && entry.state === "ready") {
        entry.ownerName = name;
        entry.leased = true;
        entry.lastActiveAt = now;
        entry.reuseCount += 1;
        return { reused: true, record: { ...entry } };
      }
    }

    const stub = ns.getByName(name);
    const record = {
      name,
      ownerName: name,
      stub,
      state: "ready",
      leased: true,
      pinned: false,
      destroyed: false,
      createdAt: now,
      lastActiveAt: now,
      reuseCount: 0,
      tasksRun: 0,
      enableInternet: this.enableInternet,
    };
    this.registry.set(name, record);
    return { reused: false, record: { ...record } };
  }

  release(name, { now = Date.now() } = {}) {
    const rec = this.registry.get(name);
    if (!rec) return false;
    rec.leased = false;
    rec.lastActiveAt = now;
    return true;
  }

  // Runs a script inside a real @cloudflare/sandbox v1.0 Durable Object container
  // using the documented container.start + Files + exec contract.
  async runInContainer({ container, scriptPath = "/workspace/task.sh", script, command = ["sh", "task.sh"], cwd = "/workspace" }) {
    if (!container) {
      throw new Error("The container binding is not configured");
    }
    if (!container.running) {
      container.start({
        image: container.images?.sandbox,
        enableInternet: this.enableInternet,
      });
    }
    if (!this.FilesClass) {
      throw new Error("FilesClass (@cloudflare/sandbox Files) must be provided to write scripts");
    }
    const files = new this.FilesClass(container);
    await files.writeFile(scriptPath, script);
    const proc = await container.exec(command, { cwd });
    const { exitCode, stdout, stderr } = await proc.output();
    const decoder = new TextDecoder();
    return {
      exitCode,
      stdout: stdout ? decoder.decode(stdout) : "",
      stderr: stderr ? decoder.decode(stderr) : "",
      enableInternet: this.enableInternet,
    };
  }

  scanUnused({ now = Date.now(), idleAfterMs = this.idleAfterMs } = {}) {
    const unusedIds = [];
    const orphanedIds = [];
    const activeIds = [];

    for (const rec of this.registry.values()) {
      if (rec.destroyed) continue;
      const idleMs = Math.max(0, now - rec.lastActiveAt);
      if (rec.state === "booting") {
        if (idleMs < this.bootGraceMs) {
          activeIds.push(rec.name);
        } else {
          orphanedIds.push(rec.name);
        }
        continue;
      }
      if (rec.state === "error") {
        orphanedIds.push(rec.name);
        continue;
      }
      if (rec.leased || rec.pinned) {
        activeIds.push(rec.name);
        continue;
      }
      if (rec.tasksRun === 0 || idleMs >= idleAfterMs) {
        unusedIds.push(rec.name);
      } else {
        activeIds.push(rec.name);
      }
    }

    return {
      scannedAt: new Date(now).toISOString(),
      unusedIds,
      orphanedIds,
      activeIds,
      reclaimableCount: unusedIds.length + orphanedIds.length,
    };
  }

  async reclaimUnused({ now = Date.now(), idleAfterMs = this.idleAfterMs, maxKeepWarm = 0 } = {}) {
    const scan = this.scanUnused({ now, idleAfterMs });
    const keep = new Set(scan.unusedIds.slice(0, maxKeepWarm));
    const toReclaim = [
      ...scan.orphanedIds,
      ...scan.unusedIds.filter((id) => !keep.has(id)),
    ];

    const reclaimed = [];
    for (const id of toReclaim) {
      const rec = this.registry.get(id);
      if (!rec) continue;
      // Checkpoint metadata before destroying (analogous to DirectoryBackup).
      this.checkpoints.push({
        name: rec.name,
        ownerName: rec.ownerName,
        tasksRun: rec.tasksRun,
        reuseCount: rec.reuseCount,
        checkpointedAt: new Date(now).toISOString(),
      });
      if (rec.stub && typeof rec.stub.destroy === "function") {
        await rec.stub.destroy();
      }
      rec.destroyed = true;
      rec.leased = false;
      reclaimed.push(id);
    }

    return { scan, reclaimed, keptWarm: Array.from(keep) };
  }
}
