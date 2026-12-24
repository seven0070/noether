// Real browser Web Worker V8 Isolate running Noether's compiled noether.wasm.
// Pure Web APIs only (zero Node imports, zero external dependencies).
// Each Web Worker executes in its own V8 Isolate (separate heap, event loop,
// V8 Sandbox memory-write cage, and zero DOM/cookie/localStorage access).

let isolateId = "v8-0";
let wasmReady = false;
let bootTimeMs = 0;
let tasksRun = 0;
let verifiedCount = 0;
let quarantinedCount = 0;

function nowMs() {
  return typeof performance !== "undefined" && typeof performance.now === "function"
    ? performance.now()
    : Date.now();
}

async function bootGoWasm({ wasmModule, wasmBytes, wasmUrl, wasmExecSource }) {
  if (wasmReady && globalThis.__noetherWasmReady) {
    return;
  }
  const t0 = nowMs();

  if (typeof globalThis.Go !== "function") {
    let shim = wasmExecSource;
    if (!shim && typeof fetch === "function") {
      const resp = await fetch("/wasm/wasm_exec.js");
      if (!resp.ok) throw new Error(`Failed to fetch wasm_exec.js: ${resp.status}`);
      shim = await resp.text();
    }
    if (!shim) {
      throw new Error("Missing wasm_exec.js runtime shim");
    }
    new Function(shim)();
  }

  const go = new globalThis.Go();
  let instance;
  if (wasmModule instanceof WebAssembly.Module) {
    instance = await WebAssembly.instantiate(wasmModule, go.importObject);
  } else if (wasmBytes) {
    const res = await WebAssembly.instantiate(wasmBytes, go.importObject);
    instance = res.instance;
  } else if (typeof fetch === "function") {
    const url = wasmUrl || "/wasm/noether.wasm";
    const resp = await fetch(url);
    if (!resp.ok) throw new Error(`Failed to fetch ${url}: ${resp.status}`);
    if (typeof WebAssembly.instantiateStreaming === "function") {
      try {
        const res = await WebAssembly.instantiateStreaming(resp.clone(), go.importObject);
        instance = res.instance;
      } catch {
        const buf = await resp.arrayBuffer();
        const res = await WebAssembly.instantiate(buf, go.importObject);
        instance = res.instance;
      }
    } else {
      const buf = await resp.arrayBuffer();
      const res = await WebAssembly.instantiate(buf, go.importObject);
      instance = res.instance;
    }
  } else {
    throw new Error("No wasmModule, wasmBytes, or wasmUrl provided");
  }

  go.run(instance).catch((err) => {
    self.postMessage({
      type: "error",
      isolateId,
      error: `noether-wasm exited: ${err?.message || String(err)}`,
    });
  });

  if (!globalThis.__noetherWasmReady) {
    throw new Error("noether-wasm failed to register global exports");
  }

  wasmReady = true;
  bootTimeMs = Date.now();
  const bootMs = Math.round((nowMs() - t0) * 100) / 100;
  self.postMessage({
    type: "ready",
    isolateId,
    bootMs,
    wasmReady: true,
    tasksRun,
    verifiedCount,
    quarantinedCount,
  });
}

function runTask(task) {
  const t0 = nowMs();
  const kind = task.kind;
  let result;
  let ok = false;
  let quarantined = false;

  try {
    if (!wasmReady || !globalThis.__noetherWasmReady) {
      throw new Error("Wasm runtime not initialized in this V8 isolate");
    }
    if (kind === "verify_cert") {
      const text = typeof task.cert === "string" ? task.cert : JSON.stringify(task.cert);
      result = JSON.parse(globalThis.noetherVerifyCert(text));
      ok = Boolean(result.valid);
      quarantined = !ok;
    } else if (kind === "verify_drat") {
      result = JSON.parse(globalThis.noetherVerifyDRAT(String(task.cnf), String(task.drat)));
      ok = Boolean(result.valid);
      quarantined = !ok;
    } else if (kind === "translate") {
      result = JSON.parse(globalThis.noetherTranslate(String(task.source), String(task.target || "english")));
      ok = Boolean(result.ok);
    } else if (kind === "audit_ledger") {
      result = JSON.parse(globalThis.noetherAuditLedger(String(task.jsonl)));
      ok = Boolean(result.valid);
      quarantined = !ok;
    } else {
      result = { ok: false, valid: false, error: `Unknown task kind: ${kind}` };
      ok = false;
    }
  } catch (err) {
    result = { ok: false, valid: false, error: err?.message || String(err) };
    ok = false;
    if (kind === "verify_cert" || kind === "verify_drat" || kind === "audit_ledger") {
      quarantined = true;
    }
  }

  tasksRun += 1;
  if (ok) verifiedCount += 1;
  if (quarantined) quarantinedCount += 1;

  const elapsedMs = Math.round((nowMs() - t0) * 100) / 100;
  self.postMessage({
    type: "task_result",
    isolateId,
    taskId: task.taskId,
    kind,
    ok,
    quarantined,
    result,
    elapsedMs,
    tasksRun,
    verifiedCount,
    quarantinedCount,
  });

  // Immediately signal ready so the isolate keeps on swarming.
  self.postMessage({
    type: "ready",
    isolateId,
    wasmReady,
    tasksRun,
    verifiedCount,
    quarantinedCount,
  });
}

self.addEventListener("message", async (event) => {
  const msg = event && event.data ? event.data : event;
  if (!msg || typeof msg !== "object") return;

  if (msg.type === "init") {
    isolateId = String(msg.isolateId || isolateId);
    try {
      await bootGoWasm(msg);
    } catch (err) {
      self.postMessage({
        type: "error",
        isolateId,
        error: err?.message || String(err),
      });
    }
    return;
  }

  if (msg.type === "task") {
    runTask(msg.task || {});
    return;
  }

  if (msg.type === "ping") {
    self.postMessage({
      type: "pong",
      pingId: msg.pingId,
      isolateId,
      wasmReady,
      tasksRun,
      verifiedCount,
      quarantinedCount,
      uptimeMs: bootTimeMs ? Date.now() - bootTimeMs : 0,
    });
  }
});
