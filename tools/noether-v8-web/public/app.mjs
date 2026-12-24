import { WebV8IsolateEngine } from "./engine.mjs";

const el = {
  globalStatusDot: document.getElementById("globalStatusDot"),
  activeCountBadge: document.getElementById("activeCountBadge"),
  wasmBadge: document.getElementById("wasmBadge"),
  sandboxBadgeBtn: document.getElementById("sandboxBadgeBtn"),
  sandboxNotice: document.getElementById("sandboxNotice"),
  calmModeBtn: document.getElementById("calmModeBtn"),
  engineStatusText: document.getElementById("engineStatusText"),
  isolateCountSelect: document.getElementById("isolateCountSelect"),
  spawnBtn: document.getElementById("spawnBtn"),
  spawnOneBtn: document.getElementById("spawnOneBtn"),
  terminateAllBtn: document.getElementById("terminateAllBtn"),
  monSeparateBtn: document.getElementById("monSeparateBtn"),
  monCombinedBtn: document.getElementById("monCombinedBtn"),
  pingAllBtn: document.getElementById("pingAllBtn"),
  runMixedSwarmBtn: document.getElementById("runMixedSwarmBtn"),
  runTamperStressBtn: document.getElementById("runTamperStressBtn"),
  metricTasks: document.getElementById("metricTasks"),
  metricVerified: document.getElementById("metricVerified"),
  metricQuarantined: document.getElementById("metricQuarantined"),
  metricUnused: document.getElementById("metricUnused"),
  metricPoolTotals: document.getElementById("metricPoolTotals"),
  metricElapsed: document.getElementById("metricElapsed"),
  metricMonitors: document.getElementById("metricMonitors"),
  metricChain: document.getElementById("metricChain"),
  idleThresholdSelect: document.getElementById("idleThresholdSelect"),
  scanUnusedBtn: document.getElementById("scanUnusedBtn"),
  reclaimUnusedBtn: document.getElementById("reclaimUnusedBtn"),
  autoScanBtn: document.getElementById("autoScanBtn"),
  ownerNameInput: document.getElementById("ownerNameInput"),
  acquireSandboxBtn: document.getElementById("acquireSandboxBtn"),
  scannerSummaryBadge: document.getElementById("scannerSummaryBadge"),
  fixtureStatus: document.getElementById("fixtureStatus"),
  fixtureSelect: document.getElementById("fixtureSelect"),
  targetIsolateSelect: document.getElementById("targetIsolateSelect"),
  tamperBtn: document.getElementById("tamperBtn"),
  dispatchBtn: document.getElementById("dispatchBtn"),
  payloadEditor: document.getElementById("payloadEditor"),
  resultOutput: document.getElementById("resultOutput"),
  gridSummary: document.getElementById("gridSummary"),
  isolateGrid: document.getElementById("isolateGrid"),
  headHashBadge: document.getElementById("headHashBadge"),
  verifyChainBtn: document.getElementById("verifyChainBtn"),
  auditLogBody: document.getElementById("auditLogBody"),
};

let fixtures = null;
let monitorMode = "separate";
let busyAction = false;
let autoScanEnabled = false;
let logRowsRendered = 0;

function formatIdle(ms) {
  if (!Number.isFinite(ms) || ms < 1000) return `${Math.max(0, Math.round(ms || 0))}ms`;
  return `${(ms / 1000).toFixed(1)}s`;
}

function setStatus(text, kind = "idle") {
  el.engineStatusText.textContent = text;
  el.globalStatusDot.className = "status-dot" + (kind === "idle" ? "" : ` ${kind}`);
}

function setBusy(flag) {
  busyAction = flag;
  const controls = [
    el.spawnBtn,
    el.spawnOneBtn,
    el.terminateAllBtn,
    el.pingAllBtn,
    el.runMixedSwarmBtn,
    el.runTamperStressBtn,
    el.scanUnusedBtn,
    el.reclaimUnusedBtn,
    el.acquireSandboxBtn,
    el.dispatchBtn,
  ];
  for (const btn of controls) btn.disabled = flag;
}

function shortHash(hex) {
  if (!hex || hex.length < 16) return String(hex || "—");
  return `${hex.slice(0, 8)}…${hex.slice(-6)}`;
}

function escapeHtml(str) {
  return String(str)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;");
}

function tamperCertText(rawJson) {
  const obj = JSON.parse(rawJson);
  if (Array.isArray(obj.obligations) && obj.obligations[0]?.evidence) {
    const cur = String(obj.obligations[0].evidence.lower_bound ?? "0");
    const num = Number(cur);
    obj.obligations[0].evidence.lower_bound = Number.isFinite(num) ? String(num + 1) : `${cur}_TAMPERED`;
  } else {
    obj.tampered = true;
  }
  return JSON.stringify(obj, null, 2);
}

function updateScannerMetrics(snapshot) {
  const live = snapshot.filter((s) => s.state !== "terminated");
  const unused = live.filter((s) => s.unused).length;
  el.metricUnused.textContent = `${unused} / ${live.length}`;
  el.metricPoolTotals.textContent = `${engine.reusedTotal} / ${engine.reclaimedTotal}`;
  el.scannerSummaryBadge.textContent = `unused: ${unused} · reused: ${engine.reusedTotal} · reclaimed: ${engine.reclaimedTotal}`;
}

function renderIsolates(snapshot) {
  const active = snapshot.filter((s) => s.state !== "terminated" && s.state !== "error");
  el.activeCountBadge.textContent = `N = ${active.length}`;
  el.gridSummary.textContent = `${active.length} active · ${snapshot.length} total · max 16`;
  updateScannerMetrics(snapshot);

  // Keep target dropdown synced with active isolates.
  const prevTarget = el.targetIsolateSelect.value;
  if (active.length === 0) {
    el.targetIsolateSelect.innerHTML = `<option value="">No active isolates</option>`;
  } else {
    el.targetIsolateSelect.innerHTML = active
      .map((s) => `<option value="${escapeHtml(s.isolateId)}">${escapeHtml(s.isolateId)}</option>`)
      .join("");
    if (active.some((s) => s.isolateId === prevTarget)) {
      el.targetIsolateSelect.value = prevTarget;
    }
  }

  if (snapshot.length === 0) {
    el.isolateGrid.innerHTML = `<div class="empty-state">Click <strong>Spawn Isolates</strong> to compile <code>noether.wasm</code> once and boot real Web Worker V8 isolates.</div>`;
    return;
  }

  el.isolateGrid.innerHTML = snapshot
    .map((iso) => {
      const hb = iso.lastHeartbeat ? iso.lastHeartbeat.slice(11, 19) : "—";
      const canAct = iso.state !== "terminated";
      const cardCls = [
        "iso-card",
        `state-${escapeHtml(iso.state)}`,
        iso.unused ? "is-unused" : "",
        iso.pinned ? "is-pinned" : "",
      ]
        .filter(Boolean)
        .join(" ");
      const tags = [];
      if (iso.classification && iso.classification !== "terminated") {
        const tCls = iso.unused ? "tag-unused" : iso.leased ? "tag-leased" : "";
        tags.push(`<span class="tag ${tCls}">${escapeHtml(iso.classification)}</span>`);
      }
      if (iso.ownerId) tags.push(`<span class="tag tag-leased">owner:${escapeHtml(iso.ownerId)}</span>`);
      if (iso.pinned) tags.push(`<span class="tag tag-pinned">pinned</span>`);
      if (iso.reuseCount > 0) tags.push(`<span class="tag">reused:${iso.reuseCount}</span>`);

      return `
        <article class="${cardCls}" data-isolate="${escapeHtml(iso.isolateId)}">
          <div class="iso-top">
            <span class="iso-id">${escapeHtml(iso.isolateId)}</span>
            <span class="pill pill-${escapeHtml(iso.state)}">${escapeHtml(iso.state)}</span>
          </div>
          <div class="tag-row">${tags.join("")}</div>
          <div class="iso-stats">
            <div class="iso-stat"><span>Tasks</span><span>${iso.tasksRun}</span></div>
            <div class="iso-stat"><span>Valid</span><span class="ok-text">${iso.verifiedCount}</span></div>
            <div class="iso-stat"><span>Quar</span><span class="warn-text">${iso.quarantinedCount}</span></div>
          </div>
          <div class="iso-meta">
            <span>boot ${iso.bootMs}ms</span>
            <span>idle ${formatIdle(iso.idleMs)}</span>
          </div>
          <div class="iso-foot">
            <span class="mono muted" style="font-size:11px;">${escapeHtml(iso.monitorId)} · ${hb}</span>
          </div>
          <div class="iso-actions">
            <button
              type="button"
              class="btn btn-sm pin-btn"
              data-pin-id="${escapeHtml(iso.isolateId)}"
              data-pinned="${iso.pinned ? "1" : "0"}"
              ${canAct ? "" : "disabled"}
            >${iso.pinned ? "Unpin" : "Pin"}</button>
            <button
              type="button"
              class="btn btn-sm release-btn"
              data-release-id="${escapeHtml(iso.isolateId)}"
              ${canAct && iso.leased ? "" : "disabled"}
            >Release</button>
            <button
              type="button"
              class="btn btn-danger btn-sm kill-btn"
              data-kill-id="${escapeHtml(iso.isolateId)}"
              ${canAct ? "" : "disabled"}
            >Kill</button>
          </div>
          ${iso.error ? `<div class="mono danger-text" style="font-size:11px;">${escapeHtml(iso.error)}</div>` : ""}
        </article>`;
    })
    .join("");
}

function appendAuditRow(entry) {
  if (logRowsRendered === 0) {
    el.auditLogBody.innerHTML = "";
  }
  logRowsRendered += 1;
  const cls =
    entry.type === "VERIFIED" ||
    entry.type === "SPAWN" ||
    entry.type === "SPAWN_ONE" ||
    entry.type === "REUSE" ||
    entry.type === "LEASE"
      ? "ok-text"
      : entry.type === "QUARANTINED" || entry.type === "RECLAIM"
      ? "warn-text"
      : entry.type === "ERROR" || entry.type === "FAILED"
      ? "danger-text"
      : "muted";

  const tr = document.createElement("tr");
  tr.innerHTML = `
    <td>${entry.seq}</td>
    <td class="${cls}">${escapeHtml(entry.type)}</td>
    <td>${escapeHtml(entry.isolateId)}</td>
    <td>${escapeHtml(entry.taskId || "—")}</td>
    <td>${escapeHtml(entry.summary)}</td>
    <td class="hash-cell" title="${escapeHtml(entry.entry_hash)}">${escapeHtml(shortHash(entry.entry_hash))}</td>
  `;
  el.auditLogBody.prepend(tr);
  el.headHashBadge.textContent = `head: ${shortHash(entry.entry_hash)}`;
  el.metricChain.textContent = `${entry.seq} entries`;
}

const engine = new WebV8IsolateEngine({
  workerUrl: "./isolate_worker.mjs",
  wasmUrl: "/wasm/noether.wasm",
  wasmExecUrl: "/wasm/wasm_exec.js",
  onStateChange: renderIsolates,
  onLog: appendAuditRow,
});

function loadSelectedFixtureIntoEditor() {
  if (!fixtures) return;
  const key = el.fixtureSelect.value;
  if (key === "quartic_auto") {
    el.payloadEditor.value = fixtures.quartic_auto || "";
  } else if (key === "ramsey_r33") {
    el.payloadEditor.value = JSON.stringify(
      {
        cnf: fixtures.ramsey_r33?.cnf || "",
        drat: fixtures.ramsey_r33?.drat || "",
      },
      null,
      2
    );
  } else if (key === "ncore_v7") {
    el.payloadEditor.value = fixtures.ncore_v7 || "";
  } else if (key === "ledger_v7") {
    el.payloadEditor.value = fixtures.ledger_v7 || "";
  }
}

async function fetchFixtures() {
  try {
    const resp = await fetch("/api/fixtures");
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    fixtures = await resp.json();
    el.fixtureStatus.textContent = "Loaded real repo fixtures";
    loadSelectedFixtureIntoEditor();
  } catch (err) {
    el.fixtureStatus.textContent = `Fixture load failed: ${err?.message || err}`;
  }
}

function buildMixedSwarmTasks() {
  const validCert = fixtures.quartic_auto;
  const tamperedCert = tamperCertText(validCert);
  const ramsey = fixtures.ramsey_r33;
  const ncore = fixtures.ncore_v7;
  const ledger = fixtures.ledger_v7;

  const tasks = [];
  for (let i = 0; i < 20; i++) {
    const mod = i % 5;
    if (mod === 0) {
      tasks.push({ taskId: `swarm-${i}-cert`, kind: "verify_cert", cert: validCert });
    } else if (mod === 1) {
      tasks.push({
        taskId: `swarm-${i}-drat`,
        kind: "verify_drat",
        cnf: ramsey.cnf,
        drat: ramsey.drat,
      });
    } else if (mod === 2) {
      tasks.push({
        taskId: `swarm-${i}-translate`,
        kind: "translate",
        source: ncore,
        target: "english",
      });
    } else if (mod === 3) {
      tasks.push({ taskId: `swarm-${i}-ledger`, kind: "audit_ledger", jsonl: ledger });
    } else if (i === 9 || i === 19) {
      tasks.push({ taskId: `swarm-${i}-tampered`, kind: "verify_cert", cert: tamperedCert });
    } else {
      tasks.push({ taskId: `swarm-${i}-cert`, kind: "verify_cert", cert: validCert });
    }
  }
  return tasks;
}

function buildTamperStressTasks() {
  const validCert = fixtures.quartic_auto;
  const tamperedCert = tamperCertText(validCert);
  const tasks = [];
  for (let i = 0; i < 16; i++) {
    if (i % 2 === 0) {
      tasks.push({ taskId: `tamper-${i}-bad`, kind: "verify_cert", cert: tamperedCert });
    } else {
      tasks.push({ taskId: `tamper-${i}-good`, kind: "verify_cert", cert: validCert });
    }
  }
  return tasks;
}

function showSwarmSummary(report) {
  el.metricTasks.textContent = `${report.tasksCompleted} / ${report.tasksTotal}`;
  el.metricVerified.textContent = String(report.tasksSucceeded);
  el.metricQuarantined.textContent = String(report.tasksQuarantined);
  el.metricElapsed.textContent = `${report.elapsedMs} ms`;
  el.metricMonitors.textContent = `${report.monitorCount} (${report.monitorMode})`;
  el.headHashBadge.textContent = `head: ${shortHash(report.chain.headHash)}`;
  el.metricChain.textContent = report.chain.valid
    ? `${report.chain.entries} entries (VALID)`
    : `BROKEN @${report.chain.brokenAtSeq}`;
  el.resultOutput.textContent = JSON.stringify(
    {
      isolateCount: report.isolateCount,
      monitorMode: report.monitorMode,
      monitorCount: report.monitorCount,
      tasksTotal: report.tasksTotal,
      tasksSucceeded: report.tasksSucceeded,
      tasksQuarantined: report.tasksQuarantined,
      elapsedMs: report.elapsedMs,
      perIsolateTasks: report.perIsolateTasks,
      allHealthy: report.monitorReport.allHealthy,
      chainValid: report.chain.valid,
    },
    null,
    2
  );
}

async function ensureActiveIsolates() {
  if (engine.getActiveIsolates().length === 0) {
    const n = Number(el.isolateCountSelect.value) || 4;
    setStatus(`Compiling noether.wasm & spawning ${n} isolates…`, "working");
    await engine.spawn(n);
    el.wasmBadge.textContent = "noether.wasm: compiled (shared)";
    el.wasmBadge.className = "badge badge-ok";
  }
}

el.sandboxBadgeBtn.addEventListener("click", () => {
  const hidden = el.sandboxNotice.classList.toggle("hidden");
  el.sandboxBadgeBtn.setAttribute("aria-expanded", String(!hidden));
});

el.calmModeBtn.addEventListener("click", () => {
  const enabled = document.body.classList.toggle("calm-mode");
  el.calmModeBtn.setAttribute("aria-pressed", String(enabled));
});

el.monSeparateBtn.addEventListener("click", () => {
  monitorMode = "separate";
  el.monSeparateBtn.classList.add("active");
  el.monCombinedBtn.classList.remove("active");
});

el.monCombinedBtn.addEventListener("click", () => {
  monitorMode = "combined";
  el.monCombinedBtn.classList.add("active");
  el.monSeparateBtn.classList.remove("active");
});

el.isolateGrid.addEventListener("click", (event) => {
  const killBtn = event.target.closest(".kill-btn");
  if (killBtn) {
    const id = killBtn.getAttribute("data-kill-id");
    if (id) {
      engine.terminateOne(id);
      setStatus(`Terminated ${id}`, "ready");
    }
    return;
  }
  const pinBtn = event.target.closest(".pin-btn");
  if (pinBtn) {
    const id = pinBtn.getAttribute("data-pin-id");
    const nextPinned = pinBtn.getAttribute("data-pinned") !== "1";
    if (id) {
      engine.setPinned(id, nextPinned);
      setStatus(nextPinned ? `Pinned ${id} (keepAlive)` : `Unpinned ${id}`, "ready");
    }
    return;
  }
  const releaseBtn = event.target.closest(".release-btn");
  if (releaseBtn) {
    const id = releaseBtn.getAttribute("data-release-id");
    if (id) {
      engine.releaseSandbox(id);
      setStatus(`Released ${id} to unused pool`, "ready");
    }
  }
});

el.scanUnusedBtn.addEventListener("click", () => {
  const idleAfterMs = Number(el.idleThresholdSelect.value) || 0;
  const report = engine.scanUnusedIsolates({ idleAfterMs });
  el.resultOutput.textContent = JSON.stringify(report, null, 2);
  renderIsolates(engine.snapshot());
  setStatus(
    `Scan: ${report.reusableIds.length} unused, ${report.orphanedIds.length} orphaned, ${report.activeIds.length} active`,
    "ready"
  );
});

el.reclaimUnusedBtn.addEventListener("click", () => {
  const idleAfterMs = Number(el.idleThresholdSelect.value) || 0;
  const res = engine.reclaimUnusedIsolates({ idleAfterMs, maxKeepWarm: 1 });
  el.resultOutput.textContent = JSON.stringify(res, null, 2);
  setStatus(
    `Reclaimed ${res.reclaimedIds.length} unused/orphaned isolates (kept ${res.keptWarmIds.length} warm)`,
    "ready"
  );
});

el.autoScanBtn.addEventListener("click", () => {
  autoScanEnabled = !autoScanEnabled;
  el.autoScanBtn.setAttribute("aria-pressed", String(autoScanEnabled));
  el.autoScanBtn.textContent = autoScanEnabled ? "Auto-Scan: On (5s)" : "Auto-Scan: Off";
  if (autoScanEnabled) {
    const idleAfterMs = Number(el.idleThresholdSelect.value) || 5000;
    engine.startIdleScanner({ intervalMs: 5000, idleAfterMs, maxKeepWarm: 1, autoReclaim: false });
    setStatus("Auto-scanner enabled (5s interval)", "ready");
  } else {
    engine.stopIdleScanner();
    setStatus("Auto-scanner disabled", "idle");
  }
});

el.acquireSandboxBtn.addEventListener("click", async () => {
  if (busyAction) return;
  setBusy(true);
  try {
    const owner = (el.ownerNameInput.value || "session-alpha").trim();
    const idleAfterMs = Number(el.idleThresholdSelect.value) || 0;
    const res = await engine.acquireSandbox(owner, { idleAfterMs });
    el.wasmBadge.textContent = "noether.wasm: compiled (shared)";
    el.wasmBadge.className = "badge badge-ok";
    el.resultOutput.textContent = JSON.stringify(res, null, 2);
    setStatus(
      res.reused
        ? `Reused unused ${res.isolateId} for "${owner}" (reuse #${res.reuseCount})`
        : `Spawned & leased ${res.isolateId} to "${owner}"`,
      "ready"
    );
  } catch (err) {
    setStatus(`Acquire failed: ${err?.message || err}`, "error");
    el.resultOutput.textContent = JSON.stringify({ error: err?.message || String(err) }, null, 2);
  } finally {
    setBusy(false);
  }
});

el.spawnBtn.addEventListener("click", async () => {
  if (busyAction) return;
  setBusy(true);
  try {
    const n = Number(el.isolateCountSelect.value) || 4;
    setStatus(`Compiling noether.wasm once & booting ${n} V8 isolates…`, "working");
    await engine.spawn(n);
    el.wasmBadge.textContent = "noether.wasm: compiled (shared)";
    el.wasmBadge.className = "badge badge-ok";
    setStatus(`${n} V8 isolates ready`, "ready");
  } catch (err) {
    setStatus(`Spawn failed: ${err?.message || err}`, "error");
    el.resultOutput.textContent = JSON.stringify({ error: err?.message || String(err) }, null, 2);
  } finally {
    setBusy(false);
  }
});

el.spawnOneBtn.addEventListener("click", async () => {
  if (busyAction) return;
  setBusy(true);
  try {
    setStatus("Booting +1 V8 isolate…", "working");
    await engine.spawnOne();
    el.wasmBadge.textContent = "noether.wasm: compiled (shared)";
    el.wasmBadge.className = "badge badge-ok";
    setStatus(`${engine.getActiveIsolates().length} V8 isolates ready`, "ready");
  } catch (err) {
    setStatus(`+1 spawn failed: ${err?.message || err}`, "error");
  } finally {
    setBusy(false);
  }
});

el.terminateAllBtn.addEventListener("click", () => {
  engine.terminateAll();
  setStatus("All isolates terminated", "idle");
});

el.pingAllBtn.addEventListener("click", async () => {
  if (busyAction) return;
  setBusy(true);
  try {
    setStatus(`Pinging monitors (${monitorMode})…`, "working");
    const report = await engine.monitorAll({ mode: monitorMode });
    el.metricMonitors.textContent = `${report.monitorCount} (${report.allHealthy ? "OK" : "WARN"})`;
    el.resultOutput.textContent = JSON.stringify(report, null, 2);
    setStatus(`Monitors ${report.allHealthy ? "healthy" : "degraded"}`, report.allHealthy ? "ready" : "error");
  } catch (err) {
    setStatus(`Ping failed: ${err?.message || err}`, "error");
  } finally {
    setBusy(false);
  }
});

el.runMixedSwarmBtn.addEventListener("click", async () => {
  if (busyAction || !fixtures) return;
  setBusy(true);
  try {
    await ensureActiveIsolates();
    setStatus(`Running 20-task mixed Mega Swarm (${monitorMode})…`, "working");
    const report = await engine.runSwarm(buildMixedSwarmTasks(), { monitorMode });
    showSwarmSummary(report);
    setStatus(
      `Swarm done in ${report.elapsedMs}ms: ${report.tasksSucceeded} verified, ${report.tasksQuarantined} quarantined`,
      "ready"
    );
  } catch (err) {
    setStatus(`Swarm failed: ${err?.message || err}`, "error");
    el.resultOutput.textContent = JSON.stringify({ error: err?.message || String(err) }, null, 2);
  } finally {
    setBusy(false);
  }
});

el.runTamperStressBtn.addEventListener("click", async () => {
  if (busyAction || !fixtures) return;
  setBusy(true);
  try {
    await ensureActiveIsolates();
    setStatus("Running tamper attack stress test…", "working");
    const report = await engine.runSwarm(buildTamperStressTasks(), { monitorMode });
    showSwarmSummary(report);
    setStatus(
      `Tamper test done: ${report.tasksQuarantined} attacks quarantined, ${report.tasksSucceeded} valid passed`,
      "ready"
    );
  } catch (err) {
    setStatus(`Tamper stress failed: ${err?.message || err}`, "error");
  } finally {
    setBusy(false);
  }
});

el.fixtureSelect.addEventListener("change", loadSelectedFixtureIntoEditor);

el.tamperBtn.addEventListener("click", () => {
  try {
    if (el.fixtureSelect.value !== "quartic_auto") {
      el.fixtureSelect.value = "quartic_auto";
      loadSelectedFixtureIntoEditor();
    }
    el.payloadEditor.value = tamperCertText(el.payloadEditor.value);
    setStatus("Tampered lower_bound in editor — click Dispatch to test quarantine", "ready");
  } catch (err) {
    el.resultOutput.textContent = JSON.stringify({ error: err?.message || String(err) }, null, 2);
  }
});

el.dispatchBtn.addEventListener("click", async () => {
  if (busyAction) return;
  setBusy(true);
  try {
    await ensureActiveIsolates();
    const targetId = el.targetIsolateSelect.value || engine.getActiveIsolates()[0]?.isolateId;
    if (!targetId) throw new Error("No target isolate available");
    const key = el.fixtureSelect.value;
    const raw = el.payloadEditor.value;
    let task;
    if (key === "quartic_auto") {
      task = { kind: "verify_cert", cert: raw };
    } else if (key === "ramsey_r33") {
      const parsed = JSON.parse(raw);
      task = { kind: "verify_drat", cnf: parsed.cnf, drat: parsed.drat };
    } else if (key === "ncore_v7") {
      task = { kind: "translate", source: raw, target: "english" };
    } else {
      task = { kind: "audit_ledger", jsonl: raw };
    }
    setStatus(`Dispatching ${task.kind} to ${targetId}…`, "working");
    const res = await engine.dispatchSingle(targetId, task);
    el.resultOutput.textContent = JSON.stringify(res, null, 2);
    setStatus(
      `${targetId} returned ${res.ok ? "VERIFIED" : res.quarantined ? "QUARANTINED" : "REJECTED"} (${res.elapsedMs}ms)`,
      "ready"
    );
  } catch (err) {
    setStatus(`Dispatch failed: ${err?.message || err}`, "error");
    el.resultOutput.textContent = JSON.stringify({ error: err?.message || String(err) }, null, 2);
  } finally {
    setBusy(false);
  }
});

el.verifyChainBtn.addEventListener("click", async () => {
  const report = await engine.verifyAuditChain();
  el.metricChain.textContent = report.valid
    ? `${report.entries} entries (VALID)`
    : `BROKEN @${report.brokenAtSeq}`;
  el.headHashBadge.textContent = report.valid
    ? `head: ${shortHash(report.headHash)}`
    : `BROKEN @${report.brokenAtSeq}`;
  el.headHashBadge.className = report.valid ? "badge badge-ok mono" : "badge badge-warn mono";
  el.resultOutput.textContent = JSON.stringify(report, null, 2);
});

fetchFixtures();
