// Separate & combined Linux monitors for the Noether-Mastered Mega Swarm.
// Zero external dependencies; uses Node 22 built-ins only.

import { execFileSync } from "node:child_process";

function runMutantAudit(mutantBin, agentRoot) {
  try {
    const stdout = execFileSync(
      mutantBin,
      ["audit", "--root", agentRoot, "--json"],
      {
        encoding: "utf8",
        maxBuffer: 16 * 1024 * 1024,
      }
    );
    let json = null;
    try {
      json = stdout && stdout.trim() ? JSON.parse(stdout) : null;
    } catch {
      json = null;
    }
    return {
      auditOk: Boolean(json?.valid === true),
      audit: json,
      error: json?.valid === true ? null : json?.error || "invalid audit JSON",
    };
  } catch (err) {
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
          : err?.message || "noether-mutant audit failed";
    let json = null;
    try {
      json = stdout && stdout.trim() ? JSON.parse(stdout) : null;
    } catch {
      json = null;
    }
    return {
      auditOk: false,
      audit: json,
      error: json?.error || stderr.trim() || "noether-mutant audit failed",
    };
  }
}

export class LinuxMonitor {
  constructor({
    mode = "separate",
    agents = [],
    mutantBin,
    pingAgent,
    pingTimeoutMs = 15000,
  } = {}) {
    if (mode !== "separate" && mode !== "combined") {
      throw new Error(
        `Invalid monitor mode "${mode}"; expected "separate" or "combined"`
      );
    }
    if (!mutantBin) {
      throw new Error("LinuxMonitor requires mutantBin");
    }
    if (typeof pingAgent !== "function") {
      throw new Error("LinuxMonitor requires a pingAgent function");
    }

    this.mode = mode;
    this.mutantBin = mutantBin;
    this.pingAgent = pingAgent;
    this.pingTimeoutMs =
      Number.isFinite(Number(pingTimeoutMs)) && Number(pingTimeoutMs) > 0
        ? Math.floor(Number(pingTimeoutMs))
        : 15000;

    this.agents = (Array.isArray(agents) ? agents : []).map((agent, index) => ({
      agentId: String(agent.agentId),
      isolateId: String(agent.isolateId ?? `v8-isolate-${index}`),
      agentRoot: String(agent.agentRoot),
      monitorId:
        mode === "combined"
          ? "monitor-combined"
          : String(agent.monitorId || `monitor-${index}`),
    }));

    this.monitorIds =
      mode === "combined"
        ? ["monitor-combined"]
        : this.agents.map((a) => a.monitorId);

    this.polls = [];
    this.latestAgents = [];
  }

  getMonitorIds() {
    return [...this.monitorIds];
  }

  async _pingWithTimeout(agentId) {
    let timer = null;
    try {
      const timeoutPromise = new Promise((_, reject) => {
        timer = setTimeout(() => {
          reject(
            new Error(
              `health_ping timeout after ${this.pingTimeoutMs}ms for ${agentId}`
            )
          );
        }, this.pingTimeoutMs);
        if (typeof timer.unref === "function") {
          timer.unref();
        }
      });

      const pong = await Promise.race([
        Promise.resolve().then(() => this.pingAgent(agentId)),
        timeoutPromise,
      ]);

      if (!pong || typeof pong !== "object") {
        return {
          crashed: true,
          pong: null,
          error: `empty health_pong for ${agentId}`,
        };
      }
      return { crashed: false, pong, error: null };
    } catch (err) {
      return {
        crashed: true,
        pong: null,
        error: err?.message || String(err),
      };
    } finally {
      if (timer !== null) {
        clearTimeout(timer);
      }
    }
  }

  async _inspectAgent(agent) {
    const checkedAt = new Date().toISOString();
    const [pingRes, auditRes] = await Promise.all([
      this._pingWithTimeout(agent.agentId),
      Promise.resolve().then(() =>
        runMutantAudit(this.mutantBin, agent.agentRoot)
      ),
    ]);

    const crashed = Boolean(pingRes.crashed);
    const pong = pingRes.pong;
    const isolateAuditOk = Boolean(!crashed && pong?.auditOk === true);
    const monitorAuditOk = Boolean(auditRes.auditOk === true);
    const auditOk = Boolean(isolateAuditOk && monitorAuditOk);
    const localChainValid = Boolean(!crashed && pong?.localChainValid === true);

    const rawQuarantined = Number(pong?.status?.quarantined);
    const quarantinedCount = Number.isFinite(rawQuarantined) && rawQuarantined > 0
      ? Math.floor(rawQuarantined)
      : 0;
    const hasQuarantined = quarantinedCount > 0;

    const rssRaw = Number(pong?.rssBytes);
    const rssBytes = Number.isFinite(rssRaw) ? rssRaw : null;

    const flags = [];
    if (crashed) flags.push("crashed");
    if (!isolateAuditOk) flags.push("isolate_audit_failed");
    if (!monitorAuditOk) flags.push("monitor_audit_failed");
    if (!auditOk) flags.push("audit_failed");
    if (!localChainValid) flags.push("local_chain_invalid");
    if (hasQuarantined) flags.push("quarantined");

    // Intentionally tampered cert tasks legitimately increment `quarantined`
    // via the proof gate, so health reflects integrity + liveness while
    // `quarantinedCount` and `"quarantined"` flag remain visibly reported.
    const healthy = Boolean(auditOk && localChainValid && !crashed);

    const errors = [];
    if (pingRes.error) errors.push(pingRes.error);
    if (auditRes.error) errors.push(auditRes.error);

    return {
      agentId: agent.agentId,
      isolateId: agent.isolateId,
      agentRoot: agent.agentRoot,
      monitorId: agent.monitorId,
      checkedAt,
      auditOk,
      isolateAuditOk,
      monitorAuditOk,
      localChainValid,
      crashed,
      quarantinedCount,
      hasQuarantined,
      rssBytes,
      healthy,
      flags,
      status: pong?.status ?? null,
      monitorAudit: auditRes.audit ?? null,
      ...(errors.length > 0 ? { error: errors.join("; ") } : {}),
    };
  }

  async pollAll() {
    const timestamp = new Date().toISOString();
    const results = await Promise.all(
      this.agents.map((agent) => this._inspectAgent(agent))
    );
    const allHealthy = results.every((r) => r.healthy);
    const snapshot = {
      pollIndex: this.polls.length,
      timestamp,
      mode: this.mode,
      monitorCount: this.monitorIds.length,
      allHealthy,
      agents: results,
    };
    this.polls.push(snapshot);
    this.latestAgents = results;
    return snapshot;
  }

  getReport() {
    const allHealthy =
      this.latestAgents.length > 0
        ? this.latestAgents.every((a) => a.healthy)
        : true;
    return {
      mode: this.mode,
      monitorCount: this.monitorIds.length,
      monitorIds: this.getMonitorIds(),
      allHealthy,
      polls: this.polls,
      agents: this.latestAgents,
    };
  }
}
