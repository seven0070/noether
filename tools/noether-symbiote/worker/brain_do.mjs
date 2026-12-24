import { DurableObject } from "cloudflare:workers";
import { BrainStorageEngine } from "./brain_core.mjs";

/**
 * NeuroVaultBrain — Cloudflare workerd SQLite-backed Durable Object
 * housing Noether's tamper-evident SHA-256 hash chain, Caudal temporal attention,
 * and mandatory AuDHD & HSP cognitive gate inside V8.
 */
export class NeuroVaultBrain extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.engine = new BrainStorageEngine(ctx.storage.sql);
    this.engine.init();
  }

  async fetch(request) {
    const url = new URL(request.url);
    const method = request.method;

    try {
      if (method === "POST" && url.pathname === "/append") {
        const body = await request.json();
        const result = await this.engine.appendEntry(body);
        return Response.json(result, { status: 201 });
      }
      if (method === "GET" && url.pathname === "/verify") {
        const result = await this.engine.verifyChain();
        return Response.json(result, { status: result.valid ? 200 : 409 });
      }
      if (method === "GET" && url.pathname === "/focus") {
        const topic = url.searchParams.get("topic") || null;
        const k = Number(url.searchParams.get("k") || 5);
        const asOfRaw = url.searchParams.get("as_of_ms");
        const asOfMs = asOfRaw ? Number(asOfRaw) : Date.now();
        return Response.json(this.engine.focusNow({ topic, k, asOfMs }));
      }
      if (method === "GET" && url.pathname === "/profile") {
        return Response.json(this.engine.getProfile());
      }
      if (method === "POST" && url.pathname === "/profile") {
        const patch = await request.json();
        return Response.json(this.engine.setProfile(patch));
      }
      if (method === "GET" && url.pathname.startsWith("/trace/")) {
        const id = decodeURIComponent(url.pathname.slice("/trace/".length));
        const trace = this.engine.getTrace(id);
        if (!trace) return Response.json({ error: "trace not found" }, { status: 404 });
        return Response.json(trace);
      }
      if (method === "POST" && url.pathname === "/search") {
        const body = await request.json();
        return Response.json(this.engine.searchMemory(body || {}));
      }
      if (method === "GET" && url.pathname.startsWith("/entry/")) {
        const id = decodeURIComponent(url.pathname.slice("/entry/".length));
        const entry = this.engine.getEntry(id);
        if (!entry) return Response.json({ error: "entry not found" }, { status: 404 });
        return Response.json({ entry, trace: this.engine.getTrace(id) });
      }
      if (method === "POST" && url.pathname === "/mutant/genome") {
        const genome = await request.json();
        return Response.json(await this.engine.registerGenome(genome), { status: 201 });
      }
      if (method === "GET" && url.pathname === "/mutant/genome") {
        const latest = this.engine.getLatestGenome();
        if (!latest) return Response.json({ error: "no genome registered" }, { status: 404 });
        return Response.json(latest);
      }
      if (method === "POST" && url.pathname === "/mutant/dispatch") {
        const body = await request.json();
        return Response.json(await this.engine.dispatchSwarmTask(body), { status: 201 });
      }
      if (method === "POST" && url.pathname === "/mutant/result") {
        const body = await request.json();
        return Response.json(await this.engine.submitCubeResult(body));
      }
      if (method === "GET" && url.pathname.startsWith("/mutant/task/")) {
        const taskId = decodeURIComponent(url.pathname.slice("/mutant/task/".length));
        const task = this.engine.getSwarmTask(taskId);
        if (!task) return Response.json({ error: "task not found" }, { status: 404 });
        return Response.json(task);
      }
      return Response.json({ error: "not found" }, { status: 404 });
    } catch (err) {
      return Response.json(
        { error: err instanceof Error ? err.message : String(err) },
        { status: 400 }
      );
    }
  }
}
