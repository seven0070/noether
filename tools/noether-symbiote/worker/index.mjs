// Symbiote Noether — Cloudflare workerd V8 Edge Worker entrypoint.
// Runs Noether's frozen TCB verifiers & translator in WebAssembly alongside
// the SQLite-backed NeuroVaultBrain Durable Object (SHA-256 chain + Caudal + AuDHD/HSP gate).

import "../wasm/wasm_exec.js";
import noetherWasmModule from "../wasm/noether.wasm";
import { initNoetherWasm } from "./wasm_bridge.mjs";
export { NeuroVaultBrain } from "./brain_do.mjs";

const CORS_HEADERS = {
  "access-control-allow-origin": "*",
  "access-control-allow-methods": "GET, POST, OPTIONS",
  "access-control-allow-headers": "content-type, authorization",
};

function json(data, status = 200) {
  return new Response(JSON.stringify(data), {
    status,
    headers: { "content-type": "application/json; charset=utf-8", ...CORS_HEADERS },
  });
}

function getBrainStub(env, name = "main") {
  const id = env.NEUROVAULT_BRAIN.idFromName(name);
  return env.NEUROVAULT_BRAIN.get(id);
}

async function handleMCP(rpc, env, wasm) {
  const { id = null, method, params = {} } = rpc || {};
  const stub = getBrainStub(env, params.brain || "main");

  if (method === "tools/list") {
    return {
      jsonrpc: "2.0",
      id,
      result: {
        tools: [
          { name: "verify_cert", description: "Verify a Noether cert/v1 or cert/v2 JSON certificate in Wasm." },
          { name: "verify_drat", description: "Verify a DIMACS CNF + ASCII DRAT proof in Wasm." },
          { name: "translate_ncore", description: "Translate Noether-Core (.ncore) to english, latex, lean, or json." },
          { name: "audit_ledger", description: "Verify SHA-256 hash chain integrity of a VADE JSONL ledger." },
          { name: "append_brain", description: "Append an entry to NeuroVaultBrain through the mandatory AuDHD/HSP gate." },
          { name: "focus_now", description: "Query Caudal decayed attention focus regulated by AuDHD/HSP profile." },
          { name: "search_memory", description: "Search hash-chained brain memory with HSP Calm Mode regulation." },
          { name: "verify_brain_chain", description: "Recompute and verify the entire Durable Object SHA-256 hash chain." },
          { name: "mutant_dispatch", description: "Dispatch a cube-and-conquer swarm task into the Mutant Super-Linux DO coordinator." },
          { name: "mutant_status", description: "Read latest registered Mutant genome or a specific swarm task status." },
        ],
      },
    };
  }

  if (method === "tools/call") {
    const tool = params.name;
    const args = params.arguments || {};
    let out;
    if (tool === "verify_cert") {
      out = wasm.verifyCert(args.cert);
    } else if (tool === "verify_drat") {
      out = wasm.verifyDRAT(args.cnf, args.drat);
    } else if (tool === "translate_ncore") {
      out = wasm.translate(args.source, args.target || "english");
    } else if (tool === "audit_ledger") {
      out = wasm.auditLedger(args.jsonl);
    } else if (tool === "append_brain") {
      out = await (await stub.fetch("https://brain/append", { method: "POST", body: JSON.stringify(args) })).json();
    } else if (tool === "focus_now") {
      const qs = new URLSearchParams();
      if (args.topic) qs.set("topic", args.topic);
      if (args.k) qs.set("k", String(args.k));
      out = await (await stub.fetch(`https://brain/focus?${qs.toString()}`)).json();
    } else if (tool === "search_memory") {
      out = await (await stub.fetch("https://brain/search", { method: "POST", body: JSON.stringify(args) })).json();
    } else if (tool === "verify_brain_chain") {
      out = await (await stub.fetch("https://brain/verify")).json();
    } else if (tool === "mutant_dispatch") {
      out = await (await stub.fetch("https://brain/mutant/dispatch", { method: "POST", body: JSON.stringify(args) })).json();
    } else if (tool === "mutant_status") {
      if (args.task_id) {
        out = await (await stub.fetch(`https://brain/mutant/task/${encodeURIComponent(args.task_id)}`)).json();
      } else {
        out = await (await stub.fetch("https://brain/mutant/genome")).json();
      }
    } else {
      return { jsonrpc: "2.0", id, error: { code: -32601, message: `unknown tool: ${tool}` } };
    }
    return {
      jsonrpc: "2.0",
      id,
      result: { content: [{ type: "text", text: JSON.stringify(out) }], structuredContent: out },
    };
  }

  return { jsonrpc: "2.0", id, error: { code: -32601, message: `unknown method: ${method}` } };
}

export default {
  async fetch(request, env) {
    if (request.method === "OPTIONS") {
      return new Response(null, { status: 204, headers: CORS_HEADERS });
    }

    const url = new URL(request.url);
    const path = url.pathname;
    const method = request.method;

    try {
      if (method === "GET" && path === "/health") {
        const wasm = await initNoetherWasm(noetherWasmModule);
        return json({
          ok: true,
          service: "noether-symbiote-worker",
          runtime: "workerd-v8-wasm",
          wasm_ready: Boolean(wasm),
        });
      }

      if (method === "POST" && path === "/api/verify/cert") {
        const wasm = await initNoetherWasm(noetherWasmModule);
        const body = await request.text();
        const res = wasm.verifyCert(body);
        return json(res, res.valid ? 200 : 422);
      }

      if (method === "POST" && path === "/api/verify/drat") {
        const wasm = await initNoetherWasm(noetherWasmModule);
        const { cnf, drat } = await request.json();
        const res = wasm.verifyDRAT(cnf, drat);
        return json(res, res.valid ? 200 : 422);
      }

      if (method === "POST" && path === "/api/translate") {
        const wasm = await initNoetherWasm(noetherWasmModule);
        const { source, target = "english" } = await request.json();
        const res = wasm.translate(source, target);
        return json(res, res.ok ? 200 : 400);
      }

      if (method === "POST" && path === "/api/audit/ledger") {
        const wasm = await initNoetherWasm(noetherWasmModule);
        const body = await request.text();
        const res = wasm.auditLedger(body);
        return json(res, res.valid ? 200 : 422);
      }

      if (path.startsWith("/api/brain/")) {
        const brainName = url.searchParams.get("brain") || "main";
        const stub = getBrainStub(env, brainName);
        const sub = path.slice("/api/brain".length) + url.search;
        const doRes = await stub.fetch(`https://brain${sub}`, {
          method,
          headers: request.headers,
          body: method === "GET" || method === "HEAD" ? undefined : await request.text(),
        });
        const data = await doRes.text();
        return new Response(data, {
          status: doRes.status,
          headers: { "content-type": "application/json; charset=utf-8", ...CORS_HEADERS },
        });
      }

      if (path.startsWith("/api/mutant/")) {
        const brainName = url.searchParams.get("brain") || "main";
        const stub = getBrainStub(env, brainName);
        const sub = path.slice("/api".length);
        let rawBody;

        if (method !== "GET" && method !== "HEAD") {
          rawBody = await request.text();
          // Wasm TCB pre-verification gate when a cube result includes a cert or DRAT proof.
          if (method === "POST" && sub === "/mutant/result" && rawBody) {
            const payload = JSON.parse(rawBody);
            if (payload.cert) {
              const wasm = await initNoetherWasm(noetherWasmModule);
              const vr = wasm.verifyCert(payload.cert);
              if (!vr.valid) {
                return json({ error: "Wasm TCB cert check failed", detail: vr.error }, 422);
              }
              payload.proof_digest = payload.proof_digest || vr.digest || "";
              payload.status = "VERIFIED";
              rawBody = JSON.stringify(payload);
            } else if (payload.cnf && payload.drat) {
              const wasm = await initNoetherWasm(noetherWasmModule);
              const vr = wasm.verifyDRAT(payload.cnf, payload.drat);
              if (!vr.valid) {
                return json({ error: "Wasm TCB DRAT check failed", detail: vr.error }, 422);
              }
              payload.status = "VERIFIED";
              rawBody = JSON.stringify(payload);
            }
          }
        }

        const doRes = await stub.fetch(`https://brain${sub}${url.search}`, {
          method,
          headers: request.headers,
          body: rawBody,
        });
        const data = await doRes.text();
        return new Response(data, {
          status: doRes.status,
          headers: { "content-type": "application/json; charset=utf-8", ...CORS_HEADERS },
        });
      }

      if (method === "POST" && path === "/api/mcp") {
        const wasm = await initNoetherWasm(noetherWasmModule);
        const rpc = await request.json();
        return json(await handleMCP(rpc, env, wasm));
      }

      return json({ error: "not found", path }, 404);
    } catch (err) {
      return json({ error: err instanceof Error ? err.message : String(err) }, 500);
    }
  },
};
