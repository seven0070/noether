// Zero-dependency Node 22 static + fixture server for the Noether Web V8 Isolate Engine.
// Serves COOP/COEP headers for strong browser cross-origin isolation.

import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const DEFAULT_REPO_ROOT = path.resolve(__dirname, "..", "..");
const DEFAULT_PUBLIC_DIR = path.join(__dirname, "public");
const DEFAULT_WASM_DIR = path.join(DEFAULT_REPO_ROOT, "tools", "noether-symbiote", "wasm");

const MIME_TYPES = {
  ".html": "text/html; charset=utf-8",
  ".css": "text/css; charset=utf-8",
  ".js": "application/javascript; charset=utf-8",
  ".mjs": "application/javascript; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".wasm": "application/wasm",
  ".svg": "image/svg+xml",
  ".txt": "text/plain; charset=utf-8",
};

function setIsolationHeaders(res) {
  res.setHeader("Cross-Origin-Opener-Policy", "same-origin");
  res.setHeader("Cross-Origin-Embedder-Policy", "require-corp");
  res.setHeader("X-Content-Type-Options", "nosniff");
}

function sendJson(res, status, payload) {
  setIsolationHeaders(res);
  const body = JSON.stringify(payload);
  res.writeHead(status, {
    "Content-Type": "application/json; charset=utf-8",
    "Content-Length": Buffer.byteLength(body),
    "Cache-Control": "no-store",
  });
  res.end(body);
}

function sendFile(res, filePath, contentType) {
  fs.stat(filePath, (err, stat) => {
    if (err || !stat.isFile()) {
      sendJson(res, 404, { error: "Not found" });
      return;
    }
    setIsolationHeaders(res);
    res.writeHead(200, {
      "Content-Type": contentType,
      "Content-Length": stat.size,
      "Cache-Control": contentType === "application/wasm" ? "public, max-age=300" : "no-cache",
    });
    fs.createReadStream(filePath).pipe(res);
  });
}

function readFixtureText(repoRoot, relPath) {
  return fs.readFileSync(path.join(repoRoot, relPath), "utf8");
}

function loadFixtures(repoRoot) {
  return {
    quartic_auto: readFixtureText(repoRoot, "discoveries/vade_v7/out/algebra/quartic_auto.cert.json"),
    ramsey_r33: {
      cnf: readFixtureText(repoRoot, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.cnf"),
      drat: readFixtureText(repoRoot, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.drat"),
    },
    ncore_v7: readFixtureText(repoRoot, "examples/15_v7_multi_domain_discovery.ncore"),
    ledger_v7: readFixtureText(repoRoot, "discoveries/vade_v7/out/ledger.jsonl"),
  };
}

export function createServer(options = {}) {
  const repoRoot = options.repoRoot || DEFAULT_REPO_ROOT;
  const publicDir = path.resolve(options.publicDir || DEFAULT_PUBLIC_DIR);
  const wasmDir = path.resolve(options.wasmDir || DEFAULT_WASM_DIR);
  const wasmPath = path.join(wasmDir, "noether.wasm");
  const wasmExecPath = path.join(wasmDir, "wasm_exec.js");

  let cachedFixtures = null;
  function getFixtures() {
    if (!cachedFixtures) {
      cachedFixtures = loadFixtures(repoRoot);
    }
    return cachedFixtures;
  }

  return http.createServer((req, res) => {
    const reqUrl = new URL(req.url || "/", `http://${req.headers.host || "localhost"}`);
    let pathname;
    try {
      pathname = decodeURIComponent(reqUrl.pathname);
    } catch {
      sendJson(res, 400, { error: "Malformed URL" });
      return;
    }

    if (req.method !== "GET" && req.method !== "HEAD") {
      sendJson(res, 405, { error: "Method not allowed" });
      return;
    }

    if (pathname === "/health") {
      let wasmExists = false;
      let wasmBytes = 0;
      try {
        const st = fs.statSync(wasmPath);
        wasmExists = st.isFile();
        wasmBytes = st.size;
      } catch {
        wasmExists = false;
      }
      let fixturesReady = false;
      try {
        getFixtures();
        fixturesReady = true;
      } catch {
        fixturesReady = false;
      }
      sendJson(res, 200, {
        ok: true,
        wasmExists,
        wasmBytes,
        fixturesReady,
        isolationHeaders: {
          coop: "same-origin",
          coep: "require-corp",
        },
      });
      return;
    }

    if (pathname === "/api/fixtures") {
      try {
        sendJson(res, 200, getFixtures());
      } catch (err) {
        sendJson(res, 500, { error: `Failed to load fixtures: ${err?.message || err}` });
      }
      return;
    }

    if (pathname === "/wasm/noether.wasm") {
      sendFile(res, wasmPath, "application/wasm");
      return;
    }

    if (pathname === "/wasm/wasm_exec.js") {
      sendFile(res, wasmExecPath, "application/javascript; charset=utf-8");
      return;
    }

    const rel = pathname === "/" ? "index.html" : pathname.replace(/^\/+/, "");
    const resolved = path.resolve(publicDir, rel);
    if (resolved !== publicDir && !resolved.startsWith(publicDir + path.sep)) {
      sendJson(res, 403, { error: "Forbidden" });
      return;
    }

    const ext = path.extname(resolved).toLowerCase();
    const contentType = MIME_TYPES[ext] || "application/octet-stream";
    sendFile(res, resolved, contentType);
  });
}

const isMain =
  process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href;

if (isMain) {
  const port = Number(process.env.PORT || 8080);
  const host = process.env.HOST || "0.0.0.0";
  const server = createServer();
  server.listen(port, host, () => {
    console.log(`Noether Web V8 Isolate Engine listening on http://${host}:${port}`);
  });
}
