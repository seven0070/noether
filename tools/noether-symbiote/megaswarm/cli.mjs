#!/usr/bin/env node
// CLI entrypoint for running the Noether-Mastered Mega Swarm.
// Zero external dependencies; uses Node 22 built-ins only.

import { mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { NoetherMegaSwarm } from "./master.mjs";

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(__dirname, "../../..");

const CERT_FIXTURE = resolve(
  REPO_ROOT,
  "discoveries/vade_v7/out/algebra/quartic_auto.cert.json"
);
const CNF_FIXTURE = resolve(
  REPO_ROOT,
  "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.cnf"
);
const DRAT_FIXTURE = resolve(
  REPO_ROOT,
  "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.drat"
);
const NCORE_FIXTURE = resolve(
  REPO_ROOT,
  "examples/15_v7_multi_domain_discovery.ncore"
);

function parseArgs(argv) {
  const opts = {
    n: 0,
    mega: true,
    family: "symbiote_mega_swarm",
    monitorMode: "separate",
    tasks: 0,
    root: null,
  };

  for (let i = 0; i < argv.length; i++) {
    const raw = argv[i];
    if (raw === "--help" || raw === "-h") {
      opts.help = true;
      continue;
    }
    if (raw === "--mega") {
      opts.mega = true;
      continue;
    }
    if (raw === "--no-mega") {
      opts.mega = false;
      continue;
    }

    let key = raw;
    let val;
    const eqIdx = raw.indexOf("=");
    if (eqIdx !== -1) {
      key = raw.slice(0, eqIdx);
      val = raw.slice(eqIdx + 1);
    } else if (i + 1 < argv.length) {
      val = argv[++i];
    }

    switch (key) {
      case "--n":
        opts.n = Math.max(0, Math.floor(Number(val) || 0));
        break;
      case "--family":
        if (val) opts.family = String(val);
        break;
      case "--monitor-mode":
        if (val !== "separate" && val !== "combined") {
          throw new Error(
            `Invalid --monitor-mode "${val}"; expected "separate" or "combined"`
          );
        }
        opts.monitorMode = val;
        break;
      case "--tasks":
        opts.tasks = Math.max(0, Math.floor(Number(val) || 0));
        break;
      case "--root":
        if (val) opts.root = resolve(String(val));
        break;
      default:
        throw new Error(`Unknown flag: ${key}`);
    }
  }

  return opts;
}

function buildDefaultTasks(count) {
  const tamperedCert = JSON.parse(readFileSync(CERT_FIXTURE, "utf8"));
  tamperedCert.obligations[0].evidence.lower_bound = "999";

  const templates = [
    (i) => ({
      task_id: `swarm-cert-${i}`,
      kind: "verify_cert",
      certPath: CERT_FIXTURE,
    }),
    (i) => ({
      task_id: `swarm-drat-${i}`,
      kind: "verify_drat",
      cnfPath: CNF_FIXTURE,
      dratPath: DRAT_FIXTURE,
    }),
    (i) => ({
      task_id: `swarm-translate-en-${i}`,
      kind: "translate",
      ncorePath: NCORE_FIXTURE,
      target: "english",
    }),
    (i) => ({
      task_id: `swarm-evolve-${i}`,
      kind: "evolve",
      certPath: CERT_FIXTURE,
      generations: 1,
      seed: 42 + i,
    }),
    (i) => ({
      task_id: `swarm-translate-tex-${i}`,
      kind: "translate",
      ncorePath: NCORE_FIXTURE,
      target: "latex",
    }),
    (i) => ({
      task_id: `swarm-tampered-cert-${i}`,
      kind: "verify_cert",
      certJson: tamperedCert,
    }),
  ];

  const tasks = [];
  for (let i = 0; i < count; i++) {
    tasks.push(templates[i % templates.length](i));
  }
  return tasks;
}

function printUsage() {
  console.log(
    [
      "Usage: node cli.mjs [options]",
      "  --n <count>                      Number of agents (0 = auto via Noether mega-plan)",
      "  --family <name>                  Task family name (default: symbiote_mega_swarm)",
      "  --monitor-mode <separate|combined> Monitor topology (default: separate)",
      "  --tasks <count>                  Number of tasks in fixture mix (default: max(n, 10))",
      "  --root <dir>                     Working root directory (default: temp dir)",
      "  --mega / --no-mega               Enable/disable Noether mega mode (default: --mega)",
    ].join("\n")
  );
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  if (opts.help) {
    printUsage();
    return;
  }

  const rootDir =
    opts.root || mkdtempSync(join(tmpdir(), "noether-megaswarm-cli-"));
  const taskCount = opts.tasks > 0 ? opts.tasks : opts.n > 0 ? opts.n : 10;
  const tasks = buildDefaultTasks(taskCount);

  const swarm = new NoetherMegaSwarm({
    rootDir,
    n: opts.n,
    mega: opts.mega,
    family: opts.family,
    monitorMode: opts.monitorMode,
    tasks,
  });

  const report = await swarm.run();
  console.log(JSON.stringify(report, null, 2));

  if (
    !report.masterChainValid ||
    report.masterAudit?.valid !== true ||
    !report.monitorReport?.allHealthy
  ) {
    process.exitCode = 1;
  }
}

main().catch((err) => {
  console.error(JSON.stringify({ error: err?.message || String(err) }, null, 2));
  process.exit(1);
});
