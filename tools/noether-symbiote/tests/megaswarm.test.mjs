import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { NoetherMegaSwarm } from "../megaswarm/master.mjs";

const __dirname = dirname(fileURLToPath(import.meta.url));
const SYMBIOTE_ROOT = resolve(__dirname, "..");
const REPO_ROOT = resolve(SYMBIOTE_ROOT, "../..");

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

function buildValidTask(index) {
  switch (index % 4) {
    case 0:
      return {
        task_id: `mega-cert-${index}`,
        kind: "verify_cert",
        certPath: CERT_FIXTURE,
      };
    case 1:
      return {
        task_id: `mega-drat-${index}`,
        kind: "verify_drat",
        cnfPath: CNF_FIXTURE,
        dratPath: DRAT_FIXTURE,
      };
    case 2:
      return {
        task_id: `mega-translate-${index}`,
        kind: "translate",
        ncorePath: NCORE_FIXTURE,
        target: "english",
      };
    default:
      return {
        task_id: `mega-evolve-${index}`,
        kind: "evolve",
        certPath: CERT_FIXTURE,
        generations: 1,
        seed: 42 + index,
      };
  }
}

test("Full 10x10 Mega Swarm in separate monitor mode processes 20 mixed tasks and quarantines 1 tampered cert", async () => {
  const tempRoot = mkdtempSync(join(tmpdir(), "noether-megaswarm-10x10-"));
  const swarmRoot = join(tempRoot, "swarm");
  const tamperedCertPath = join(tempRoot, "tampered.cert.json");

  try {
    const tampered = JSON.parse(readFileSync(CERT_FIXTURE, "utf8"));
    tampered.obligations[0].evidence.lower_bound = "999";
    writeFileSync(tamperedCertPath, JSON.stringify(tampered, null, 2), "utf8");

    const tasks = [];
    for (let i = 0; i < 19; i++) {
      tasks.push(buildValidTask(i));
    }
    tasks.push({
      task_id: "mega-tampered-cert-19",
      kind: "verify_cert",
      certPath: tamperedCertPath,
    });

    const swarm = new NoetherMegaSwarm({
      rootDir: swarmRoot,
      n: 0,
      monitorMode: "separate",
      tasks,
    });

    const report = await swarm.run();

    assert.equal(report.master, "noether");
    assert.equal(report.n, 10);
    assert.equal(report.monitorMode, "separate");
    assert.equal(report.monitorCount, 10);
    assert.equal(report.tasksCompleted, 20);
    assert.equal(report.tasksSucceeded, 19);
    assert.equal(report.tasksRejected, 1);
    assert.equal(report.agentStats.length, 10);
    for (const agent of report.agentStats) {
      assert.ok(
        agent.tasksRun >= 1,
        `expected agent ${agent.agentId} to run >= 1 task, got ${agent.tasksRun}`
      );
    }
    assert.equal(report.monitorReport.allHealthy, true);
    assert.equal(report.monitorReport.agents.length, 10);
    assert.equal(report.masterChainValid, true);
    assert.equal(report.masterAudit.valid, true);
  } finally {
    rmSync(tempRoot, { recursive: true, force: true });
  }
});

test("Custom Noether-assigned N=4 Mega Swarm in combined monitor mode completes 8 valid tasks", async () => {
  const tempRoot = mkdtempSync(join(tmpdir(), "noether-megaswarm-4x1-"));

  try {
    const tasks = [];
    for (let i = 0; i < 8; i++) {
      tasks.push(buildValidTask(i));
    }

    const swarm = new NoetherMegaSwarm({
      rootDir: tempRoot,
      n: 4,
      monitorMode: "combined",
      tasks,
    });

    const report = await swarm.run();

    assert.equal(report.n, 4);
    assert.equal(report.monitorCount, 1);
    assert.equal(report.tasksSucceeded, 8);
    assert.equal(report.tasksRejected, 0);
    assert.equal(report.monitorReport.allHealthy, true);
    assert.equal(report.masterChainValid, true);
  } finally {
    rmSync(tempRoot, { recursive: true, force: true });
  }
});

test("Mega Swarm CLI entrypoint passes Node syntax check", () => {
  execFileSync("node", [
    "--check",
    resolve(SYMBIOTE_ROOT, "megaswarm/cli.mjs"),
  ]);
});
