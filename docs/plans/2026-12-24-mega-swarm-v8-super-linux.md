# Noether-Mastered Mega Swarm (`N` V8 Isolates + `N` Super-Linux Mutant Agents + Linux Monitors)

## Global Constraints
- Zero external Go dependencies (`make check-deps` MUST pass).
- Zero external Node/npm dependencies (use only Node 22 built-ins: `node:worker_threads`, `node:sqlite`, `node:child_process`, `node:fs`, `node:path`, `node:url`, `node:crypto`, `node:test`, `node:assert/strict`).
- Frozen TCB (`internal/drat/`, `internal/sat/rup/`, `internal/kernel/`, `cmd/noether-verify/`) MUST remain untouched.
- Never touch `seven0070/noether-archive`.
- 100% scientific honesty: real Node.js `worker_threads` V8 isolates running real compiled `noether.wasm` + real `noether-mutant` Super-Linux guest roots, zero faked proofs.

## Task 1: Noether Master N-Sizing & Work Division

Modify `cmd/noether-mutant/main.go` and `cmd/noether-mutant/mutant_test.go`.

Requirements:
- Add `mega-plan` subcommand to `cmd/noether-mutant/main.go` (register in `run` switch and `printUsage`).
- Flags:
  - `--root <dir>` (default `defaultRoot` = `/var/noether`)
  - `--family <name>` (required, non-empty)
  - `--n <int>` (default `0`: auto-defined by Noether in `[2, 16]`; when `n == 0`, default to `10` for standard mega-swarm workloads, or `max(10, genome.WorkerConcurrency)` clamped to `<= 16` when `--mega` is set; if explicit `--n > 0`, honor it clamped or validate `>= 1` and `<= 64`)
  - `--mega` (bool, default `false`)
  - `--tasks <int>` (total tasks to divide across the `N` agents; if `<= 0`, default to `N`)
  - `--monitor-mode <separate|combined>` (default `"separate"`, reject any other value with `exitUsage`)
  - `--json` (bool)
- Ensure dirs exist (`ensureDirs(*root)`), load existing genome or create/save genesis genome.
- Emit deterministic JSON (`MegaSwarmPlan`):
  - `plan_id` (`"mega-" + sha256Bytes([]byte(seed))[:12]`)
  - `master`: `"noether"`
  - `n`: resolved integer `N`
  - `family`: string
  - `monitor_mode`: `"separate"` or `"combined"`
  - `monitor_count`: `N` if `"separate"`, else `1`
  - `total_tasks`: integer total task count
  - `genome_hash`: string
  - `generation`: int
  - `created_at`: RFC3339 UTC timestamp
  - `assignments`: `[]AgentAssignment` (length `N`), each containing:
    - `agent_id`: `fmt.Sprintf("agent-%d", i)`
    - `index`: `i`
    - `v8_isolate_id`: `fmt.Sprintf("v8-isolate-%d", i)`
    - `linux_root_suffix`: `fmt.Sprintf("agent-%d", i)`
    - `monitor_id`: `fmt.Sprintf("monitor-%d", i)` if `"separate"`, else `"monitor-combined"`
    - `tasks`: `[]SwarmTaskSlice` partitioned round-robin (`taskIdx % N == i`), each containing `task_id` (`fmt.Sprintf("%s-t%d", planID, taskIdx)`), `task_index`, `assignment_hex` (deterministic SHA-256 prefix), `symmetry_mode`, `cube_depth`.
- Append a SHA-256 hash-chained `MEGA_PLAN` entry to `<root>/ledger/mutant.jsonl` via `appendLedger`.
- Add `TestMutantMegaPlan` in `cmd/noether-mutant/mutant_test.go` verifying:
  - Auto-defined `N = 10` (`--n 0`)
  - Explicit `--n 4`
  - `--monitor-mode separate` (`monitor_count == N`, distinct `monitor_id`s) vs `combined` (`monitor_count == 1`, all `"monitor-combined"`)
  - Balanced round-robin task division across all `N` agents (e.g., 20 tasks across 10 agents -> 2 each)
  - Invalid `--monitor-mode` exits with code `2`
  - Clean `audit` passes after `mega-plan`
- Test with `export PATH="/home/antigravity/.local/go/bin:$PATH" && go test -v -count=1 ./cmd/noether-mutant`.
- Commit only `cmd/noether-mutant/main.go` and `cmd/noether-mutant/mutant_test.go`.

## Task 2: Real V8 Isolate + Super-Linux Agent Worker

Create `tools/noether-symbiote/megaswarm/agent_worker.mjs`.

Requirements:
- Zero external Node/npm dependencies; use only Node 22 built-ins (`node:worker_threads`, `node:sqlite`, `node:child_process`, `node:fs`, `node:path`) and existing ESM modules (`../worker/wasm_bridge.mjs`, `../worker/brain_core.mjs`).
- Runs inside a `worker_threads` V8 isolate (`parentPort`, `workerData`).
- `workerData` fields:
  - `agentId` (e.g. `"agent-0"`)
  - `isolateId` (e.g. `"v8-isolate-0"`)
  - `workDir` (directory where `<workDir>/<agentId>` Super-Linux root lives)
  - `mutantBin` (absolute path to `bin/noether-mutant`)
  - `wasmModule` (optional pre-compiled `WebAssembly.Module`) OR `wasmPath` (absolute path to `noether.wasm`)
  - `wasmExecPath` (absolute path to `wasm_exec.js`)
  - `monitorId`
- On startup:
  1. Boots its own V8-hosted `noether.wasm` verifier/translator via `initNoetherWasm(wasmModule || wasmBytes, { wasmExecSource })`.
  2. Creates & initializes its isolated Super-Linux mutant root (`path.join(workDir, agentId)`) via `execFileSync(mutantBin, ["init", "--root", agentRoot, "--json"])`.
  3. Initializes its own local SQLite `BrainStorageEngine` using `DatabaseSync(":memory:")` with a `{ exec(sql, ...params) }` adapter matching `tools/noether-symbiote/tests/symbiote.test.mjs`.
  4. Posts `{ type: "ready", agentId, isolateId, monitorId, agentRoot }`.
- Message loop (`parentPort.on("message", async (msg) => ...)`):
  - `{ type: "task", task }`: runs task by `task.kind`:
    - `"verify_cert"`: reads `task.certPath` (or uses `task.certJson`), verifies via `bridge.verifyCert(certText)` AND executes `noether-mutant admit --root <agentRoot> --cert <certPath> --json` (catching exit code 1 as quarantined/rejected). Sets `ok = Boolean(wasmResult.valid && mutantExit === 0)`.
    - `"verify_drat"`: reads `task.cnfPath` and `task.dratPath`, verifies via `bridge.verifyDRAT(cnfText, dratText)` AND executes `noether-mutant admit --root <agentRoot> --dimacs <cnfPath> --drat <dratPath> --json`. Sets `ok = Boolean(wasmResult.valid && mutantExit === 0)`.
    - `"evolve"`: executes `noether-mutant evolve --root <agentRoot> --cert <certPath> --generations <task.generations || 1> --seed <task.seed || 42> --json`. Sets `ok = Boolean(mutantExit === 0 && mutantResult.ok)`.
    - `"translate"`: reads `task.ncorePath` (or `task.source`), calls `bridge.translate(source, task.target || "english")`. Sets `ok = Boolean(wasmResult.ok)`.
    - Any unknown `task.kind` returns `ok = false` with an explicit error string.
    - Appends an entry to local `BrainStorageEngine` (so it passes through the AuDHD + HSP cognitive gate & SHA-256 chain).
    - Runs `noether-mutant audit --root <agentRoot> --json` (`auditOk`).
    - Posts `{ type: "task_result", agentId, isolateId, taskId: task.task_id, kind: task.kind, ok, quarantined: Boolean(!ok && (task.kind === "verify_cert" || task.kind === "verify_drat")), wasmResult, mutantResult, auditOk, elapsedMs }`.
    - Immediately posts `{ type: "ready", agentId, isolateId, monitorId }` so the agent keeps on swarming!
  - `{ type: "health_ping", pingId }`: runs `noether-mutant audit --root <agentRoot> --json` and `noether-mutant status --root <agentRoot> --json`, includes `process.memoryUsage().rss` and local `BrainStorageEngine.verifyChain()`, and replies `{ type: "health_pong", pingId, agentId, isolateId, monitorId, auditOk, localChainValid, status, rssBytes }`.
  - `{ type: "shutdown" }`: closes SQLite DB if possible, posts `{ type: "shutdown_ack", agentId }`, and calls `process.exit(0)`.
- Check syntax with `node --check tools/noether-symbiote/megaswarm/agent_worker.mjs`.
- Commit only `tools/noether-symbiote/megaswarm/agent_worker.mjs`.

## Task 3: Separate & Combined Linux Monitors + Noether Mega Swarm Master

Create:
- `tools/noether-symbiote/megaswarm/monitor.mjs`
- `tools/noether-symbiote/megaswarm/master.mjs`
- `tools/noether-symbiote/megaswarm/cli.mjs`

Requirements:
- `monitor.mjs` exports `class LinuxMonitor`:
  - Supports `mode: "separate"` (`N` independent monitor instances: `monitor-0 .. monitor-(N-1)`, one per agent) and `mode: "combined"` (1 unified monitor: `monitor-combined`, inspecting all `N` agents together).
  - Constructor takes `{ mode, agents, mutantBin, pingAgent }` where `agents` is `[{ agentId, isolateId, agentRoot, monitorId }]` and `pingAgent(agentId)` sends `{ type: "health_ping" }` to the agent's V8 isolate and awaits `{ type: "health_pong" }`.
  - `getMonitorIds()` returns array of length `N` (separate) or `1` (combined).
  - `async pollAll()`: checks every assigned agent via `pingAgent` + directly verifies `noether-mutant audit --root <agentRoot> --json` from the monitor side; records history and flags any `auditOk !== true`, `localChainValid !== true`, `crashed`, or `quarantined > 0`.
  - `getReport()`: returns `{ mode, monitorCount, allHealthy, polls, agents: [...] }`.
- `master.mjs` exports `class NoetherMegaSwarm`:
  - Constructor options: `{ rootDir, n = 0, mega = true, family = "symbiote_mega_swarm", monitorMode = "separate", mutantBin, wasmPath, wasmExecPath, tasks = [] }`.
  - `async run()`:
    1. Ensures `rootDir` exists, initializes master `mutantRoot` (`noether-mutant init`).
    2. Calls `noether-mutant mega-plan --root <mutantRoot> --family <family> --n <n> [--mega] --tasks <tasks.length || n> --monitor-mode <monitorMode> --json` so Noether itself defines `N` and divides the work across the `N` agents.
    3. Initializes Master SQLite `BrainStorageEngine` (`node:sqlite` `:memory:`) and calls `dispatchSwarmTask` with `task_id: plan.plan_id`, `family`, `cubes: tasks.length` (or `plan.n` if empty).
    4. Compiles `noether.wasm` ONCE into a `WebAssembly.Module` (falling back to passing `wasmPath` if compilation fails) so 10 concurrent V8 isolates stay memory-efficient.
    5. Spawns `N` real `Worker` V8 isolates running `agent_worker.mjs`, each paired with its own Super-Linux root `<rootDir>/agents/agent-<i>`.
    6. Creates `LinuxMonitor` in `"separate"` (`monitorCount === N`) or `"combined"` (`monitorCount === 1`) mode.
    7. Distributes `tasks` across the `N` agents using the round-robin plan queues; whenever an agent sends `ready`, continuously feeds the next task from its queue or steals from the shared overflow queue ("keeps on swarming") until all tasks are complete.
    8. For every `task_result`, records the result in Master's `BrainStorageEngine` via `submitCubeResult` (with `status: r.ok ? "VERIFIED" : "QUARANTINED"` or `"FAILED"`) and tracks per-agent stats (`tasksRun`, `succeeded`, `rejected`, `auditOk`).
    9. Runs a final `await monitor.pollAll()` audit across all `N` agents and V8 isolates, verifies Master's `BrainStorageEngine.verifyChain()`, shuts down all `N` V8 isolates cleanly (waiting for exit), and returns `MegaSwarmReport`:
       - `master: "noether"`
       - `planId`, `family`, `n`, `monitorMode`, `monitorCount`
       - `tasksTotal`, `tasksCompleted`, `tasksSucceeded`, `tasksRejected`
       - `agentStats` (length `N`)
       - `monitorReport`
       - `masterChainValid`
       - `masterAudit` (result of `noether-mutant audit --root <mutantRoot> --json`)
       - `elapsedMs`
- `cli.mjs`: parses `--n`, `--family`, `--monitor-mode`, `--tasks`, `--root` from `process.argv`, builds a realistic default task mix from repo fixtures (`quartic_auto.cert.json`, `ramsey_r33_n6_unsat.{cnf,drat}`, `15_v7_multi_domain_discovery.ncore`), runs `NoetherMegaSwarm`, and prints JSON summary.
- Verify syntax with `node --check` on all 3 files.
- Commit only `tools/noether-symbiote/megaswarm/{monitor,master,cli}.mjs`.

## Task 4: End-to-End 10x10 Mega Swarm Tests, README & CI

Create `tools/noether-symbiote/tests/megaswarm.test.mjs`, update `tools/noether-symbiote/README.md`, and update `.github/workflows/verify.yml`.

Requirements:
- `tools/noether-symbiote/tests/megaswarm.test.mjs` using `node:test` + `node:assert/strict`:
  - **Test 1 (Full 10×10 Mega Swarm — `separate` monitor mode):**
    - Instantiates `NoetherMegaSwarm` with `n: 0` (Noether auto-defines `N = 10`), `monitorMode: "separate"`, temp `rootDir`, and **20 tasks** mixing:
      - Valid `verify_cert` (`discoveries/vade_v7/out/algebra/quartic_auto.cert.json`)
      - Valid `verify_drat` (`discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.{cnf,drat}`)
      - `translate` (`examples/15_v7_multi_domain_discovery.ncore` -> `"english"`)
      - `evolve` (`quartic_auto.cert.json`, `generations: 1`)
      - Exactly 1 intentionally tampered `verify_cert` (temp file with `"lower_bound": "999"`)
    - Asserts: `report.master === "noether"`, `report.n === 10`, `report.monitorMode === "separate"`, `report.monitorCount === 10`, `report.tasksCompleted === 20`, `report.tasksSucceeded === 19`, `report.tasksRejected === 1`, every single one of the 10 agents ran `>= 1` task, `report.monitorReport.allHealthy === true`, `report.monitorReport.agents.length === 10`, `report.masterChainValid === true`, and `report.masterAudit.valid === true`.
  - **Test 2 (Custom Noether-assigned `N = 4` — `combined` monitor mode):**
    - Instantiates `NoetherMegaSwarm` with `n: 4`, `monitorMode: "combined"`, 8 valid tasks.
    - Asserts: `report.n === 4`, `report.monitorCount === 1`, `report.tasksSucceeded === 8`, `report.tasksRejected === 0`, `report.monitorReport.allHealthy === true`, `report.masterChainValid === true`.
  - **Test 3 (CLI syntax check):** `node --check` on `tools/noether-symbiote/megaswarm/cli.mjs`.
  - Cleans up temp directories in `finally`.
- Update `tools/noether-symbiote/README.md` with a concise `### 6. Noether-Mastered Mega Swarm` section documenting `noether-mutant mega-plan`, `separate` vs `combined` monitors, and `node tools/noether-symbiote/megaswarm/cli.mjs`.
- Update `.github/workflows/verify.yml` `symbiote` job to build `bin/noether-mutant` (`CGO_ENABLED=0 go build -o bin/noether-mutant ./cmd/noether-mutant`) and run `node --test tools/noether-symbiote/tests/megaswarm.test.mjs`.
- Run `node --test tools/noether-symbiote/tests/megaswarm.test.mjs` and confirm all 3 tests pass!
- Commit only `tools/noether-symbiote/tests/megaswarm.test.mjs`, `tools/noether-symbiote/README.md`, and `.github/workflows/verify.yml`.
