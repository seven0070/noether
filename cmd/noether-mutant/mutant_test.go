package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func repoRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	return filepath.Clean(filepath.Join(wd, "../.."))
}

func runCLI(t *testing.T, args ...string) (int, string, string) {
	t.Helper()
	var out, errBuf bytes.Buffer
	code := run(args, &out, &errBuf)
	return code, out.String(), errBuf.String()
}

func TestMutantInitStatusAndAdmitCert(t *testing.T) {
	root := t.TempDir()
	repo := repoRoot(t)

	code, out, errOut := runCLI(t, "init", "--root", root, "--json")
	if code != 0 {
		t.Fatalf("init failed (%d): %s %s", code, out, errOut)
	}

	validCert := filepath.Join(repo, "discoveries/vade_v7/out/algebra/quartic_auto.cert.json")
	code, out, errOut = runCLI(t, "admit", "--root", root, "--cert", validCert, "--json")
	if code != 0 {
		t.Fatalf("admit valid cert failed (%d): %s %s", code, out, errOut)
	}
	var rec Receipt
	if err := json.Unmarshal([]byte(out), &rec); err != nil {
		t.Fatalf("parse receipt: %v", err)
	}
	if rec.Status != "VERIFIED" {
		t.Fatalf("expected VERIFIED, got %s", rec.Status)
	}

	// Tamper lower_bound and verify quarantine
	raw, err := os.ReadFile(validCert)
	if err != nil {
		t.Fatal(err)
	}
	tampered := strings.Replace(string(raw), `"lower_bound": "4"`, `"lower_bound": "999"`, 1)
	badCert := filepath.Join(t.TempDir(), "bad.cert.json")
	if err := os.WriteFile(badCert, []byte(tampered), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out, _ = runCLI(t, "admit", "--root", root, "--cert", badCert, "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 on tampered cert, got %d: %s", code, out)
	}
	var badRec Receipt
	if err := json.Unmarshal([]byte(out), &badRec); err != nil {
		t.Fatalf("parse reject receipt: %v", err)
	}
	if badRec.Status != "QUARANTINED" {
		t.Fatalf("expected QUARANTINED, got %s", badRec.Status)
	}

	code, out, errOut = runCLI(t, "status", "--root", root, "--json")
	if code != 0 {
		t.Fatalf("status failed (%d): %s %s", code, out, errOut)
	}
	var st statusReport
	if err := json.Unmarshal([]byte(out), &st); err != nil {
		t.Fatalf("parse status: %v", err)
	}
	if st.Verified != 1 || st.Quarantined != 1 {
		t.Fatalf("expected verified=1 quarantined=1, got %+v", st)
	}
}

func TestMutantAdmitDRAT(t *testing.T) {
	root := t.TempDir()
	repo := repoRoot(t)
	if code, _, errOut := runCLI(t, "init", "--root", root); code != 0 {
		t.Fatalf("init failed: %s", errOut)
	}

	cnf := filepath.Join(repo, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.cnf")
	dratFile := filepath.Join(repo, "discoveries/vade_v7/out/ramsey_r33/ramsey_r33_n6_unsat.drat")

	code, out, errOut := runCLI(t, "admit", "--root", root, "--dimacs", cnf, "--drat", dratFile, "--json")
	if code != 0 {
		t.Fatalf("admit valid DRAT failed (%d): %s %s", code, out, errOut)
	}

	badDRAT := filepath.Join(t.TempDir(), "corrupt.drat")
	if err := os.WriteFile(badDRAT, []byte("d 1 2 3 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	code, out, _ = runCLI(t, "admit", "--root", root, "--dimacs", cnf, "--drat", badDRAT, "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 on corrupt DRAT, got %d: %s", code, out)
	}
}

func TestMutantEvolveAndAtomicRollback(t *testing.T) {
	root := t.TempDir()
	repo := repoRoot(t)
	if code, _, errOut := runCLI(t, "init", "--root", root); code != 0 {
		t.Fatalf("init failed: %s", errOut)
	}

	validCert := filepath.Join(repo, "discoveries/vade_v7/out/algebra/quartic_auto.cert.json")
	code, out, errOut := runCLI(t, "evolve", "--root", root, "--cert", validCert, "--generations", "3", "--seed", "7", "--json")
	if code != 0 {
		t.Fatalf("evolve failed (%d): %s %s", code, out, errOut)
	}
	var rep evolveReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("parse evolve report: %v", err)
	}
	if rep.Promoted == 0 {
		t.Fatalf("expected at least 1 promoted generation, got %+v", rep)
	}
	savedHash := rep.GenomeHash
	savedGen := rep.Generation

	// Tampered cert must trigger atomic rollback and preserve previous genome.json.
	raw, _ := os.ReadFile(validCert)
	badCert := filepath.Join(t.TempDir(), "bad.cert.json")
	_ = os.WriteFile(badCert, []byte(strings.Replace(string(raw), `"lower_bound": "4"`, `"lower_bound": "777"`, 1)), 0o644)

	code, out, _ = runCLI(t, "evolve", "--root", root, "--cert", badCert, "--generations", "2", "--seed", "9", "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 on failed evolution, got %d: %s", code, out)
	}
	var badRep evolveReport
	if err := json.Unmarshal([]byte(out), &badRep); err != nil {
		t.Fatalf("parse bad evolve report: %v", err)
	}
	if badRep.Rollbacks != 2 || badRep.GenomeHash != savedHash || badRep.Generation != savedGen {
		t.Fatalf("atomic rollback failed: expected gen=%d hash=%s, got %+v", savedGen, savedHash, badRep)
	}
}

func TestMutantAuditDetectsLedgerAndArtifactTampering(t *testing.T) {
	root := t.TempDir()
	repo := repoRoot(t)
	if code, _, errOut := runCLI(t, "init", "--root", root); code != 0 {
		t.Fatalf("init failed: %s", errOut)
	}
	validCert := filepath.Join(repo, "discoveries/vade_v7/out/algebra/quartic_auto.cert.json")
	if code, _, errOut := runCLI(t, "admit", "--root", root, "--cert", validCert); code != 0 {
		t.Fatalf("admit failed: %s", errOut)
	}
	if code, out, _ := runCLI(t, "audit", "--root", root, "--json"); code != 0 {
		t.Fatalf("expected clean audit to pass, got %d: %s", code, out)
	}

	// Tamper a promoted verified file.
	matches, _ := filepath.Glob(filepath.Join(root, "verified", "*_quartic_auto.cert.json"))
	if len(matches) != 1 {
		t.Fatalf("expected 1 verified artifact, got %v", matches)
	}
	if err := os.WriteFile(matches[0], []byte(`{"tampered":true}`), 0o644); err != nil {
		t.Fatal(err)
	}
	if code, out, _ := runCLI(t, "audit", "--root", root, "--json"); code != 1 {
		t.Fatalf("expected audit to reject tampered artifact, got %d: %s", code, out)
	}

	// Restore clean root and tamper ledger JSONL.
	root2 := t.TempDir()
	_, _, _ = runCLI(t, "init", "--root", root2)
	_, _, _ = runCLI(t, "admit", "--root", root2, "--cert", validCert)
	lpath := ledgerPath(root2)
	lraw, _ := os.ReadFile(lpath)
	_ = os.WriteFile(lpath, []byte(strings.Replace(string(lraw), "ADMIT", "FORGED", 1)), 0o644)
	if code, out, _ := runCLI(t, "audit", "--root", root2, "--json"); code != 1 {
		t.Fatalf("expected audit to reject tampered ledger, got %d: %s", code, out)
	}
}

func TestMutantSwarmPlan(t *testing.T) {
	root := t.TempDir()
	_, _, _ = runCLI(t, "init", "--root", root)
	code, out, errOut := runCLI(t, "swarm-plan", "--root", root, "--family", "wr3_x_plus_3y_3c", "--cubes", "6", "--json")
	if code != 0 {
		t.Fatalf("swarm-plan failed (%d): %s %s", code, out, errOut)
	}
	var plan SwarmPlan
	if err := json.Unmarshal([]byte(out), &plan); err != nil {
		t.Fatalf("parse swarm plan: %v", err)
	}
	if plan.Cubes != 6 || len(plan.CubeSpecs) != 6 || plan.Family != "wr3_x_plus_3y_3c" {
		t.Fatalf("unexpected swarm plan: %+v", plan)
	}
}

func TestMutantMegaPlan(t *testing.T) {
	root := t.TempDir()
	if code, _, errOut := runCLI(t, "init", "--root", root); code != 0 {
		t.Fatalf("init failed: %s", errOut)
	}

	// 1. Auto-defined N = 10 (--n 0), separate monitor mode, 20 tasks -> 2 each.
	code, out, errOut := runCLI(t, "mega-plan", "--root", root, "--family", "wr3_x_plus_3y_3c", "--n", "0", "--tasks", "20", "--monitor-mode", "separate", "--json")
	if code != 0 {
		t.Fatalf("mega-plan auto failed (%d): %s %s", code, out, errOut)
	}
	var autoPlan MegaSwarmPlan
	if err := json.Unmarshal([]byte(out), &autoPlan); err != nil {
		t.Fatalf("parse mega plan: %v", err)
	}
	if autoPlan.Master != "noether" {
		t.Fatalf("expected master=noether, got %q", autoPlan.Master)
	}
	if autoPlan.N != 10 || len(autoPlan.Assignments) != 10 {
		t.Fatalf("expected auto N=10, got n=%d len=%d", autoPlan.N, len(autoPlan.Assignments))
	}
	if autoPlan.MonitorMode != "separate" || autoPlan.MonitorCount != 10 {
		t.Fatalf("expected separate monitor_count=10, got mode=%s count=%d", autoPlan.MonitorMode, autoPlan.MonitorCount)
	}
	if autoPlan.TotalTasks != 20 {
		t.Fatalf("expected total_tasks=20, got %d", autoPlan.TotalTasks)
	}
	seenMonitors := make(map[string]bool)
	seenTasks := make(map[int]bool)
	for i, a := range autoPlan.Assignments {
		if a.Index != i || a.AgentID != "agent-"+string(rune('0'+i)) {
			// Verify formatted agent_id for i in [0..9]
			t.Fatalf("unexpected agent identity at %d: %+v", i, a)
		}
		if a.V8IsolateID == "" || a.LinuxRootSuffix != a.AgentID {
			t.Fatalf("unexpected isolate/root suffix at %d: %+v", i, a)
		}
		if seenMonitors[a.MonitorID] {
			t.Fatalf("duplicate monitor_id %q in separate mode", a.MonitorID)
		}
		seenMonitors[a.MonitorID] = true
		if len(a.Tasks) != 2 {
			t.Fatalf("expected 2 round-robin tasks for agent %d, got %d", i, len(a.Tasks))
		}
		for _, ts := range a.Tasks {
			if ts.TaskIndex%autoPlan.N != i {
				t.Fatalf("task %d assigned to wrong agent %d", ts.TaskIndex, i)
			}
			if !strings.HasPrefix(ts.TaskID, autoPlan.PlanID+"-t") || ts.AssignmentHex == "" {
				t.Fatalf("invalid task slice %+v", ts)
			}
			seenTasks[ts.TaskIndex] = true
		}
	}
	if len(seenTasks) != 20 {
		t.Fatalf("expected 20 distinct task indices, got %d", len(seenTasks))
	}

	// 2. Explicit --n 4 and combined monitor mode.
	code, out, errOut = runCLI(t, "mega-plan", "--root", root, "--family", "ramsey_r33", "--n", "4", "--monitor-mode", "combined", "--json")
	if code != 0 {
		t.Fatalf("mega-plan explicit n=4 failed (%d): %s %s", code, out, errOut)
	}
	var combinedPlan MegaSwarmPlan
	if err := json.Unmarshal([]byte(out), &combinedPlan); err != nil {
		t.Fatalf("parse combined mega plan: %v", err)
	}
	if combinedPlan.N != 4 || len(combinedPlan.Assignments) != 4 || combinedPlan.TotalTasks != 4 {
		t.Fatalf("expected N=4 TotalTasks=4, got %+v", combinedPlan)
	}
	if combinedPlan.MonitorMode != "combined" || combinedPlan.MonitorCount != 1 {
		t.Fatalf("expected combined monitor_count=1, got mode=%s count=%d", combinedPlan.MonitorMode, combinedPlan.MonitorCount)
	}
	for _, a := range combinedPlan.Assignments {
		if a.MonitorID != "monitor-combined" {
			t.Fatalf("expected monitor-combined, got %q", a.MonitorID)
		}
		if len(a.Tasks) != 1 {
			t.Fatalf("expected 1 task per agent when tasks defaults to N, got %d", len(a.Tasks))
		}
	}

	// 3. --mega flag honors genome.WorkerConcurrency clamped to [10, 16].
	g, err := loadGenome(root)
	if err != nil {
		t.Fatalf("loadGenome: %v", err)
	}
	g.WorkerConcurrency = 14
	if err := saveGenome(root, g); err != nil {
		t.Fatalf("saveGenome: %v", err)
	}
	code, out, errOut = runCLI(t, "mega-plan", "--root", root, "--family", "mega_fam", "--mega", "--json")
	if code != 0 {
		t.Fatalf("mega-plan --mega failed (%d): %s %s", code, out, errOut)
	}
	var megaSized MegaSwarmPlan
	if err := json.Unmarshal([]byte(out), &megaSized); err != nil {
		t.Fatalf("parse mega sized plan: %v", err)
	}
	if megaSized.N != 14 {
		t.Fatalf("expected --mega to pick N=14 from WorkerConcurrency, got %d", megaSized.N)
	}

	// 4. Invalid --monitor-mode exits with code 2.
	code, _, _ = runCLI(t, "mega-plan", "--root", root, "--family", "wr3_x_plus_3y_3c", "--monitor-mode", "invalid")
	if code != 2 {
		t.Fatalf("expected exit 2 on invalid --monitor-mode, got %d", code)
	}

	// 5. Clean audit passes after mega-plan and ledger includes MEGA_PLAN entries.
	code, out, errOut = runCLI(t, "audit", "--root", root, "--json")
	if code != 0 {
		t.Fatalf("expected clean audit after mega-plan, got %d: %s %s", code, out, errOut)
	}
	entries, err := readLedger(root)
	if err != nil {
		t.Fatalf("readLedger: %v", err)
	}
	megaCount := 0
	for _, e := range entries {
		if e.Action == "MEGA_PLAN" {
			megaCount++
		}
	}
	if megaCount != 3 {
		t.Fatalf("expected 3 MEGA_PLAN ledger entries, got %d", megaCount)
	}
}
