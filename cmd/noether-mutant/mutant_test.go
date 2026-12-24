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
