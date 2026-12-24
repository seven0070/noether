package oracle

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestDetectAll(t *testing.T) {
	tools := DetectAll()
	if len(tools) != len(KnownTools) {
		t.Fatalf("got %d tools, want %d", len(tools), len(KnownTools))
	}
	name, bin, err := ResolveSATBackend("builtin")
	if err != nil || name != "builtin" || bin != "" {
		t.Fatalf("ResolveSATBackend(builtin) = (%q, %q, %v)", name, bin, err)
	}
	name, _, err = ResolveSATBackend("auto")
	if err != nil || name == "" {
		t.Fatalf("ResolveSATBackend(auto) = (%q, %v)", name, err)
	}
}

func writeFakeOracle(t *testing.T, script string) string {
	t.Helper()
	p := filepath.Join(t.TempDir(), "fake-sat.sh")
	if err := os.WriteFile(p, []byte("#!/usr/bin/env bash\n"+script+"\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestRunExternalSAT_AcceptsVerifiedSAT(t *testing.T) {
	cnf := filepath.Join(t.TempDir(), "sat.cnf")
	if err := os.WriteFile(cnf, []byte("p cnf 2 2\n1 2 0\n-1 2 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	fake := writeFakeOracle(t, `echo "s SATISFIABLE"; echo "v -1 2 0"; exit 10`)
	res, err := RunExternalSAT(context.Background(), fake, "fake-sat", cnf, SATOptions{})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res.Status != "SAT" || !res.VerifiedByTCB || !res.Model[1] || res.Model[0] {
		t.Fatalf("unexpected result: %+v", res)
	}
}

func TestRunExternalSAT_RejectsForgedSATModel(t *testing.T) {
	cnf := filepath.Join(t.TempDir(), "sat.cnf")
	if err := os.WriteFile(cnf, []byte("p cnf 2 2\n1 2 0\n-1 2 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Claims SAT with x1=true, x2=false which violates (-1 2 0).
	fake := writeFakeOracle(t, `echo "s SATISFIABLE"; echo "v 1 -2 0"; exit 10`)
	res, err := RunExternalSAT(context.Background(), fake, "lying-sat", cnf, SATOptions{})
	if err == nil {
		t.Fatalf("expected lying SAT oracle to be REJECTED, got %+v", res)
	}
	if res.VerifiedByTCB {
		t.Fatalf("VerifiedByTCB must be false on forged model")
	}
}

func TestRunExternalSAT_AcceptsVerifiedUNSAT(t *testing.T) {
	cnf := filepath.Join(t.TempDir(), "unsat.cnf")
	if err := os.WriteFile(cnf, []byte("p cnf 1 2\n1 0\n-1 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	fake := writeFakeOracle(t, `printf "0\n" > "$2"; echo "s UNSATISFIABLE"; exit 20`)
	res, err := RunExternalSAT(context.Background(), fake, "fake-unsat", cnf, SATOptions{})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if res.Status != "UNSAT" || !res.VerifiedByTCB || res.RUPSteps != 1 {
		t.Fatalf("unexpected result: %+v", res)
	}
}

func TestRunExternalSAT_RejectsForgedUNSAT(t *testing.T) {
	cnf := filepath.Join(t.TempDir(), "sat.cnf")
	if err := os.WriteFile(cnf, []byte("p cnf 1 1\n1 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Claims UNSAT with empty clause proof on a satisfiable formula.
	fake := writeFakeOracle(t, `printf "0\n" > "$2"; echo "s UNSATISFIABLE"; exit 20`)
	res, err := RunExternalSAT(context.Background(), fake, "lying-unsat", cnf, SATOptions{})
	if err == nil {
		t.Fatalf("expected lying UNSAT oracle to be REJECTED, got %+v", res)
	}
	if res.VerifiedByTCB {
		t.Fatalf("VerifiedByTCB must be false on forged DRAT")
	}
}

func TestExportLean4Rado(t *testing.T) {
	// Valid 2-coloring of {1..4} avoiding x + y = z (Schur S(2)=4): [0, 1, 1, 0].
	spec := RadoWitnessSpec{
		Name:      "schur_2_4",
		NumColors: 2,
		N:         4,
		A:         1,
		B:         1,
		C:         1,
		Offset:    0,
		Distinct:  false,
		Coloring:  []int{0, 1, 1, 0},
	}
	lean, err := ExportLean4Rado(spec)
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	if !strings.Contains(lean, "theorem schur_2_4_valid") || !strings.Contains(lean, "by decide") {
		t.Fatalf("unexpected lean output:\n%s", lean)
	}

	// Invalid coloring (all 0s) must be rejected before export.
	bad := spec
	bad.Coloring = []int{0, 0, 0, 0}
	if _, err := ExportLean4Rado(bad); err == nil {
		t.Fatalf("expected invalid Rado coloring to be rejected")
	}
}

func TestRunSATPortfolio(t *testing.T) {
	dir := t.TempDir()

	// 1. UNSAT instance (pigeonhole / simple contradiction) raced across portfolio.
	unsatCNF := filepath.Join(dir, "unsat.cnf")
	if err := os.WriteFile(unsatCNF, []byte("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	resU, err := RunSATPortfolio(context.Background(), unsatCNF, []string{"kissat", "cadical", "builtin"}, SATOptions{
		WorkDir: filepath.Join(dir, "race_u"),
	})
	if err != nil {
		t.Fatalf("portfolio UNSAT failed: %v", err)
	}
	if resU.Winner == nil || resU.Winner.Status != "UNSAT" || !resU.Winner.VerifiedByTCB {
		t.Fatalf("expected TCB-verified UNSAT winner, got %+v", resU)
	}
	if len(resU.Attempts) == 0 {
		t.Fatalf("expected at least 1 portfolio attempt telemetry entry")
	}

	// 2. SAT instance raced across portfolio.
	satCNF := filepath.Join(dir, "sat.cnf")
	if err := os.WriteFile(satCNF, []byte("p cnf 2 2\n1 2 0\n-1 2 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	resS, err := RunSATPortfolio(context.Background(), satCNF, []string{"builtin", "kissat", "cadical"}, SATOptions{
		WorkDir: filepath.Join(dir, "race_s"),
	})
	if err != nil {
		t.Fatalf("portfolio SAT failed: %v", err)
	}
	if resS.Winner == nil || resS.Winner.Status != "SAT" || !resS.Winner.VerifiedByTCB {
		t.Fatalf("expected TCB-verified SAT winner, got %+v", resS)
	}
}
