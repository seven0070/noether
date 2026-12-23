package solverbridge

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/kernel"
)

func writeCNF(t *testing.T, dir, name, body string) string {
	t.Helper()
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

// pigeonhole returns DIMACS for PHP(p pigeons, h holes); UNSAT when p > h.
func pigeonhole(p, h int) string {
	v := func(i, j int) int { return i*h + j + 1 }
	var cl []string
	for i := 0; i < p; i++ {
		var parts []string
		for j := 0; j < h; j++ {
			parts = append(parts, fmt.Sprint(v(i, j)))
		}
		cl = append(cl, strings.Join(parts, " ")+" 0")
	}
	for j := 0; j < h; j++ {
		for a := 0; a < p; a++ {
			for b := a + 1; b < p; b++ {
				cl = append(cl, fmt.Sprintf("-%d -%d 0", v(a, j), v(b, j)))
			}
		}
	}
	return fmt.Sprintf("p cnf %d %d\n%s\n", p*h, len(cl), strings.Join(cl, "\n"))
}

func requireVerifier(t *testing.T) string {
	t.Helper()
	v, err := FindVerifier("")
	if err != nil {
		t.Skipf("bin/noether-verify not available: %v", err)
	}
	return v
}

func solverByName(t *testing.T, name string) Solver {
	t.Helper()
	for _, s := range DiscoverSolvers() {
		if s.Name == name {
			return s
		}
	}
	t.Skipf("solver %s not installed", name)
	return Solver{}
}

func shFake(name, script string) Solver {
	return Solver{Name: name, Path: "/bin/sh", ArgsTemplate: []string{"-c", script, "--", "{cnf}", "{drat}"}, Format: FormatDIMACSStdout, EmitsDRAT: true}
}

func TestParseDIMACSAndCheckModel(t *testing.T) {
	cnf, err := ParseDIMACS([]byte("c hi\np cnf 3 2\n1 -2\n0 2 3 0\n"))
	if err != nil || cnf.NumVars != 3 || len(cnf.Clauses) != 2 {
		t.Fatalf("parse: %+v %v", cnf, err)
	}
	if err := cnf.CheckModel([]int{1, 2, -3}); err != nil {
		t.Fatalf("good model rejected: %v", err)
	}
	if err := cnf.CheckModel([]int{-1, -2, -3}); err == nil {
		t.Fatal("bad model accepted")
	}
	if err := cnf.CheckModel([]int{1, -1, 2}); err == nil {
		t.Fatal("contradictory model accepted")
	}
	if err := cnf.CheckModel([]int{1}); err == nil {
		t.Fatal("partial model that leaves clause 2 unsatisfied accepted")
	}
	if _, err := ParseDIMACS([]byte("1 2 0\n")); err == nil {
		t.Fatal("missing header accepted")
	}
}

func TestDiscoverSolversOrder(t *testing.T) {
	ss := DiscoverSolvers()
	if len(ss) == 0 {
		t.Skip("no solvers installed")
	}
	rank := map[string]int{"kissat": 0, "cadical": 1, "minisat": 2, "z3": 3}
	for i := 1; i < len(ss); i++ {
		if rank[ss[i-1].Name] >= rank[ss[i].Name] {
			t.Fatalf("not in preference order: %v", ss)
		}
	}
	for _, s := range ss {
		if !isExecFile(s.Path) {
			t.Fatalf("%s not executable", s.Path)
		}
	}
}

// Live: real industrial solvers solve PHP(4,3) / PHP(6,5); proofs verified by bin/noether-verify -> PROVED.
func TestLiveIndustrialSolversUNSATProved(t *testing.T) {
	requireVerifier(t)
	dir := t.TempDir()
	for _, tc := range []struct{ p, h int }{{4, 3}, {6, 5}} {
		cnf := writeCNF(t, dir, fmt.Sprintf("php%d%d.cnf", tc.p, tc.h), pigeonhole(tc.p, tc.h))
		for _, name := range []string{"kissat", "cadical"} {
			s := solverByName(t, name)
			res, err := SolveDIMACS(context.Background(), s, cnf, Options{Timeout: 60 * time.Second})
			if err != nil {
				t.Fatal(err)
			}
			if res.Claim != "UNSAT" || res.Status != kernel.StatusProved || res.DRATBytes == 0 {
				t.Fatalf("%s PHP(%d,%d): want PROVED via noether-verify, got %+v", name, tc.p, tc.h, res)
			}
			if !strings.Contains(res.VerifierOutput, "VALID") {
				t.Fatalf("verifier output missing VALID: %q", res.VerifierOutput)
			}
			t.Logf("%s PHP(%d,%d): PROVED solve=%.1fms verify=%.1fms drat=%dB limits=%v", name, tc.p, tc.h, res.SolveMs, res.VerifyMs, res.DRATBytes, res.LimitsApplied)
		}
	}
}

func TestLiveBestSolverUNSATAndSAT(t *testing.T) {
	requireVerifier(t)
	if len(DiscoverSolvers()) == 0 {
		t.Skip("no solvers")
	}
	dir := t.TempDir()
	res, err := SolveDIMACSWithBestSolver(context.Background(), writeCNF(t, dir, "u.cnf", pigeonhole(5, 4)), Options{})
	if err != nil || res.Status != kernel.StatusProved {
		t.Fatalf("best-solver UNSAT: %+v %v", res, err)
	}
	t.Logf("best solver for UNSAT: %s", res.Solver)
	res, err = SolveDIMACSWithBestSolver(context.Background(), writeCNF(t, dir, "s.cnf", pigeonhole(4, 4)), Options{})
	if err != nil || res.Status != kernel.StatusChecked || res.Claim != "SAT" || len(res.Model) == 0 {
		t.Fatalf("best-solver SAT: %+v %v", res, err)
	}
}

func TestLiveSATModelCheckedAllSolvers(t *testing.T) {
	dir := t.TempDir()
	cnf := writeCNF(t, dir, "sat.cnf", pigeonhole(5, 5))
	n := 0
	for _, s := range DiscoverSolvers() {
		res, err := SolveDIMACS(context.Background(), s, cnf, Options{Timeout: 30 * time.Second})
		if err != nil {
			t.Fatal(err)
		}
		if res.Status != kernel.StatusChecked {
			t.Fatalf("%s: want CHECKED for SAT, got %+v", s.Name, res)
		}
		if res.Status.IsStrong() {
			t.Fatalf("SAT result must never be a strong status")
		}
		n++
	}
	if n == 0 {
		t.Skip("no solvers installed")
	}
}

// Real archived proof from discoveries/proofs: independent bin/noether-verify accepts it, and a live solver re-solves it.
func TestLiveDiscoveriesProofInstance(t *testing.T) {
	v := requireVerifier(t)
	root := filepath.Dir(filepath.Dir(v))
	cnf := filepath.Join(root, "discoveries", "proofs", "track_a", "wr3_1_1_1_n24.cnf")
	if _, err := os.Stat(cnf); err != nil {
		t.Skip("discoveries proof not present")
	}
	s := solverByName(t, "cadical")
	res, err := SolveDIMACS(context.Background(), s, cnf, Options{Timeout: 120 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	if res.Claim != "UNSAT" || res.Status != kernel.StatusProved {
		t.Fatalf("discoveries instance: %+v", res)
	}
	t.Logf("discoveries wr3_1_1_1_n24 re-proved by cadical: solve=%.1fms verify=%.1fms", res.SolveMs, res.VerifyMs)
}

func TestLyingSolverFakeUNSATRefuted(t *testing.T) {
	requireVerifier(t)
	dir := t.TempDir()
	sat := writeCNF(t, dir, "sat.cnf", "p cnf 2 2\n1 2 0\n-1 2 0\n")
	// Claims UNSAT and writes a bogus DRAT proof "0" (empty clause) for a satisfiable formula.
	liar := shFake("liar-unsat", "echo 's UNSATISFIABLE'; printf '0\\n' > \"$2\"; exit 20")
	res, err := SolveDIMACS(context.Background(), liar, sat, Options{Timeout: 10 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	if res.Status != kernel.StatusRefuted || res.Claim != "UNSAT" {
		t.Fatalf("fake UNSAT must be REFUTED, got %+v", res)
	}
}

func TestLyingSolverUNSATWithoutProofIsNeverProved(t *testing.T) {
	requireVerifier(t)
	dir := t.TempDir()
	sat := writeCNF(t, dir, "sat.cnf", "p cnf 1 1\n1 0\n")
	liar := shFake("liar-noproof", "echo 's UNSATISFIABLE'; exit 20")
	res, _ := SolveDIMACS(context.Background(), liar, sat, Options{Timeout: 10 * time.Second})
	if res.Status == kernel.StatusProved || res.Status.IsStrong() && res.Status != kernel.StatusRefuted {
		t.Fatalf("proofless UNSAT must not be proved: %+v", res)
	}
	if res.Status != kernel.StatusUnknown {
		t.Fatalf("expected UNKNOWN, got %+v", res)
	}
}

func TestLyingSolverFakeSATRefuted(t *testing.T) {
	dir := t.TempDir()
	unsat := writeCNF(t, dir, "unsat.cnf", "p cnf 1 2\n1 0\n-1 0\n")
	liar := shFake("liar-sat", "echo 's SATISFIABLE'; echo 'v 1 0'; exit 10")
	res, err := SolveDIMACS(context.Background(), liar, unsat, Options{Timeout: 10 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	if res.Status != kernel.StatusRefuted || res.Claim != "SAT" {
		t.Fatalf("fake SAT must be REFUTED, got %+v", res)
	}
	// Lying about a wrong model on a satisfiable formula is also caught.
	sat := writeCNF(t, dir, "sat.cnf", "p cnf 2 2\n1 0\n2 0\n")
	liar2 := shFake("liar-model", "echo 's SATISFIABLE'; echo 'v -1 -2 0'")
	res, _ = SolveDIMACS(context.Background(), liar2, sat, Options{Timeout: 10 * time.Second})
	if res.Status != kernel.StatusRefuted {
		t.Fatalf("wrong model must be REFUTED, got %+v", res)
	}
}

func TestTimeoutIsUnknownAndKillsSolver(t *testing.T) {
	dir := t.TempDir()
	cnf := writeCNF(t, dir, "x.cnf", "p cnf 1 1\n1 0\n")
	slow := shFake("slow", "exec sleep 30")
	t0 := time.Now()
	res, err := SolveDIMACS(context.Background(), slow, cnf, Options{Timeout: 300 * time.Millisecond})
	if err != nil {
		t.Fatal(err)
	}
	if res.Status != kernel.StatusUnknown || !strings.Contains(res.Detail, "timed out") {
		t.Fatalf("timeout result: %+v", res)
	}
	if time.Since(t0) > 5*time.Second {
		t.Fatalf("solver was not killed promptly")
	}
}

func TestMissingVerifierNeverYieldsProved(t *testing.T) {
	dir := t.TempDir()
	cnf := writeCNF(t, dir, "u.cnf", "p cnf 1 2\n1 0\n-1 0\n")
	good := shFake("fake-ok", "echo 's UNSATISFIABLE'; printf '0\\n' > \"$2\"")
	res, err := SolveDIMACS(context.Background(), good, cnf, Options{Timeout: 5 * time.Second, VerifyBin: filepath.Join(dir, "nope")})
	if err != nil {
		t.Fatal(err)
	}
	if res.Status != kernel.StatusUnknown {
		t.Fatalf("without a verifier the UNSAT claim must stay UNKNOWN, got %+v", res)
	}
}

func TestPrlimitAppliedWhenAvailable(t *testing.T) {
	dir := t.TempDir()
	cnf := writeCNF(t, dir, "x.cnf", "p cnf 1 1\n1 0\n")
	ok := shFake("ok", "echo 's SATISFIABLE'; echo 'v 1 0'")
	res, err := SolveDIMACS(context.Background(), ok, cnf, Options{Timeout: 5 * time.Second, MemLimitBytes: 512 << 20})
	if err != nil || res.Status != kernel.StatusChecked {
		t.Fatalf("%+v %v", res, err)
	}
	t.Logf("limits applied (prlimit): %v", res.LimitsApplied)
	res, _ = SolveDIMACS(context.Background(), ok, cnf, Options{Timeout: 5 * time.Second, NoLimits: true})
	if res.LimitsApplied {
		t.Fatal("NoLimits ignored")
	}
}
