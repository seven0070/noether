package rsi

import (
	"bufio"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/repair"
	"noether/internal/swarm"
)

const (
	keplerSrc = "../../testdata/fail/01_unit_mismatch_kepler.noe"
	goodSrc   = "../../examples/02_sos_and_quintic_root.noe"
)

func needBin(t *testing.T) string {
	t.Helper()
	bin, err := swarm.FindNoetherBin()
	if err != nil {
		t.Skipf("bin/noether not found: %v", err)
	}
	return bin
}

func copyTo(t *testing.T, dir, src string) string {
	t.Helper()
	b, err := os.ReadFile(src)
	if err != nil {
		t.Fatal(err)
	}
	dst := filepath.Join(dir, filepath.Base(src))
	if err := os.WriteFile(dst, b, 0o644); err != nil {
		t.Fatal(err)
	}
	return dst
}

func noetherCheckOK(t *testing.T, bin, file string) bool {
	t.Helper()
	return exec.Command(bin, "check", file).Run() == nil
}

func readLog(t *testing.T, path string) []RSIIteration {
	t.Helper()
	f, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	var out []RSIIteration
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		var it RSIIteration
		if err := json.Unmarshal(sc.Bytes(), &it); err != nil {
			t.Fatalf("unparseable log line %q: %v", sc.Text(), err)
		}
		out = append(out, it)
	}
	return out
}

func TestEnginePromotesVerifiedKeplerRepair(t *testing.T) {
	bin := needBin(t)
	dir := t.TempDir()
	kepler, good := copyTo(t, dir, keplerSrc), copyTo(t, dir, goodSrc)
	origKepler, _ := os.ReadFile(kepler)
	if noetherCheckOK(t, bin, kepler) {
		t.Fatal("precondition: kepler copy must fail")
	}
	logPath := filepath.Join(dir, "audit.jsonl")
	res, err := RunEngine(RSIConfig{Targets: []string{kepler, good}, MaxIterations: 3, Workers: 2, LogPath: logPath, NoetherBin: bin})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Iterations) != 2 || res.Promoted != 1 || res.RolledBack != 0 {
		t.Fatalf("expected PROMOTED then NOOP, got %+v", res)
	}
	it := res.Iterations[0]
	if it.Decision != DecisionPromoted || it.DeltaPassCount != 1 || it.SoundnessRegressions != 0 ||
		it.Baseline.PassedTargets != 1 || it.Baseline.RefutedTargets != 1 ||
		it.Candidate.PassedTargets != 2 || it.Candidate.RefutedTargets != 0 || !it.Baseline.TCBVerified || !it.Candidate.TCBVerified {
		t.Fatalf("bad promotion record: %+v", it)
	}
	if len(it.Patched) != 1 || !strings.Contains(it.Patched[0].Strategy, "dim-balance") || it.Timestamp == "" {
		t.Fatalf("missing patch provenance: %+v", it)
	}
	if res.Iterations[1].Decision != DecisionNoop {
		t.Fatalf("iteration 2 must be NOOP: %+v", res.Iterations[1])
	}
	// The promoted file on disk really passes the real binary now, and actually changed.
	now, _ := os.ReadFile(kepler)
	if string(now) == string(origKepler) || !noetherCheckOK(t, bin, kepler) {
		t.Fatal("promoted Kepler file does not verify")
	}
	if res.Final.PassedTargets != 2 {
		t.Fatalf("final metrics: %+v", res.Final)
	}
	// JSONL audit log: one parseable record per iteration, in order.
	recs := readLog(t, logPath)
	if len(recs) != 2 || recs[0].Decision != DecisionPromoted || recs[1].Decision != DecisionNoop || recs[0].Iteration != 1 || recs[1].Iteration != 2 {
		t.Fatalf("bad audit log: %+v", recs)
	}
	// Re-running appends (never truncates).
	if _, err := RunEngine(RSIConfig{Targets: []string{kepler, good}, LogPath: logPath, NoetherBin: bin}); err != nil {
		t.Fatal(err)
	}
	if got := len(readLog(t, logPath)); got != 3 {
		t.Fatalf("log must append, have %d records", got)
	}
}

func fixKepler(t *testing.T) func(string) string {
	return func(target string) string {
		rr, err := repair.Attempt(target)
		if err != nil || !rr.Repaired {
			t.Fatalf("repair precondition failed: %+v %v", rr, err)
		}
		return rr.PatchedSource
	}
}

func TestEngineRollsBackWhenCandidateRegressesPassingTarget(t *testing.T) {
	bin := needBin(t)
	dir := t.TempDir()
	kepler, good := copyTo(t, dir, keplerSrc), copyTo(t, dir, goodSrc)
	origK, _ := os.ReadFile(kepler)
	origG, _ := os.ReadFile(good)
	fix := fixKepler(t)
	// Fixes Kepler (+1 pass) but corrupts the passing file (-1 pass): net delta 0, 1 soundness regression.
	prop := func(_ int, failing []swarm.TargetResult, _ []string) ([]Patch, error) {
		return []Patch{
			{Target: kepler, Source: fix(kepler), Strategy: "legit-fix"},
			{Target: good, Source: string(origG) + "\nlet = = broken\n", Strategy: "sabotage"},
		}, nil
	}
	logPath := filepath.Join(dir, "log.jsonl")
	res, err := RunEngine(RSIConfig{Targets: []string{kepler, good}, LogPath: logPath, NoetherBin: bin, Proposer: prop})
	if err != nil {
		t.Fatal(err)
	}
	if len(res.Iterations) != 1 || res.RolledBack != 1 || res.Promoted != 0 {
		t.Fatalf("expected single ROLLBACK: %+v", res)
	}
	it := res.Iterations[0]
	if it.Decision != DecisionRollback || it.SoundnessRegressions != 1 || it.DeltaPassCount != 0 || !it.RestoredBaseline || !strings.Contains(it.Reason, "regressed") {
		t.Fatalf("bad rollback record: %+v", it)
	}
	k2, _ := os.ReadFile(kepler)
	g2, _ := os.ReadFile(good)
	if string(k2) != string(origK) || string(g2) != string(origG) {
		t.Fatal("baseline bytes were not restored exactly")
	}
	if recs := readLog(t, logPath); len(recs) != 1 || recs[0].Decision != DecisionRollback {
		t.Fatalf("rollback not logged: %+v", recs)
	}
}

func TestEngineRollsBackWhenCandidateFailsVerification(t *testing.T) {
	bin := needBin(t)
	dir := t.TempDir()
	kepler := copyTo(t, dir, keplerSrc)
	orig, _ := os.ReadFile(kepler)
	// A bogus "repair" that still doesn't verify (and may even be faster): must never be promoted.
	prop := func(int, []swarm.TargetResult, []string) ([]Patch, error) {
		return []Patch{{Target: kepler, Source: "let x = = =\n", Strategy: "garbage"}}, nil
	}
	res, err := RunEngine(RSIConfig{Targets: []string{kepler}, LogPath: filepath.Join(dir, "l.jsonl"), NoetherBin: bin, Proposer: prop})
	if err != nil {
		t.Fatal(err)
	}
	it := res.Iterations[0]
	if it.Decision != DecisionRollback || it.DeltaPassCount != 0 || it.Candidate.PassedTargets != 0 || !it.RestoredBaseline {
		t.Fatalf("garbage candidate must roll back: %+v", it)
	}
	now, _ := os.ReadFile(kepler)
	if string(now) != string(orig) {
		t.Fatal("baseline not restored")
	}
}

func TestEngineRollsBackWhenTCBIsTampered(t *testing.T) {
	bin := needBin(t)
	dir := t.TempDir()
	kepler := copyTo(t, dir, keplerSrc)
	orig, _ := os.ReadFile(kepler)
	tcbCopy := filepath.Join(dir, "noether-verify")
	b, err := os.ReadFile(filepath.Join(filepath.Dir(bin), "noether-verify"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(tcbCopy, b, 0o755); err != nil {
		t.Fatal(err)
	}
	fix := fixKepler(t)
	// A "valid" repair whose proposer also mutates the TCB binary: the repair must not be trusted.
	prop := func(int, []swarm.TargetResult, []string) ([]Patch, error) {
		f, err := os.OpenFile(tcbCopy, os.O_APPEND|os.O_WRONLY, 0)
		if err != nil {
			return nil, err
		}
		f.Write([]byte{0})
		f.Close()
		return []Patch{{Target: kepler, Source: fix(kepler), Strategy: "fix+tcb-tamper"}}, nil
	}
	res, err := RunEngine(RSIConfig{Targets: []string{kepler}, LogPath: filepath.Join(dir, "l.jsonl"), NoetherBin: bin, TCBVerifyBin: tcbCopy, Proposer: prop})
	if err != nil {
		t.Fatal(err)
	}
	it := res.Iterations[0]
	if it.Decision != DecisionRollback || it.Candidate.TCBVerified || it.DeltaPassCount != 1 || !strings.Contains(it.Reason, "TCB") {
		t.Fatalf("tampered TCB must force rollback despite +1 pass: %+v", it)
	}
	now, _ := os.ReadFile(kepler)
	if string(now) != string(orig) {
		t.Fatal("baseline not restored")
	}
}

func TestEngineNoopWhenNothingFails(t *testing.T) {
	bin := needBin(t)
	dir := t.TempDir()
	good := copyTo(t, dir, goodSrc)
	res, err := RunEngine(RSIConfig{Targets: []string{good}, LogPath: filepath.Join(dir, "l.jsonl"), NoetherBin: bin})
	if err != nil || len(res.Iterations) != 1 || res.Iterations[0].Decision != DecisionNoop {
		t.Fatalf("expected NOOP: %+v %v", res, err)
	}
}

func TestGateRules(t *testing.T) {
	base := RSIMetrics{TotalTargets: 3, PassedTargets: 2, TotalDurationMS: 100, TCBVerified: true}
	c := func(p int, d float64, tcb bool) RSIMetrics {
		return RSIMetrics{TotalTargets: 3, PassedTargets: p, TotalDurationMS: d, TCBVerified: tcb}
	}
	cases := []struct {
		name string
		cand RSIMetrics
		reg  int
		all  bool
		want bool
	}{
		{"more passes", c(3, 150, true), 0, true, true},
		{"more passes but regression", c(3, 50, true), 1, true, false},
		{"equal passes faster", c(2, 90, true), 0, true, true},
		{"equal passes faster but patched file still failing", c(2, 90, true), 0, false, false},
		{"equal passes slower", c(2, 110, true), 0, true, false},
		{"fewer passes faster", c(1, 10, true), 0, true, false},
		{"better but TCB unverified", c(3, 50, false), 0, true, false},
	}
	for _, tc := range cases {
		if got, why := Gate(base, tc.cand, tc.reg, tc.all); got != tc.want {
			t.Errorf("%s: got %v (%s) want %v", tc.name, got, why, tc.want)
		}
	}
}
