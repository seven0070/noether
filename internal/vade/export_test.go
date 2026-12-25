package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestExportVerifiedTheoryFullPrelude(t *testing.T) {
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	added := LoadPreludeInto(lib)
	if added < 35 {
		t.Fatalf("expected at least 35 prelude lemmas (Nat + Int + Div + Primes + Sums), got %d", added)
	}

	outPath := filepath.Join(t.TempDir(), "NoetherTheory.lean")
	rep, err := ExportVerifiedTheory(context.Background(), lib, leanBin, outPath)
	if err != nil {
		t.Fatalf("ExportVerifiedTheory failed: %v", err)
	}
	if !rep.VerifiedByLean || !rep.CleanAxioms {
		t.Fatalf("expected VerifiedByLean && CleanAxioms, got %+v", rep)
	}
	if rep.TheoremCount != added {
		t.Fatalf("expected %d theorems exported, got %d", added, rep.TheoremCount)
	}
	if len(rep.CoreDefs) != 5 {
		t.Fatalf("expected 5 core defs (NoetherPrime, noetherFact, noetherSum, noetherFib, noetherChoose), got %v", rep.CoreDefs)
	}

	// Independently verify the emitted standalone file directly with `lean <file>`.
	raw, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatalf("read exported file: %v", err)
	}
	if !strings.Contains(string(raw), "theorem noether_euclid_inf_primes") || !strings.Contains(string(raw), "theorem noether_gauss_sum") {
		t.Fatalf("exported file missing expected Stair 16 theorems")
	}
	cmd := exec.Command(leanBin, outPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("standalone lean check failed on exported theory: %v\n%s", err, string(out))
	}
}
