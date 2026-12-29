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
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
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
	if len(rep.CoreDefs) != 7 {
		t.Fatalf("expected 7 core defs (NoetherPrime, noetherFact, noetherSum, noetherFib, noetherChoose, noetherDeg, noetherDegSum), got %v", rep.CoreDefs)
	}

	// Independently verify the emitted standalone file directly with `lean <file>`.
	raw, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatalf("read exported file: %v", err)
	}
	if !strings.Contains(string(raw), "theorem noether_euclid_inf_primes") ||
		!strings.Contains(string(raw), "theorem noether_gauss_sum") ||
		!strings.Contains(string(raw), "theorem noether_handshaking_even") ||
		!strings.Contains(string(raw), "theorem noether_sqrt_prime_irrational") ||
		!strings.Contains(string(raw), "theorem noether_sum_cubes") {
		t.Fatalf("exported file missing expected prelude theorems")
	}
	cmd := exec.Command(leanBin, outPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("standalone lean check failed on exported theory: %v\n%s", err, string(out))
	}
}

func TestEnsureCoreDefsTransitiveDeps(t *testing.T) {
	stmt := "theorem test_deg_sum : ∀ (adj : Nat → Nat → Bool) (n : Nat), noetherDegSum adj n = 0 := by sorry\n"
	out := EnsureCoreDefs(stmt)
	iSum := strings.Index(out, "def noetherSum ")
	iDeg := strings.Index(out, "def noetherDeg ")
	iDegSum := strings.Index(out, "def noetherDegSum ")
	if iSum < 0 || iDeg < 0 || iDegSum < 0 {
		t.Fatalf("expected transitive defs noetherSum, noetherDeg, and noetherDegSum to be emitted; got:\n%s", out)
	}
	if !(iSum < iDeg && iDeg < iDegSum) {
		t.Fatalf("expected canonical dependency order noetherSum < noetherDeg < noetherDegSum, got indices %d, %d, %d", iSum, iDeg, iDegSum)
	}
	// Idempotency check.
	if EnsureCoreDefs(out) != out {
		t.Fatalf("EnsureCoreDefs is not idempotent on transitive defs")
	}
}

