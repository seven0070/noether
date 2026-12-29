package vade

import (
	"context"
	"os"
	"os/exec"
	"strings"
	"testing"
)

func TestDiscoverESMod1PrimesAndExactCoverage(t *testing.T) {
	specs, err := DiscoverESMod1Primes(137, 3)
	if err != nil {
		t.Fatalf("DiscoverESMod1Primes: %v", err)
	}
	if len(specs) != 3 {
		t.Fatalf("expected 3 specs, got %d", len(specs))
	}
	for _, s := range specs {
		if s.Prime < 137 || s.Prime%4 != 1 || !ptVerifyESWitness(s.Prime, s.WitnessX, s.WitnessY, s.WitnessZ) {
			t.Fatalf("invalid ES prime spec: %+v", s)
		}
		if len(s.Divisors) == 0 || s.CoveredClasses != 1+len(s.Divisors) {
			t.Fatalf("missing Mordell-mod-1 divisors: %+v", s)
		}
	}

	_, baseComb := ComputeExactESCoverage(nil)
	_, extComb := ComputeExactESCoverage(specs)
	if extComb.CoveredPct <= baseComb.CoveredPct || extComb.CoveredPct <= 99.953764 {
		t.Fatalf("expected combined density to strictly improve past 99.953764%%: base=%v ext=%v", baseComb.CoveredPct, extComb.CoveredPct)
	}
}

func TestSynthesizeCollatzMod2kExactTerras(t *testing.T) {
	want := map[int]int{
		2: 3,  // 3/4  (75.00%)
		3: 6,  // 6/8  (75.00%)
		4: 13, // 13/16 (81.25%)
		5: 28, // 28/32 (87.50%)
		6: 56, // 56/64 (87.50%)
	}
	for k, expCov := range want {
		spec, err := SynthesizeCollatzMod2kSpec(k)
		if err != nil {
			t.Fatalf("SynthesizeCollatzMod2kSpec(%d): %v", k, err)
		}
		if spec.TotalCovered != expCov {
			t.Fatalf("k=%d modulus=%d: got total_covered=%d want %d", k, spec.Modulus, spec.TotalCovered, expCov)
		}
	}
}

func TestFrontierCoverageLedgerHashChainAndTamper(t *testing.T) {
	home := t.TempDir()
	_, err := RunFrontierSynthesis(context.Background(), FrontierSynthOptions{
		Home:        home,
		ESMinPrime:  137,
		ESCount:     2,
		CollatzMaxK: 4,
		VerifyLean:  false,
	})
	if err != nil {
		t.Fatalf("RunFrontierSynthesis offline 1: %v", err)
	}
	_, err = RunFrontierSynthesis(context.Background(), FrontierSynthOptions{
		Home:        home,
		ESMinPrime:  157,
		ESCount:     1,
		CollatzMaxK: 5,
		VerifyLean:  false,
	})
	if err != nil {
		t.Fatalf("RunFrontierSynthesis offline 2: %v", err)
	}
	count, ok, err := VerifyFrontierCoverageLedger(home)
	if err != nil || !ok || count != 2 {
		t.Fatalf("expected valid 2-entry ledger, got count=%d ok=%v err=%v", count, ok, err)
	}

	// Tamper with ledger file -> MUST fail closed.
	lp := coverageLedgerPath(home)
	raw, _ := os.ReadFile(lp)
	tampered := strings.Replace(string(raw), `"open_conjecture_honesty":true`, `"open_conjecture_honesty":false`, 1)
	if err := os.WriteFile(lp, []byte(tampered), 0o644); err != nil {
		t.Fatalf("tamper write: %v", err)
	}
	if _, ok, err := VerifyFrontierCoverageLedger(home); ok || err == nil {
		t.Fatal("expected tampered ledger to fail hash-chain verification")
	}
}

func TestRunFrontierSynthesisLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 frontier synthesis test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 frontier synthesis test")
	}
	home := t.TempDir()
	outDir := t.TempDir()
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}
	rep, err := RunFrontierSynthesis(context.Background(), FrontierSynthOptions{
		Home:        home,
		OutDir:      outDir,
		LakeDir:     "../../substrate",
		LeanBin:     leanBin,
		ESMinPrime:  137,
		ESCount:     2,
		CollatzMaxK: 5,
		VerifyLean:  true,
		Chamber:     srv,
	})
	if err != nil {
		t.Fatalf("RunFrontierSynthesis live Lean: %v", err)
	}
	if len(rep.LedgerEntry.ESVerifiedModules) != 2 || len(rep.LedgerEntry.CollatzVerifiedModules) != 4 {
		t.Fatalf("unexpected verified module counts: es=%v col=%v",
			rep.LedgerEntry.ESVerifiedModules, rep.LedgerEntry.CollatzVerifiedModules)
	}
	if rep.LedgerEntry.NonStandardAxioms != 0 || !rep.LedgerEntry.OpenConjectureHonesty || rep.LedgerEntry.OpenConjectureCount != 12 {
		t.Fatalf("unexpected soundness/honesty: %+v", rep.LedgerEntry)
	}
	if rep.LedgerEntry.ESTowerCombined.CoveredPct <= 99.953764 {
		t.Fatalf("expected combined ES density > 99.953764%%, got %v", rep.LedgerEntry.ESTowerCombined.CoveredPct)
	}
	if rep.DAGSyncHash == "" {
		t.Fatal("expected BranchDAGStore sync hash")
	}
	if count, ok, err := VerifyFrontierCoverageLedger(home); err != nil || !ok || count != 1 {
		t.Fatalf("expected valid 1-entry ledger, got count=%d ok=%v err=%v", count, ok, err)
	}
	srv.mu.Lock()
	graphLen := len(srv.lemmas)
	srv.mu.Unlock()
	if graphLen < 18 {
		t.Fatalf("expected >= 18 modules in chamber-ui graph (substrate + 6 new), got %d", graphLen)
	}
}
