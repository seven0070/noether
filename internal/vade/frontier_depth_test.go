package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestESTypeIIPrime137AndExactCoverage(t *testing.T) {
	sp, err := SynthesizeESTypeIIPrime(137)
	if err != nil {
		t.Fatalf("SynthesizeESTypeIIPrime(137): %v", err)
	}
	if sp.Prime != 137 || sp.B != 240 {
		t.Fatalf("unexpected Type-II spec for p=137: B=%d", sp.B)
	}
	if sp.CoveredMod7_1 != 4 || sp.CoveredMod7_2 != 4 || sp.CoveredMod7_4 != 5 {
		t.Fatalf("unexpected mod-7 coverage counts for p=137: %+v", sp)
	}
	if !ptVerifyESWitness(137, sp.WitnessX, sp.WitnessY, sp.WitnessZ) {
		t.Fatalf("invalid Egyptian witness for p=137: %d,%d,%d", sp.WitnessX, sp.WitnessY, sp.WitnessZ)
	}

	// Compare Type-I only (149, 157) vs Type-I + Type-II (137, 149, 157).
	t1, err := DiscoverESMod1Primes(137, 2)
	if err != nil {
		t.Fatalf("DiscoverESMod1Primes: %v", err)
	}
	_, withoutT2 := ComputeExactESCoverage(t1)
	withT2 := ComputeExactESCombinedWithTypeII(t1, []ESTypeIIPrimeSpec{sp})
	if withT2.CoveredPct <= withoutT2.CoveredPct || withT2.CoveredPct <= 99.956169 {
		t.Fatalf("expected Type-II p=137 to lift density past %.6f%%, got %.6f%%", withoutT2.CoveredPct, withT2.CoveredPct)
	}

	// Third frontier: modular prime-sieve composite density for first 6 primes.
	sieve := ComputeExactSieveCoverage(DefaultSievePrimes(6))
	if sieve.CoveredRat != "809/1001" || sieve.CoveredPct < 80.819 {
		t.Fatalf("unexpected sieve coverage for first 6 primes: %+v", sieve)
	}
}

func TestCollatzMod256TerrasAbove90Pct(t *testing.T) {
	want := map[int]struct {
		mod int
		cov int
	}{
		6: {64, 56},
		7: {128, 115},
		8: {256, 237},
	}
	for k, w := range want {
		spec, err := SynthesizeCollatzMod2kSpec(k)
		if err != nil {
			t.Fatalf("SynthesizeCollatzMod2kSpec(%d): %v", k, err)
		}
		if spec.Modulus != w.mod || spec.TotalCovered != w.cov {
			t.Fatalf("k=%d: got %d/%d, want %d/%d", k, spec.TotalCovered, spec.Modulus, w.cov, w.mod)
		}
	}
	spec8, _ := SynthesizeCollatzMod2kSpec(8)
	if spec8.CoveredPct <= 92.5 {
		t.Fatalf("expected k=8 Terras density > 92.5%%, got %.4f%%", spec8.CoveredPct)
	}
}

func TestSecondOrderFrontiersLiveLeanAndAuditBundle(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 second-order math test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 second-order math test")
	}

	home := t.TempDir()
	outDir := t.TempDir()
	rep, err := RunFrontierSynthesis(context.Background(), FrontierSynthOptions{
		Home:           home,
		OutDir:         outDir,
		LakeDir:        "../../substrate",
		LeanBin:        leanBin,
		ESMinPrime:     137,
		ESCount:        2,
		ESTypeIIPrimes: []int{137},
		CollatzMaxK:    8,
		SieveCount:     6,
		VerifyLean:     true,
	})
	if err != nil {
		t.Fatalf("RunFrontierSynthesis v45.0 live Lean: %v", err)
	}
	if rep.LedgerEntry.NonStandardAxioms != 0 || !rep.LedgerEntry.OpenConjectureHonesty || rep.LedgerEntry.OpenConjectureCount != 12 {
		t.Fatalf("unexpected soundness/honesty: %+v", rep.LedgerEntry)
	}
	if rep.LedgerEntry.ESTowerCombined.CoveredPct <= 99.956169 {
		t.Fatalf("expected combined ES > 99.956169%%, got %.6f%%", rep.LedgerEntry.ESTowerCombined.CoveredPct)
	}
	if rep.LedgerEntry.CollatzModulus != 256 || rep.LedgerEntry.CollatzCoveredClasses != 237 || rep.LedgerEntry.CollatzCoveredPct <= 92.5 {
		t.Fatalf("expected Collatz 237/256 (>92.5%%), got %d/%d (%.4f%%)",
			rep.LedgerEntry.CollatzCoveredClasses, rep.LedgerEntry.CollatzModulus, rep.LedgerEntry.CollatzCoveredPct)
	}
	if rep.LedgerEntry.SieveCoverage == nil || rep.LedgerEntry.SieveCoverage.CoveredRat != "809/1001" {
		t.Fatalf("expected sieve coverage 809/1001, got %+v", rep.LedgerEntry.SieveCoverage)
	}

	// Export portable audit bundle, delete original home, cold-rebuild & verify all 3 frontiers!
	bundlePath := filepath.Join(t.TempDir(), "s69-second-order.tar.gz")
	if _, err := ExportAuditBundle(AuditExportOptions{
		Home:    home,
		OutPath: bundlePath,
		LakeDir: "../../substrate",
	}); err != nil {
		t.Fatalf("ExportAuditBundle: %v", err)
	}
	if err := os.RemoveAll(home); err != nil {
		t.Fatal(err)
	}

	auditRep, err := AuditBundle(context.Background(), AuditVerifyOptions{
		BundlePath: bundlePath,
		LakeDir:    "../../substrate",
		LeanBin:    leanBin,
		VerifyLean: true,
	})
	if err != nil || !auditRep.Verified || !auditRep.LeanRebuilt || !auditRep.CoverageMathRecomputed {
		t.Fatalf("AuditBundle live Lean failed: err=%v rep=%+v", err, auditRep)
	}
	if auditRep.NonStandardAxioms != 0 || auditRep.ESCombinedPct <= 99.956169 || auditRep.CollatzCoveredPct <= 92.5 || auditRep.SieveCoveredPct <= 80.8 {
		t.Fatalf("unexpected audit recomputation metrics: %+v", auditRep)
	}
}
