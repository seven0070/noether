package vade

import (
	"context"
	"encoding/json"
	"math"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestLoopFrontierDefaultsAndMath(t *testing.T) {
	primes := DefaultDeepPrimeTowerPrimes()
	wantPrimes := []int{
		11, 19, 23, 31, 43, 47, 59, 67, 71, 79,
		83, 103, 107, 127, 131, 167, 179, 191, 223, 239,
	}
	if len(primes) != len(wantPrimes) {
		t.Fatalf("len(DefaultDeepPrimeTowerPrimes()) = %d, want %d", len(primes), len(wantPrimes))
	}
	for i := range wantPrimes {
		if primes[i] != wantPrimes[i] {
			t.Fatalf("primes[%d] = %d, want %d", i, primes[i], wantPrimes[i])
		}
	}
	// Mutating returned slice must not affect subsequent calls.
	primes[0] = 999
	if DefaultDeepPrimeTowerPrimes()[0] != 11 {
		t.Fatal("DefaultDeepPrimeTowerPrimes returned shared backing slice")
	}

	// Verify 20-prime Erdős–Straus tower exact math (without running Lean).
	esRep, err := SynthesizeErdosStrausPrimeTower(context.Background(), PrimeTowerOptions{
		OutDir:     t.TempDir(),
		Primes:     DefaultDeepPrimeTowerPrimes(),
		VerifyLean: false,
	})
	if err != nil {
		t.Fatalf("SynthesizeErdosStrausPrimeTower(20 primes) failed: %v", err)
	}
	wantMod := big.NewInt(840)
	for _, p := range wantPrimes {
		wantMod.Mul(wantMod, big.NewInt(int64(p)))
	}
	if esRep.TotalModulusStr != wantMod.String() {
		t.Fatalf("TotalModulusStr = %s, want %s", esRep.TotalModulusStr, wantMod.String())
	}
	if len(esRep.TotalModulusStr) != 41 {
		t.Fatalf("expected 41-digit exact modulus, got %d digits (%s)", len(esRep.TotalModulusStr), esRep.TotalModulusStr)
	}
	if math.Abs(esRep.Density*100.0-99.901668) > 1e-4 {
		t.Fatalf("Density = %.6f%%, want ~99.901668%%", esRep.Density*100.0)
	}
	if math.Abs(esRep.HardReductionVsMordellPct-86.2336) > 1e-3 {
		t.Fatalf("HardReductionVsMordellPct = %.4f%%, want ~86.2336%%", esRep.HardReductionVsMordellPct)
	}
	if esRep.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("ConjectureStatus = %q, want OPEN_UNSOLVED", esRep.ConjectureStatus)
	}

	// Verify Collatz bits=16 exact prefix-free covering math (without running Lean).
	prefixes, contracting, maxDepth, hardSample, err := lfComputeCollatzPrefixes(16)
	if err != nil {
		t.Fatalf("lfComputeCollatzPrefixes(16) failed: %v", err)
	}
	if len(prefixes) != 791 {
		t.Fatalf("len(prefixes) = %d, want 791", len(prefixes))
	}
	if contracting != 63422 {
		t.Fatalf("contracting = %d, want 63422", contracting)
	}
	if 65536-contracting != 2114 {
		t.Fatalf("hard classes = %d, want 2114", 65536-contracting)
	}
	if maxDepth != 16 {
		t.Fatalf("maxDepth = %d, want 16", maxDepth)
	}
	if len(hardSample) == 0 {
		t.Fatal("expected non-empty hardSample")
	}
	density16 := float64(contracting) / 65536.0
	if math.Abs(density16*100.0-96.7743) > 1e-3 {
		t.Fatalf("Collatz bits=16 density = %.4f%%, want ~96.7743%%", density16*100.0)
	}
	hardRed := ((1295.0/32768.0 - 2114.0/65536.0) / (1295.0 / 32768.0)) * 100.0
	if math.Abs(hardRed-18.3784) > 1e-3 {
		t.Fatalf("Collatz hard reduction vs bits=15 = %.4f%%, want ~18.3784%%", hardRed)
	}
}

func TestLoopFrontierCampaignLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean binary not found in PATH; skipping live Lean loop-frontier test")
	}

	subjectRoot := filepath.Join("..", "..")
	lakeDir := filepath.Join(subjectRoot, "substrate")
	outDir := t.TempDir()

	rep, err := RunClosedLoopFrontierCampaign(context.Background(), LoopFrontierOptions{
		SubjectRoot: subjectRoot,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		CollatzBits: 16,
		VerifyLean:  true,
	})
	if err != nil {
		t.Fatalf("RunClosedLoopFrontierCampaign failed: %v", err)
	}

	if !rep.AllSoundnessGatesPassed {
		t.Fatal("expected AllSoundnessGatesPassed == true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("expected OpenConjectureHonesty == true")
	}
	if !rep.GrowOriginalUntouched {
		t.Fatal("expected GrowOriginalUntouched == true")
	}
	if !rep.SubstrateSmokePassed {
		t.Fatal("expected SubstrateSmokePassed == true")
	}
	if !rep.GoldbachSubstrateVerified || !rep.TwinPrimeSubstrateVerified ||
		!rep.LegendreSubstrateVerified || !rep.SophieGermainSubstrateVerified {
		t.Fatalf("substrate frontier failure: goldbach=%v twin=%v legendre=%v sophie=%v",
			rep.GoldbachSubstrateVerified, rep.TwinPrimeSubstrateVerified,
			rep.LegendreSubstrateVerified, rep.SophieGermainSubstrateVerified)
	}

	wantConjectures := []string{
		"erdos_straus", "collatz", "beal", "odd_perfect",
		"brocard", "goldbach", "twin_primes", "legendre",
	}
	if len(rep.OpenConjectureStatuses) != len(wantConjectures) {
		t.Fatalf("len(OpenConjectureStatuses) = %d, want %d", len(rep.OpenConjectureStatuses), len(wantConjectures))
	}
	for _, k := range wantConjectures {
		if rep.OpenConjectureStatuses[k] != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", k, rep.OpenConjectureStatuses[k])
		}
	}

	if rep.ErdosStrausDeepTower == nil || rep.ErdosStrausDeepTower.Density <= 0.999 ||
		!rep.ErdosStrausDeepTower.LeanVerified || !rep.ErdosStrausDeepTower.SoundnessGatePassed {
		t.Fatalf("unexpected ErdosStrausDeepTower: %+v", rep.ErdosStrausDeepTower)
	}
	if rep.CollatzBits16 == nil || rep.CollatzBits16.ContractingCount != 63422 ||
		rep.CollatzBits16.Modulus != 65536 || rep.CollatzBits16.RemainingHardCount != 2114 ||
		!rep.CollatzBits16.LeanVerified || !rep.CollatzBits16.SoundnessGatePassed {
		t.Fatalf("unexpected CollatzBits16: %+v", rep.CollatzBits16)
	}
	if rep.CollatzPrefixCount != 791 {
		t.Fatalf("CollatzPrefixCount = %d, want 791", rep.CollatzPrefixCount)
	}
	wantColRed := ((1295.0/32768.0 - 2114.0/65536.0) / (1295.0 / 32768.0)) * 100.0
	if math.Abs(rep.CollatzHardReductionVsBits15Pct-wantColRed) > 1e-9 {
		t.Fatalf("CollatzHardReductionVsBits15Pct = %.6f, want %.6f", rep.CollatzHardReductionVsBits15Pct, wantColRed)
	}

	if len(rep.WallDiagnoses) < 2 {
		t.Fatalf("expected >= 2 WallDiagnoses, got %d", len(rep.WallDiagnoses))
	}
	if len(rep.ComputeDecisions) < 5 {
		t.Fatalf("expected >= 5 ComputeDecisions, got %d", len(rep.ComputeDecisions))
	}
	if len(rep.ExportedLoopFiles) != 5 {
		t.Fatalf("expected 5 ExportedLoopFiles, got %d (%v)", len(rep.ExportedLoopFiles), rep.ExportedLoopFiles)
	}
	for _, f := range rep.ExportedLoopFiles {
		if _, err := os.Stat(f); err != nil {
			t.Fatalf("missing exported loop file %q: %v", f, err)
		}
	}

	// Verify conjectures.json is strictly disjoint from library.jsonl.
	bundle, err := ImportNoetherLoopBundle(outDir)
	if err != nil {
		t.Fatalf("ImportNoetherLoopBundle failed: %v", err)
	}
	if len(bundle.Conjectures) == 0 || len(bundle.Library) == 0 || len(bundle.Strategies) == 0 || bundle.Plan == nil {
		t.Fatalf("incomplete Noether Loop bundle: conj=%d lib=%d strat=%d plan=%v",
			len(bundle.Conjectures), len(bundle.Library), len(bundle.Strategies), bundle.Plan != nil)
	}
	libNames := make(map[string]bool, len(bundle.Library))
	for _, rec := range bundle.Library {
		libNames[rec.Name] = true
	}
	for _, conj := range bundle.Conjectures {
		if libNames[conj.Name] {
			t.Fatalf("disjointness violated: %q appears in both conjectures.json and library.jsonl", conj.Name)
		}
	}

	// Verify dashboard, manifest SHA-256, and report markdown.
	if _, err := os.Stat(rep.GrowDashboardPath); err != nil {
		t.Fatalf("missing grow_dashboard.html: %v", err)
	}
	if len(rep.ManifestSHA256) != 64 {
		t.Fatalf("expected 64-char ManifestSHA256, got %q", rep.ManifestSHA256)
	}
	mfBytes, err := os.ReadFile(rep.ManifestPath)
	if err != nil {
		t.Fatalf("read manifest: %v", err)
	}
	var parsed LoopFrontierReport
	if err := json.Unmarshal(mfBytes, &parsed); err != nil {
		t.Fatalf("unmarshal manifest: %v", err)
	}
	if parsed.ManifestSHA256 != rep.ManifestSHA256 {
		t.Fatalf("manifest SHA mismatch: %q != %q", parsed.ManifestSHA256, rep.ManifestSHA256)
	}
	mdBytes, err := os.ReadFile(rep.ReportMDPath)
	if err != nil {
		t.Fatalf("read report md: %v", err)
	}
	if !strings.Contains(string(mdBytes), "OPEN_UNSOLVED") {
		t.Fatal("expected report markdown to contain OPEN_UNSOLVED")
	}
}
