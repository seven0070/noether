package vade

import (
	"bufio"
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func rpFindLeanBinForTest(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	if env := strings.TrimSpace(os.Getenv("NOETHER_LEAN_BIN")); env != "" {
		if _, err := os.Stat(env); err == nil {
			return env
		}
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p
	}
	home, err := os.UserHomeDir()
	if err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if _, statErr := os.Stat(cand); statErr == nil {
			return cand
		}
	}
	t.Skip("lean binary not installed; skipping live Lean 4 research pilot test")
	return ""
}

func rpFindSubstrateDirForTest(t *testing.T) string {
	t.Helper()
	candidates := []string{
		filepath.Join("..", "..", "substrate"),
		"substrate",
	}
	for _, c := range candidates {
		if st, err := os.Stat(c); err == nil && st.IsDir() {
			abs, err := filepath.Abs(c)
			if err == nil {
				return abs
			}
			return c
		}
	}
	t.Fatalf("could not locate pinned substrate directory")
	return ""
}

func TestResearchPilotDefaultFixtureStructure(t *testing.T) {
	train, heldOut, concepts := DefaultResearchPilotFixture()
	if len(train) != 6 {
		t.Fatalf("len(train) = %d, want 6", len(train))
	}
	if len(heldOut) != 6 {
		t.Fatalf("len(heldOut) = %d, want 6", len(heldOut))
	}
	if len(concepts) != 4 {
		t.Fatalf("len(concepts) = %d, want 4", len(concepts))
	}
	falseTraps := 0
	for _, g := range heldOut {
		if !g.IsHeldOut {
			t.Fatalf("heldOut goal %q has IsHeldOut=false", g.Name)
		}
		if g.IsFalseTrap {
			falseTraps++
		}
	}
	if falseTraps != 1 {
		t.Fatalf("heldOut falseTraps = %d, want 1", falseTraps)
	}

	split, err := BuildLeakageResistantDataset(rpToExpertGoals(train), rpToExpertGoals(heldOut))
	if err != nil {
		t.Fatalf("BuildLeakageResistantDataset failed: %v", err)
	}
	if !split.Audit.Passed {
		t.Fatalf("expected leakage audit pass, leak details: %s", split.Audit.LeakDetails)
	}
}

func TestResearchPilotEndToEndLiveLean(t *testing.T) {
	leanBin := rpFindLeanBinForTest(t)
	lakeDir := rpFindSubstrateDirForTest(t)
	outDir := t.TempDir()

	// Mock Blood Compute server that deliberately attempts to return PruningCertified
	// to verify the engine unconditionally enforces PruningHeuristic.
	bloodServer := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		switch {
		case r.Method == http.MethodPost && strings.Contains(r.URL.Path, "/commands"):
			_ = json.NewEncoder(w).Encode(map[string]any{
				"command_id":    "cmd-pilot-1",
				"status":        "completed",
				"pruning_class": PruningCertified,
			})
		default:
			_ = json.NewEncoder(w).Encode(map[string]any{
				"command_id":    "cmd-pilot-1",
				"status":        "completed",
				"pruning_class": PruningCertified,
			})
		}
	}))
	defer bloodServer.Close()

	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()

	rep, err := RunResearchPilot(ctx, ResearchPilotOptions{
		OutDir:         outDir,
		LeanBin:        leanBin,
		LakeDir:        lakeDir,
		Workers:        3,
		Generations:    2,
		MaxCalls:       2,
		MaxNodes:       8,
		LeaseMs:        150,
		MaxRetries:     3,
		Seed:           42,
		SimulateFaults: true,
		BloodURL:       bloodServer.URL,
		BloodRoom:      "pilot-room",
		BloodKey:       "pilot-key",
	})
	if err != nil {
		t.Fatalf("RunResearchPilot failed: %v", err)
	}

	if rep.ToolchainID == "" {
		t.Fatalf("expected non-empty ToolchainID")
	}
	if !rep.SubstrateSmokePassed {
		t.Fatalf("expected SubstrateSmokePassed=true, got false")
	}
	if rep.SubstrateManifestHash == "" || rep.SubstrateDeclCount < 40 {
		t.Fatalf("unexpected substrate manifest: hash=%q decls=%d", rep.SubstrateManifestHash, rep.SubstrateDeclCount)
	}
	if rep.EqualComputeMaxCalls != 2 {
		t.Fatalf("EqualComputeMaxCalls = %d, want 2", rep.EqualComputeMaxCalls)
	}
	if rep.HeldOutTotal != 6 {
		t.Fatalf("HeldOutTotal = %d, want 6", rep.HeldOutTotal)
	}
	if rep.HeldOutScaledSolved != 6 {
		t.Fatalf("HeldOutScaledSolved = %d, want 6 (5 PROVED + 1 REFUTED)", rep.HeldOutScaledSolved)
	}
	if rep.ScaledGen.SolvedCount != 5 || rep.ScaledGen.RefutedCount != 1 {
		t.Fatalf("ScaledGen proved=%d refuted=%d, want 5 proved + 1 refuted",
			rep.ScaledGen.SolvedCount, rep.ScaledGen.RefutedCount)
	}
	if rep.GeneralizationLift <= 0 {
		t.Fatalf("GeneralizationLift = %d, want > 0 (baseline=%d scaled=%d)",
			rep.GeneralizationLift, rep.HeldOutBaselineSolved, rep.HeldOutScaledSolved)
	}
	if rep.LeanCallsSaved <= 0 {
		t.Fatalf("LeanCallsSaved = %d, want > 0", rep.LeanCallsSaved)
	}
	if rep.ThroughputGainRatio <= 1.0 {
		t.Fatalf("ThroughputGainRatio = %.4f, want > 1.0 (baseline=%.4f scaled=%.4f)",
			rep.ThroughputGainRatio, rep.BaselineGen.VerifiedThroughputPerSec, rep.ScaledGen.VerifiedThroughputPerSec)
	}
	if rep.PromotedCompressedLemmas < 1 {
		t.Fatalf("PromotedCompressedLemmas = %d, want >= 1", rep.PromotedCompressedLemmas)
	}
	if len(rep.PromotedConcepts) < 2 {
		t.Fatalf("PromotedConcepts = %v, want >= 2 promoted concepts", rep.PromotedConcepts)
	}
	if !rep.RejectedConceptZeroState {
		t.Fatalf("RejectedConceptZeroState = false, want true")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatalf("AllSoundnessGatesPassed = false, want true")
	}
	if !rep.QueueChainValid {
		t.Fatalf("QueueChainValid = false, want true")
	}
	if rep.IndependentKernelAudits < 12 {
		t.Fatalf("IndependentKernelAudits = %d, want >= 12", rep.IndependentKernelAudits)
	}
	if !rep.OpenConjectureHonesty {
		t.Fatalf("OpenConjectureHonesty = false, want true")
	}
	for _, k := range []string{"collatz", "erdos_straus", "goldbach", "legendre"} {
		if got := rep.OpenConjectureStatuses[k]; got != FrontierStatusOpenUnsolved {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want %q", k, got, FrontierStatusOpenUnsolved)
		}
	}
	if rep.BloodPruningClass != PruningHeuristic {
		t.Fatalf("BloodPruningClass = %q, want %q", rep.BloodPruningClass, PruningHeuristic)
	}
	if rep.BloodHeuristicScreens < 1 {
		t.Fatalf("BloodHeuristicScreens = %d, want >= 1", rep.BloodHeuristicScreens)
	}

	// Verify fault injection occurred in Gen 1.
	if len(rep.GenerationHistory) < 2 {
		t.Fatalf("GenerationHistory len = %d, want >= 2", len(rep.GenerationHistory))
	}
	gen1 := rep.GenerationHistory[1]
	if gen1.ReclaimedLeases < 1 {
		t.Fatalf("Gen1 ReclaimedLeases = %d, want >= 1", gen1.ReclaimedLeases)
	}
	if gen1.DuplicateDeliveriesIgnored < 1 {
		t.Fatalf("Gen1 DuplicateDeliveriesIgnored = %d, want >= 1", gen1.DuplicateDeliveriesIgnored)
	}

	// Verify binary kernel-reward RLVR JSONL file on disk.
	if rep.RLVRTrajectoryCount <= 0 || rep.RLVRPositiveRewards <= 0 {
		t.Fatalf("RLVR counts invalid: total=%d positive=%d", rep.RLVRTrajectoryCount, rep.RLVRPositiveRewards)
	}
	f, err := os.Open(rep.RLVRTrajectoryPath)
	if err != nil {
		t.Fatalf("open RLVR file %q: %v", rep.RLVRTrajectoryPath, err)
	}
	defer f.Close()

	scanner := bufio.NewScanner(f)
	rows := 0
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		var row rpRLVRRow
		if err := json.Unmarshal([]byte(line), &row); err != nil {
			t.Fatalf("unmarshal RLVR row: %v", err)
		}
		rows++
		if row.Reward != 0.0 && row.Reward != 1.0 {
			t.Fatalf("non-binary RLVR reward %.4f on goal %s verdict %s", row.Reward, row.GoalName, row.Verdict)
		}
		if row.Reward == 1.0 && (row.Verdict != "PROVED" || !row.SoundnessGate) {
			t.Fatalf("RLVR reward=1.0 without 6/6 soundness-gated PROVED: %+v", row)
		}
		if row.Verdict != "PROVED" && row.Reward != 0.0 {
			t.Fatalf("non-PROVED verdict %q must have binary reward 0.0, got %.4f", row.Verdict, row.Reward)
		}
	}
	if err := scanner.Err(); err != nil {
		t.Fatalf("scan RLVR file: %v", err)
	}
	if rows != rep.RLVRTrajectoryCount {
		t.Fatalf("RLVR file row count = %d, report says %d", rows, rep.RLVRTrajectoryCount)
	}

	// Verify manifest JSON & Markdown report exist on disk.
	if _, err := os.Stat(rep.ManifestPath); err != nil {
		t.Fatalf("expected pilot_manifest.json: %v", err)
	}
	if _, err := os.Stat(rep.ReportMDPath); err != nil {
		t.Fatalf("expected pilot_report.md: %v", err)
	}
}
