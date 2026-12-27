package vade

import (
	"bufio"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

func TestANDORSearchProvedWithSoundnessGateAndRLVR(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	rlvrPath := filepath.Join(outDir, "rlvr_export.jsonl")

	conj := LeanConjecture{
		Name:      "ao_comm_add",
		Statement: "∀ a b : Nat, a + b = b + a",
		Domain:    "algebra",
	}
	lib := NewLemmaLibrary()

	res, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		lib,
		OfflineTacticProposer{},
		OfflinePatternDecomposer{},
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:        2,
			MaxNodes:       12,
			MaxLeanCalls:   12,
			MaxWallTime:    60 * time.Second,
			Seed:           42,
			ExportRLVRPath: rlvrPath,
		},
	)
	if err != nil {
		t.Fatalf("RunParallelBestFirstSearch: %v", err)
	}
	if res.Outcome == nil || res.Outcome.EpistemicStatus != "PROVED" || !res.Outcome.VerifiedByLean {
		t.Fatalf("expected PROVED+VerifiedByLean, got outcome=%+v", res.Outcome)
	}
	if !res.SoundnessGate.Passed ||
		!res.SoundnessGate.KernelVerified ||
		!res.SoundnessGate.AntiCheatClean ||
		!res.SoundnessGate.AxiomsAudited ||
		!res.SoundnessGate.ToolchainPinned ||
		!res.SoundnessGate.StandaloneRebuild ||
		!res.SoundnessGate.TrajectoryLogged {
		t.Fatalf("expected 6/6 soundness gate pass, got %+v", res.SoundnessGate)
	}
	if !res.TrajectoryValid {
		t.Fatalf("expected valid hash-chained trajectory")
	}
	entries, valid, err := LoadTrajectoryEntries(res.TrajectoryFile)
	if err != nil || !valid || len(entries) < 3 {
		t.Fatalf("LoadTrajectoryEntries failed: len=%d valid=%v err=%v", len(entries), valid, err)
	}
	if res.RLVRExportedRows <= 0 {
		t.Fatalf("expected RLVRExportedRows > 0, got %d", res.RLVRExportedRows)
	}
	f, err := os.Open(rlvrPath)
	if err != nil {
		t.Fatalf("open rlvr export: %v", err)
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	provedRows := 0
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var row RLVRTrajectoryRow
		if err := json.Unmarshal([]byte(line), &row); err != nil {
			t.Fatalf("unmarshal rlvr row: %v", err)
		}
		if row.Verdict == "PROVED" && row.Reward == 1.0 {
			provedRows++
		}
	}
	if provedRows == 0 {
		t.Fatalf("expected at least 1 PROVED RLVR row with reward 1.0")
	}
}

type aoCountingFailProposer struct {
	calls atomic.Int64
}

func (p *aoCountingFailProposer) Propose(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
	p.calls.Add(1)
	return "omega", nil
}

func TestANDORSearchCertifiedPruning(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	proposer := &aoCountingFailProposer{}

	conj := LeanConjecture{
		Name:      "ao_false_succ_eq",
		Statement: "∀ n : Nat, n + 1 = n",
		Domain:    "algebra",
	}

	res, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		NewLemmaLibrary(),
		proposer,
		nil,
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:      2,
			MaxNodes:     8,
			MaxLeanCalls: 8,
			MaxWallTime:  45 * time.Second,
			Seed:         7,
		},
	)
	if err != nil {
		t.Fatalf("RunParallelBestFirstSearch: %v", err)
	}
	if res.Outcome == nil || res.Outcome.EpistemicStatus != "REFUTED" || !res.Outcome.VerifiedByLean {
		t.Fatalf("expected REFUTED+VerifiedByLean, got %+v", res.Outcome)
	}
	if res.CertifiedPrunes != 1 {
		t.Fatalf("expected CertifiedPrunes == 1, got %d", res.CertifiedPrunes)
	}
	if proposer.calls.Load() != 0 {
		t.Fatalf("expected 0 proposer calls on certified refutation, got %d", proposer.calls.Load())
	}
	if !res.TrajectoryValid {
		t.Fatalf("expected valid trajectory hash chain")
	}

	entries, valid, err := LoadTrajectoryEntries(res.TrajectoryFile)
	if err != nil || !valid {
		t.Fatalf("LoadTrajectoryEntries: valid=%v err=%v", valid, err)
	}
	foundCert := false
	for _, e := range entries {
		if e.RecordType == TrajRecordCertifiedRefutation && e.PruningClass == PruningCertified && e.VerifiedByLean {
			foundCert = true
			break
		}
	}
	if !foundCert {
		t.Fatalf("expected certified_refutation entry with pruning_class=%q in trajectory", PruningCertified)
	}
}

// aoHeuristicTestProposer fails on branch 0 attempts 1 & 2 (triggering repeat-error /
// anti-cheat heuristic priority penalties), fails on hint branches, and succeeds ONLY
// on branch 0 attempt 3 (the heuristically deprioritized node).
type aoHeuristicTestProposer struct {
	mu          sync.Mutex
	solvedAtAtt int
}

func (p *aoHeuristicTestProposer) Propose(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, prevErr string) (string, error) {
	// Hint branches carry "Strategy angle" in prevErr: always fail with a bogus tactic.
	if strings.Contains(prevErr, "Strategy angle") {
		return "exact Nat.zero_ne_one rfl", nil
	}
	// Branch 0:
	// Attempt 1 & 2 return an anti-cheat rejected or repeat failing tactic to trigger HeuristicPenalties.
	// Attempt 3 returns the real proof, proving that the penalized branch was NEVER discarded!
	if attempt == 1 {
		return "sorry", nil // triggers anti-cheat heuristic penalty -> priority lowered, NOT dropped
	}
	if attempt == 2 {
		return "exact Nat.zero_ne_one rfl", nil
	}
	p.mu.Lock()
	p.solvedAtAtt = attempt
	p.mu.Unlock()
	return "intro n\nomega", nil
}

func TestANDORSearchHeuristicPruningNeverDiscards(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	proposer := &aoHeuristicTestProposer{}

	conj := LeanConjecture{
		Name:        "ao_heuristic_never_drops",
		Statement:   "∀ n : Nat, n + 0 = n",
		Domain:      "algebra",
		MaxAttempts: 3,
	}

	res, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		NewLemmaLibrary(),
		proposer,
		nil,
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:          1, // deterministic priority-queue order
			MaxNodes:         16,
			MaxLeanCalls:     16,
			MaxWallTime:      60 * time.Second,
			Seed:             11,
			Hints:            []string{"hint_branch_alpha"},
			HeuristicPenalty: 0.40,
		},
	)
	if err != nil {
		t.Fatalf("RunParallelBestFirstSearch: %v", err)
	}
	if res.Outcome == nil || res.Outcome.EpistemicStatus != "PROVED" || !res.Outcome.VerifiedByLean {
		t.Fatalf("expected heuristically penalized branch to still be explored and PROVE theorem, got %+v", res.Outcome)
	}
	if res.HeuristicPenalties == 0 {
		t.Fatalf("expected HeuristicPenalties > 0, got 0")
	}
	if !res.SoundnessGate.Passed {
		t.Fatalf("expected SoundnessGate.Passed == true, got %+v", res.SoundnessGate)
	}

	entries, valid, err := LoadTrajectoryEntries(res.TrajectoryFile)
	if err != nil || !valid {
		t.Fatalf("LoadTrajectoryEntries: valid=%v err=%v", valid, err)
	}
	foundHeuristic := false
	for _, e := range entries {
		if e.RecordType == TrajRecordHeuristicRepriorit && e.PruningClass == PruningHeuristic {
			foundHeuristic = true
			break
		}
	}
	if !foundHeuristic {
		t.Fatalf("expected heuristic_reprioritize entry with pruning_class=%q", PruningHeuristic)
	}
}

type aoTwoStageProposer struct{}

func (aoTwoStageProposer) Propose(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if strings.Contains(prevErr, "Strategy angle") {
		return "exact Nat.zero_ne_one rfl", nil
	}
	if attempt == 1 {
		return "exact Nat.zero_ne_one rfl", nil
	}
	return "intro n\nomega", nil
}

func TestANDORSearchCacheAndInterruptResume(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()

	conj := LeanConjecture{
		Name:        "ao_resume_cache_thm",
		Statement:   "∀ n : Nat, n + 1 = 1 + n",
		Domain:      "algebra",
		MaxAttempts: 3,
	}

	// Run 1: Tight budget (MaxLeanCalls = 1) stops after 1 failed Lean call, writing trajectories.jsonl.
	res1, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		NewLemmaLibrary(),
		aoTwoStageProposer{},
		nil,
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:      1,
			MaxNodes:     8,
			MaxLeanCalls: 1,
			MaxWallTime:  45 * time.Second,
			Seed:         5,
			Hints:        []string{"unused_hint"},
		},
	)
	if err != nil {
		t.Fatalf("Run 1 failed: %v", err)
	}
	if res1.Outcome == nil || res1.Outcome.EpistemicStatus != "UNKNOWN" {
		t.Fatalf("Run 1 expected UNKNOWN under tight budget, got %+v", res1.Outcome)
	}
	if res1.LeanCalls != 1 {
		t.Fatalf("Run 1 expected LeanCalls == 1, got %d", res1.LeanCalls)
	}

	// Run 2: Resume with larger budget — must reload ResumedEntries > 0, hit CacheHits > 0 on attempt 1, and PROVE on attempt 2.
	res2, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		NewLemmaLibrary(),
		aoTwoStageProposer{},
		nil,
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:      1,
			MaxNodes:     12,
			MaxLeanCalls: 6,
			MaxWallTime:  45 * time.Second,
			Seed:         5,
			Hints:        []string{"unused_hint"},
			Resume:       true,
		},
	)
	if err != nil {
		t.Fatalf("Run 2 failed: %v", err)
	}
	if res2.ResumedEntries == 0 {
		t.Fatalf("Run 2 expected ResumedEntries > 0, got 0")
	}
	if res2.CacheHits == 0 {
		t.Fatalf("Run 2 expected CacheHits > 0 from warmed cache, got 0")
	}
	if res2.Outcome == nil || res2.Outcome.EpistemicStatus != "PROVED" || !res2.Outcome.VerifiedByLean {
		t.Fatalf("Run 2 expected PROVED, got %+v", res2.Outcome)
	}
	if !res2.SoundnessGate.Passed {
		t.Fatalf("Run 2 expected SoundnessGate.Passed == true, got %+v", res2.SoundnessGate)
	}

	// Run 3: Resume after completion — must return PROVED with CacheHits > 0 and LeanCalls == 0.
	res3, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		NewLemmaLibrary(),
		aoTwoStageProposer{},
		nil,
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:      1,
			MaxNodes:     4,
			MaxLeanCalls: 4,
			MaxWallTime:  30 * time.Second,
			Seed:         5,
			Resume:       true,
		},
	)
	if err != nil {
		t.Fatalf("Run 3 failed: %v", err)
	}
	if res3.ResumedEntries == 0 || res3.CacheHits == 0 {
		t.Fatalf("Run 3 expected ResumedEntries > 0 and CacheHits > 0, got resumed=%d cacheHits=%d", res3.ResumedEntries, res3.CacheHits)
	}
	if res3.LeanCalls != 0 {
		t.Fatalf("Run 3 expected 0 redundant LeanCalls on verified resume, got %d", res3.LeanCalls)
	}
	if res3.Outcome == nil || res3.Outcome.EpistemicStatus != "PROVED" || !res3.SoundnessGate.Passed {
		t.Fatalf("Run 3 expected PROVED + SoundnessGate pass, got outcome=%+v gate=%+v", res3.Outcome, res3.SoundnessGate)
	}
	if _, err := os.Stat(res3.Outcome.LeanPath); err != nil {
		t.Fatalf("Run 3 lost standalone .lean artifact %q: %v", res3.Outcome.LeanPath, err)
	}
}

type aoDecompTestProposer struct{}

func (aoDecompTestProposer) Propose(_ context.Context, conj LeanConjecture, prior []VerifiedLemma, _ int, _ string) (string, error) {
	// Sub-lemmas are proved directly.
	if conj.Name == "ao_and_parent_left" || conj.Name == "ao_and_parent_right" {
		return "intro n\nomega", nil
	}
	// Parent goal only succeeds once both sub-lemmas are present in prior!
	hasLeft, hasRight := false, false
	for _, l := range prior {
		if l.Name == "ao_and_parent_left" {
			hasLeft = true
		}
		if l.Name == "ao_and_parent_right" {
			hasRight = true
		}
	}
	if hasLeft && hasRight {
		return "intro n\nexact ⟨ao_and_parent_left n, ao_and_parent_right n⟩", nil
	}
	return "exact Nat.zero_ne_one rfl", nil
}

type aoDecompTestDecomposer struct{}

func (aoDecompTestDecomposer) Decompose(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ string) ([]LeanConjecture, error) {
	return []LeanConjecture{
		{Name: conj.Name + "_left", Statement: "∀ n : Nat, n + 0 = n", Domain: conj.Domain},
		{Name: conj.Name + "_right", Statement: "∀ n : Nat, 0 + n = n", Domain: conj.Domain},
	}, nil
}

func TestANDORSearchANDNodeDecomposition(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	lib := NewLemmaLibrary()

	conj := LeanConjecture{
		Name:        "ao_and_parent",
		Statement:   "∀ n : Nat, n + 0 = n ∧ 0 + n = n",
		Domain:      "algebra",
		MaxAttempts: 1,
	}

	res, err := RunParallelBestFirstSearch(
		context.Background(),
		conj,
		lib,
		aoDecompTestProposer{},
		aoDecompTestDecomposer{},
		leanBin,
		outDir,
		ANDORSearchOptions{
			Workers:      2,
			MaxNodes:     16,
			MaxLeanCalls: 16,
			MaxWallTime:  60 * time.Second,
			Seed:         99,
			Hints:        []string{"direct"},
		},
	)
	if err != nil {
		t.Fatalf("RunParallelBestFirstSearch: %v", err)
	}
	if res.Outcome == nil || res.Outcome.EpistemicStatus != "PROVED" || !res.Outcome.VerifiedByLean {
		t.Fatalf("expected PROVED via AND decomposition, got %+v", res.Outcome)
	}
	if res.ANDDecompositions != 1 {
		t.Fatalf("expected ANDDecompositions == 1, got %d", res.ANDDecompositions)
	}
	if !res.Outcome.Decomposed || len(res.Outcome.SubLemmas) != 2 {
		t.Fatalf("expected Decomposed=true with 2 SubLemmas, got decomposed=%v subs=%v", res.Outcome.Decomposed, res.Outcome.SubLemmas)
	}
	if !res.SoundnessGate.Passed {
		t.Fatalf("expected SoundnessGate.Passed == true, got %+v", res.SoundnessGate)
	}
	if !lib.Has("ao_and_parent_left") || !lib.Has("ao_and_parent_right") || !lib.Has("ao_and_parent") {
		t.Fatalf("expected library to contain both sub-lemmas and parent, got %v", lib.Names())
	}

	entries, valid, err := LoadTrajectoryEntries(res.TrajectoryFile)
	if err != nil || !valid {
		t.Fatalf("LoadTrajectoryEntries: valid=%v err=%v", valid, err)
	}
	foundAND := false
	for _, e := range entries {
		if e.RecordType == TrajRecordANDDecomposition && e.NodeKind == "AND" {
			foundAND = true
			break
		}
	}
	if !foundAND {
		t.Fatalf("expected and_decomposition entry in trajectory")
	}
}
