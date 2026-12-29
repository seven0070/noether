package vade

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestRunLeanResearchCampaignTwoSessionsResumeAndSeal(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	ws := t.TempDir()
	cfg := LeanCampaignConfig{
		WorkspaceDir:        ws,
		Domains:             []string{"number_theory", "int"},
		CandidatesPerDomain: 2,
		MaxAttempts:         3,
		IncludePrelude:      true,
		SealBundle:          true,
		Batch: BatchConfig{
			Workers:          2,
			LeanBin:          leanBin,
			Decompose:        true,
			MaxContextLemmas: 16,
		},
	}

	// Session 1: fresh workspace -> loads Prelude (41), discovers & proves new theorems,
	// catches false traps, and seals verified theory bundle.
	rep1, err := RunLeanResearchCampaign(context.Background(), cfg, OfflineConjectureGenerator{}, OfflineTacticProposer{}, OfflinePatternDecomposer{}, nil)
	if err != nil {
		t.Fatalf("Session 1 failed: %v", err)
	}
	if rep1.SessionNumber != 1 {
		t.Fatalf("expected session 1, got %d", rep1.SessionNumber)
	}
	if rep1.LibrarySizeAfter <= rep1.LibrarySizeBefore {
		t.Fatalf("expected library growth in session 1 (%d -> %d)", rep1.LibrarySizeBefore, rep1.LibrarySizeAfter)
	}
	if !rep1.BundleVerified || rep1.BundleSHA256 == "" {
		t.Fatalf("expected verified bundle in session 1, got %+v", rep1)
	}

	// Session 2: resumes same workspace -> session_number increments, does NOT repeat
	// Session 1 theorems or refuted traps, and appends second line to journal.jsonl.
	rep2, err := RunLeanResearchCampaign(context.Background(), cfg, OfflineConjectureGenerator{}, OfflineTacticProposer{}, OfflinePatternDecomposer{}, nil)
	if err != nil {
		t.Fatalf("Session 2 failed: %v", err)
	}
	if rep2.SessionNumber != 2 {
		t.Fatalf("expected session 2, got %d", rep2.SessionNumber)
	}
	if rep2.LibrarySizeBefore != rep1.LibrarySizeAfter {
		t.Fatalf("expected session 2 to resume at library size %d, got %d", rep1.LibrarySizeAfter, rep2.LibrarySizeBefore)
	}
	if !rep2.BundleVerified {
		t.Fatalf("expected verified bundle in session 2")
	}

	journalRaw, err := os.ReadFile(filepath.Join(ws, "journal.jsonl"))
	if err != nil {
		t.Fatalf("read journal.jsonl: %v", err)
	}
	lines := strings.Split(strings.TrimSpace(string(journalRaw)), "\n")
	if len(lines) != 2 {
		t.Fatalf("expected 2 journal lines after 2 sessions, got %d", len(lines))
	}
}
