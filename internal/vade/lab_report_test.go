package vade

import (
	"os"
	"context"
	"os/exec"
	"strings"
	"testing"
)

func TestInspectResearchWorkspaceAndRenderMarkdown(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	ws := t.TempDir()
	_, err = RunLeanResearchCampaign(context.Background(), LeanCampaignConfig{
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
	}, OfflineConjectureGenerator{}, OfflineTacticProposer{}, OfflinePatternDecomposer{}, nil)
	if err != nil {
		t.Fatalf("RunLeanResearchCampaign failed: %v", err)
	}

	sum, err := InspectResearchWorkspace(ws)
	if err != nil {
		t.Fatalf("InspectResearchWorkspace failed: %v", err)
	}
	if sum.SessionsCompleted != 1 {
		t.Fatalf("expected 1 session completed, got %d", sum.SessionsCompleted)
	}
	if sum.PreludeTheorems < 41 || sum.DiscoveredTheorems < 2 {
		t.Fatalf("expected >=41 prelude and >=2 discovered theorems, got prelude=%d discovered=%d",
			sum.PreludeTheorems, sum.DiscoveredTheorems)
	}
	if sum.BundleSHA256 == "" || len(sum.Journal) != 1 {
		t.Fatalf("expected non-empty bundle SHA256 and 1 journal entry, got sha=%q journal=%d",
			sum.BundleSHA256, len(sum.Journal))
	}

	md := RenderResearchReportMarkdown(sum)
	for _, want := range []string{
		"# Noether Research Lab Report",
		"## Coverage by Domain",
		"## Session Journal",
		"## Newly Discovered Verified Theorems",
		"noether vade lean-verify-bundle",
	} {
		if !strings.Contains(md, want) {
			t.Fatalf("rendered markdown missing %q:\n%s", want, md)
		}
	}
}
