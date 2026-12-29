package vade

import (
	"os"
	"context"
	"os/exec"
	"strings"
	"testing"
)

func TestDeterministicChainBeamSearchExactPolyGate(t *testing.T) {
	rep, err := RunGatedBeamSearch(
		context.Background(),
		DeterministicChainProposer{},
		ExactPolyIdentityGate{},
		BeamSearchOptions{
			Goals:     DefaultChainGoals(),
			BeamWidth: 3,
		},
	)
	if err != nil {
		t.Fatalf("RunGatedBeamSearch: %v", err)
	}
	if rep.ProposerLabel != ProposerLabelNotAnLLM {
		t.Fatalf("expected NOT_AN_LLM label, got %q", rep.ProposerLabel)
	}
	if rep.Tried != 12 || rep.Kept != 4 || rep.Killed != 8 {
		t.Fatalf("unexpected stats: tried=%d kept=%d killed=%d", rep.Tried, rep.Kept, rep.Killed)
	}
	if rep.KillRate != 0.6667 {
		t.Fatalf("expected kill rate 0.6667, got %v", rep.KillRate)
	}
	if rep.ChainDepth != 4 {
		t.Fatalf("expected chain depth 4, got %d", rep.ChainDepth)
	}
	for _, rej := range rep.Rejected {
		if rej.Verdict.Witness == nil {
			t.Fatalf("expected witness for killed candidate %q, got reason=%q", rej.Candidate.Statement, rej.Verdict.Reason)
		}
	}
}

func TestExactPolyIdentityGateRejectsSorryAndFractions(t *testing.T) {
	gate := ExactPolyIdentityGate{}
	if v := gate.Verify(context.Background(), BeamCandidate{Statement: "forall n, n = n", Tactic: "sorry"}); v.Passed {
		t.Fatal("expected sorry candidate to fail")
	}
	if v := gate.Verify(context.Background(), BeamCandidate{Statement: "forall n, n / 2 + n / 2 = n", Tactic: "ring"}); !v.Passed {
		t.Fatalf("expected exact fraction identity to pass, got %+v", v)
	}
	if v := gate.Verify(context.Background(), BeamCandidate{Statement: "forall n, n / 2 + n / 2 = n + 1", Tactic: "ring"}); v.Passed || v.Witness == nil {
		t.Fatalf("expected false fraction identity to fail with witness, got %+v", v)
	}
	if v := gate.Verify(context.Background(), BeamCandidate{Statement: "forall n, (n + 1) ** 2 = n ^ 2 + 2*n + 1", Tactic: "ring"}); !v.Passed {
		t.Fatalf("expected ** and ^ mixed syntax to pass, got %+v", v)
	}
}

func TestOpenAICompatBeamProposerOfflineAndRedaction(t *testing.T) {
	secret := "sk-super-secret-do-not-leak"
	unconf := NewOpenAICompatBeamProposerFromEnv(map[string]string{}, nil)
	if _, err := unconf.Propose(context.Background(), "chain1", nil); err == nil {
		t.Fatal("expected unconfigured proposer to return error")
	}
	if unconf.Label() != ProposerLabelUntestedLive {
		t.Fatalf("expected UNTESTED_LIVE label, got %q", unconf.Label())
	}

	var gotAuth string
	prop := NewOpenAICompatBeamProposerFromEnv(map[string]string{
		"NOETHER_LLM_ENDPOINT": "https://api.example.invalid/v1",
		"NOETHER_LLM_MODEL":    "mock-model",
		"NOETHER_LLM_API_KEY":  secret,
	}, func(_ context.Context, _ string, _ []byte, headers map[string]string) ([]byte, error) {
		gotAuth = headers["Authorization"]
		return []byte(`{"choices":[{"message":{"content":"{\"statement\":\"forall n, (n + 1) ^ 2 = n ^ 2 + 2 * n + 1\",\"tactic\":\"ring\",\"score\":0.9}\n{\"statement\":\"forall n, n + 1 = n\",\"tactic\":\"simp\",\"score\":0.99}"}}]}`), nil
	})
	if strings.Contains(prop.String(), secret) || strings.Contains(prop.GoString(), secret) {
		t.Fatal("API key leaked in String()/GoString()")
	}
	cands, err := prop.Propose(context.Background(), "chain1", nil)
	if err != nil {
		t.Fatalf("Propose: %v", err)
	}
	if gotAuth != "Bearer "+secret {
		t.Fatalf("expected Bearer auth header, got %q", gotAuth)
	}
	if len(cands) != 2 || cands[0].ProposerLabel != ProposerLabelUntestedLive {
		t.Fatalf("unexpected candidates: %+v", cands)
	}
}

func TestBeamSearchLiveLeanKernelGate(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 beam gate test")
	}
	home := t.TempDir()
	rep, err := RunGatedBeamSearch(
		context.Background(),
		DeterministicChainProposer{},
		LeanKernelBeamGate{Home: home, LeanBin: leanBin},
		BeamSearchOptions{
			Goals:     []string{"chain1", "chain2"},
			BeamWidth: 2,
		},
	)
	if err != nil {
		t.Fatalf("RunGatedBeamSearch live Lean: %v", err)
	}
	if rep.Tried != 6 || rep.Kept != 2 || rep.Killed != 4 || rep.ChainDepth != 2 {
		t.Fatalf("unexpected live Lean beam stats: tried=%d kept=%d killed=%d depth=%d",
			rep.Tried, rep.Kept, rep.Killed, rep.ChainDepth)
	}
}
