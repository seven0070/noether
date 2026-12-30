package vade

import (
	"context"
	"os"
	"os/exec"
	"strings"
	"testing"
)

func TestLeanGoalParsingAndPurityOffline(t *testing.T) {
	// Reject forbidden tokens and untrusted imports fail-closed.
	if _, err := EvaluateLeanGoalStep(context.Background(), LeanGoalRequest{
		Statement: "False",
		Tactics:   []string{"sorry"},
	}); err == nil {
		t.Fatal("expected sorry tactic to be rejected")
	}
	if _, err := EvaluateLeanGoalStep(context.Background(), LeanGoalRequest{
		Statement: "True",
		Tactics:   []string{"trivial"},
		Imports:   []string{"Mathlib.Init"},
	}); err == nil {
		t.Fatal("expected untrusted Mathlib import to be rejected")
	}

	sample := `GoalProbe.lean:1:38: error: unsolved goals
case left
n : Nat
⊢ n + 0 = n

case right
⊢ 0 = 0
`
	goals := parseLeanUnsolvedGoals(sample)
	if len(goals) != 2 || !strings.Contains(goals[0], "n + 0 = n") || !strings.Contains(goals[1], "0 = 0") {
		t.Fatalf("unexpected parsed goals: %#v", goals)
	}
}

func TestLeanGoalLiveLeanTacticSteps(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 lean-goal test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 lean-goal test")
	}

	// (a) Single tactic leaving one remaining goal.
	r1, err := EvaluateLeanGoalStep(context.Background(), LeanGoalRequest{
		Statement: "∀ n : Nat, n + 0 = n",
		Tactics:   []string{"intro n"},
		LeanBin:   leanBin,
	})
	if err != nil || !r1.OK || r1.Solved || len(r1.RemainingGoals) != 1 || !strings.Contains(r1.RemainingGoals[0], "n + 0 = n") {
		t.Fatalf("expected 1 remaining goal containing 'n + 0 = n', err=%v res=%+v", err, r1)
	}

	// (b) Multi-tactic sequence solving the goal completely.
	r2, err := EvaluateLeanGoalStep(context.Background(), LeanGoalRequest{
		Statement: "∀ n : Nat, n + 0 = n",
		Tactics:   []string{"intro n", "exact Nat.add_zero n"},
		LeanBin:   leanBin,
	})
	if err != nil || !r2.OK || !r2.Solved || len(r2.RemainingGoals) != 0 {
		t.Fatalf("expected Solved=true with 0 remaining goals, err=%v res=%+v", err, r2)
	}

	// (c) Invalid tactic returns OK=false and compiler errors.
	r3, err := EvaluateLeanGoalStep(context.Background(), LeanGoalRequest{
		Statement: "∀ n : Nat, n + 0 = n",
		Tactics:   []string{"exact 42"},
		LeanBin:   leanBin,
	})
	if err != nil || r3.OK || r3.Solved || r3.CompilerErrors == "" {
		t.Fatalf("expected OK=false with compiler errors, err=%v res=%+v", err, r3)
	}
}
