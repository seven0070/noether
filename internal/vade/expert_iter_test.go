package vade

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestExpertIterLeakageGuard(t *testing.T) {
	cleanTrain := []ExpertGoal{
		{
			Name:      "train_add_comm_const",
			Domain:    "arithmetic",
			FamilyKey: "nat_add_comm_const",
			Statement: "∀ n : Nat, n + 2 = 2 + n",
		},
		{
			Name:      "train_dist_mul",
			Domain:    "algebra",
			FamilyKey: "nat_dist_mul",
			Statement: "∀ a b : Nat, (a + b) * 3 = 3 * a + 3 * b",
		},
		{
			Name:      "train_ground_decide",
			Domain:    "finite",
			FamilyKey: "ground_mod",
			Statement: "17 % 5 = 2",
		},
	}
	cleanHeldOut := []ExpertGoal{
		{
			Name:      "held_linear_ineq",
			Domain:    "arithmetic",
			FamilyKey: "nat_linear_ineq",
			Statement: "∀ x y : Nat, x ≤ y → x + 4 ≤ y + 4",
		},
		{
			Name:      "held_int_square",
			Domain:    "algebra",
			FamilyKey: "int_square_id",
			Statement: "∀ a b : Int, (a + b) * (a - b) = a * a - b * b",
		},
	}

	split, err := BuildLeakageResistantDataset(cleanTrain, cleanHeldOut)
	if err != nil {
		t.Fatalf("clean split unexpectedly failed: %v", err)
	}
	if !split.Audit.Passed || !split.Audit.ZeroExactOverlap || !split.Audit.ZeroSkeletonOverlap {
		t.Fatalf("expected clean audit pass, got %+v", split.Audit)
	}
	if split.Audit.TrainCount != 3 || split.Audit.HeldOutCount != 2 {
		t.Fatalf("unexpected counts: %+v", split.Audit)
	}
	if split.Audit.TrainGroups != 3 || split.Audit.HeldOutGroups != 2 {
		t.Fatalf("unexpected group counts: %+v", split.Audit)
	}
	if len(split.Audit.SplitHash) != 64 {
		t.Fatalf("expected 64-char SHA-256 split hash, got %q", split.Audit.SplitHash)
	}

	// Verify skeleton equivalence of constant-and-binder-renamed near-duplicates.
	h1 := StatementSkeletonHash("∀ n : Nat, n + 2 = 2 + n")
	h2 := StatementSkeletonHash("∀ m : Nat, m + 5 = 5 + m")
	if h1 != h2 {
		t.Fatalf("expected identical skeleton hashes for binder/const variants: %s vs %s", h1, h2)
	}
	h3 := StatementSkeletonHash("∀ m : Nat, m * 5 = 5 * m")
	if h1 == h3 {
		t.Fatalf("expected distinct skeleton hashes for + vs *")
	}

	// Near-duplicate differing only in constants & variable names MUST be rejected as skeleton leakage.
	leakyHeldOut := []ExpertGoal{
		{
			Name:      "held_leaky_variant",
			Domain:    "arithmetic",
			FamilyKey: "different_family_label",
			Statement: "∀ m : Nat, m + 5 = 5 + m",
		},
	}
	leakySplit, err := BuildLeakageResistantDataset(cleanTrain, leakyHeldOut)
	if err == nil {
		t.Fatalf("expected skeleton leakage error, got nil (audit=%+v)", leakySplit.Audit)
	}
	if leakySplit.Audit.Passed || leakySplit.Audit.ZeroSkeletonOverlap {
		t.Fatalf("expected ZeroSkeletonOverlap=false and Passed=false, got %+v", leakySplit.Audit)
	}
	if !leakySplit.Audit.ZeroExactOverlap {
		t.Fatalf("expected ZeroExactOverlap=true for renamed variant, got %+v", leakySplit.Audit)
	}

	// Exact overlap MUST be rejected.
	exactLeaky := []ExpertGoal{
		{
			Name:      "held_exact_dup",
			Domain:    "arithmetic",
			Statement: "∀   n : Nat,   n + 2 = 2 + n",
		},
	}
	exactSplit, err := BuildLeakageResistantDataset(cleanTrain, exactLeaky)
	if err == nil {
		t.Fatalf("expected exact leakage error, got nil")
	}
	if exactSplit.Audit.ZeroExactOverlap || exactSplit.Audit.Passed {
		t.Fatalf("expected ZeroExactOverlap=false and Passed=false, got %+v", exactSplit.Audit)
	}

	// Shared non-empty FamilyKey MUST be rejected even with distinct statements.
	famLeaky := []ExpertGoal{
		{
			Name:      "held_same_family",
			Domain:    "arithmetic",
			FamilyKey: "nat_add_comm_const",
			Statement: "∀ a b c : Nat, a + b + c = c + b + a",
		},
	}
	famSplit, err := BuildLeakageResistantDataset(cleanTrain, famLeaky)
	if err == nil {
		t.Fatalf("expected family_key leakage error, got nil")
	}
	if famSplit.Audit.Passed || famSplit.Audit.ZeroSkeletonOverlap {
		t.Fatalf("expected family_key leakage to fail audit, got %+v", famSplit.Audit)
	}
}

func TestExpertIterPolicyAndValueModel(t *testing.T) {
	// Verify canonical tactic classification.
	if got := ClassifyTacticStrategy("intro a b; omega"); got != "omega_linear" {
		t.Fatalf("ClassifyTacticStrategy(omega) = %q", got)
	}
	if got := ClassifyTacticStrategy("intro a b; simp [Nat.add_mul, Nat.mul_add]; omega"); got != "simp_mul_add" {
		t.Fatalf("ClassifyTacticStrategy(simp) = %q", got)
	}
	if got := ClassifyTacticStrategy("intro a b; grind"); got != "grind_ring" {
		t.Fatalf("ClassifyTacticStrategy(grind) = %q", got)
	}
	if got := ClassifyTacticStrategy("decide"); got != "decide_finite" {
		t.Fatalf("ClassifyTacticStrategy(decide) = %q", got)
	}
	if got := ClassifyTacticStrategy("intro n; induction n with | zero => simp | succ k ih => omega"); got != "nat_induction" {
		t.Fatalf("ClassifyTacticStrategy(induction) = %q", got)
	}

	examples := []ExpertTrajectoryExample{
		// Verified omega_linear examples
		{GoalName: "lin1", Domain: "arith", Statement: "∀ n : Nat, n + 3 ≤ n + 7", StrategyAngle: "omega_linear", ProofBody: "intro n; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "lin2", Domain: "arith", Statement: "∀ a b : Nat, a ≤ b → a + 2 ≤ b + 5", StrategyAngle: "omega_linear", ProofBody: "intros; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "lin3", Domain: "arith", Statement: "∀ x y : Nat, x + y + 1 = 1 + y + x", StrategyAngle: "omega_linear", ProofBody: "intro x y; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "lin4", Domain: "arith", Statement: "∀ n : Nat, (2 * n + 4) % 2 = 0", StrategyAngle: "omega_linear", ProofBody: "intro n; omega", Verified: true, Reward: 1.0, Depth: 1},
		// Failed mismatched attempts on linear statements
		{GoalName: "lin1_fail", Domain: "arith", Statement: "∀ n : Nat, n + 3 ≤ n + 7", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: false, Reward: 0.0, Depth: 1},
		{GoalName: "lin2_fail", Domain: "arith", Statement: "∀ a b : Nat, a ≤ b → a + 2 ≤ b + 5", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: false, Reward: 0.0, Depth: 1},

		// Verified decide_finite examples
		{GoalName: "dec1", Domain: "finite", Statement: "12 + 30 = 42", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "dec2", Domain: "finite", Statement: "100 % 7 = 2", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "dec3", Domain: "finite", Statement: "true && false = false", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "dec4", Domain: "finite", Statement: "9 * 9 = 81", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: true, Reward: 1.0, Depth: 1},
		// Failed mismatched attempts on ground statements
		{GoalName: "dec1_fail", Domain: "finite", Statement: "true && false = false", StrategyAngle: "omega_linear", ProofBody: "omega", Verified: false, Reward: 0.0, Depth: 1},
		{GoalName: "dec2_fail", Domain: "finite", Statement: "100 % 7 = 2", StrategyAngle: "nat_induction", ProofBody: "induction", Verified: false, Reward: 0.0, Depth: 1},

		// Verified simp_mul_add examples
		{GoalName: "simp1", Domain: "algebra", Statement: "∀ a b c : Nat, (a + b) * c = a * c + b * c", StrategyAngle: "simp_mul_add", ProofBody: "intro a b c; simp [Nat.add_mul]", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "simp2", Domain: "algebra", Statement: "∀ a b c : Nat, a * (b + c) = a * b + a * c", StrategyAngle: "simp_mul_add", ProofBody: "intro a b c; simp [Nat.mul_add]", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "simp3", Domain: "algebra", Statement: "∀ x y : Nat, (x + y) * (x + 1) = x * x + x + y * x + y", StrategyAngle: "simp_mul_add", ProofBody: "intro x y; simp [Nat.add_mul, Nat.mul_add]; omega", Verified: true, Reward: 1.0, Depth: 1},
		// Failed omega on nonlinear Nat mul/add
		{GoalName: "simp1_fail", Domain: "algebra", Statement: "∀ a b c : Nat, (a + b) * c = a * c + b * c", StrategyAngle: "omega_linear", ProofBody: "intro a b c; omega", Verified: false, Reward: 0.0, Depth: 1},
		{GoalName: "simp2_fail", Domain: "algebra", Statement: "∀ a b c : Nat, a * (b + c) = a * b + a * c", StrategyAngle: "omega_linear", ProofBody: "intro a b c; omega", Verified: false, Reward: 0.0, Depth: 1},

		// Verified grind_ring examples on Int nonlinear identities
		{GoalName: "gr1", Domain: "algebra", Statement: "∀ a b : Int, (a + b) * (a - b) = a * a - b * b", StrategyAngle: "grind_ring", ProofBody: "intro a b; grind", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "gr2", Domain: "algebra", Statement: "∀ a b : Int, (a - b) * (a - b) = a * a - 2 * a * b + b * b", StrategyAngle: "grind_ring", ProofBody: "intro a b; grind", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "gr3", Domain: "algebra", Statement: "∀ x y : Int, (x + y) * (x + y) - (x - y) * (x - y) = 4 * x * y", StrategyAngle: "grind_ring", ProofBody: "intro x y; grind", Verified: true, Reward: 1.0, Depth: 1},
		// Failed omega on Int nonlinear identities
		{GoalName: "gr1_fail", Domain: "algebra", Statement: "∀ a b : Int, (a + b) * (a - b) = a * a - b * b", StrategyAngle: "omega_linear", ProofBody: "intro a b; omega", Verified: false, Reward: 0.0, Depth: 1},
	}

	policy := TrainTacticPolicy(examples)
	if policy.TrainedSamples != 14 {
		t.Fatalf("expected 14 verified policy samples, got %d", policy.TrainedSamples)
	}

	// Unseen linear Nat statement -> omega_linear #1
	linRanked := policy.RankActions("∀ p q : Nat, p ≤ q → p + 10 ≤ q + 12", 3)
	if len(linRanked) == 0 || linRanked[0].StrategyAngle != "omega_linear" {
		t.Fatalf("expected omega_linear #1 for unseen linear Nat statement, got %+v", linRanked)
	}
	for _, a := range linRanked {
		if a.Confidence <= 0 || a.Confidence >= 1 {
			t.Fatalf("expected confidence in (0,1), got %v", a.Confidence)
		}
	}

	// Unseen closed ground statement -> decide_finite #1
	decRanked := policy.RankActions("25 % 4 = 1", 3)
	if len(decRanked) == 0 || decRanked[0].StrategyAngle != "decide_finite" {
		t.Fatalf("expected decide_finite #1 for unseen ground statement, got %+v", decRanked)
	}

	// Unseen Int nonlinear ring identity -> grind_ring #1
	intRanked := policy.RankActions("∀ u v : Int, (u + v) * (u + v) = u * u + 2 * u * v + v * v", 3)
	if len(intRanked) == 0 || intRanked[0].StrategyAngle != "grind_ring" {
		t.Fatalf("expected grind_ring #1 for unseen Int nonlinear statement, got %+v", intRanked)
	}

	// Value model training & discrimination
	val := TrainProofValueModel(examples)
	if val.TrainedSamples != len(examples) {
		t.Fatalf("expected %d value samples, got %d", len(examples), val.TrainedSamples)
	}

	pGoodLin := val.PredictSuccessProb("∀ p q : Nat, p ≤ q → p + 10 ≤ q + 12", "omega_linear", 1)
	pBadLin := val.PredictSuccessProb("∀ p q : Nat, p ≤ q → p + 10 ≤ q + 12", "decide_finite", 1)
	if pGoodLin <= 0 || pGoodLin >= 1 || pBadLin <= 0 || pBadLin >= 1 {
		t.Fatalf("probabilities must be in (0, 1): good=%v bad=%v", pGoodLin, pBadLin)
	}
	if pGoodLin <= pBadLin {
		t.Fatalf("expected higher value prob for omega_linear (%v) than decide_finite (%v) on linear Nat goal", pGoodLin, pBadLin)
	}

	pGoodMul := val.PredictSuccessProb("∀ m n k : Nat, (m + n) * k = m * k + n * k", "simp_mul_add", 1)
	pBadMul := val.PredictSuccessProb("∀ m n k : Nat, (m + n) * k = m * k + n * k", "omega_linear", 1)
	if pGoodMul <= pBadMul {
		t.Fatalf("expected higher value prob for simp_mul_add (%v) than omega_linear (%v) on nonlinear Nat mul/add goal", pGoodMul, pBadMul)
	}
}

func TestExpertIterCheckpointTamperDetection(t *testing.T) {
	dir := t.TempDir()
	cpPath := filepath.Join(dir, "gen1_checkpoint.json")

	policy := TrainTacticPolicy([]ExpertTrajectoryExample{
		{GoalName: "g1", Statement: "∀ n : Nat, n + 1 = 1 + n", StrategyAngle: "omega_linear", ProofBody: "intro n; omega", Verified: true, Reward: 1.0, Depth: 1},
	})
	value := TrainProofValueModel([]ExpertTrajectoryExample{
		{GoalName: "g1", Statement: "∀ n : Nat, n + 1 = 1 + n", StrategyAngle: "omega_linear", ProofBody: "intro n; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "g1f", Statement: "∀ n : Nat, n + 1 = 1 + n", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: false, Reward: 0.0, Depth: 1},
	})

	cp := &ExpertCheckpoint{
		Generation:        1,
		SplitHash:         StatementSkeletonHash("split_v1"),
		ToolchainID:       "lean-4.37.1",
		Policy:            policy,
		Value:             value,
		HeldOutSolved:     8,
		HeldOutTotal:      10,
		HeldOutLeanCalls:  11,
		HeldOutProofBytes: 420,
		CreatedAt:         "2026-12-27T15:00:00Z",
	}

	hash, err := SaveExpertCheckpoint(cpPath, cp)
	if err != nil {
		t.Fatalf("SaveExpertCheckpoint failed: %v", err)
	}
	if len(hash) != 64 || cp.CheckpointHash != hash {
		t.Fatalf("expected 64-char SHA-256 hash, got %q", hash)
	}

	loaded, err := LoadExpertCheckpoint(cpPath)
	if err != nil {
		t.Fatalf("LoadExpertCheckpoint failed: %v", err)
	}
	if loaded.CheckpointHash != hash {
		t.Fatalf("hash mismatch on reload: got %q want %q", loaded.CheckpointHash, hash)
	}
	if loaded.Generation != 1 || loaded.HeldOutSolved != 8 || loaded.HeldOutTotal != 10 {
		t.Fatalf("unexpected reloaded fields: %+v", loaded)
	}

	// Flip 1 byte in the persisted JSON payload (change held_out_solved: 8 -> 9) and verify tamper detection.
	raw, err := os.ReadFile(cpPath)
	if err != nil {
		t.Fatalf("read checkpoint file: %v", err)
	}
	target := []byte(`"held_out_solved": 8`)
	tampered := bytes.Replace(raw, target, []byte(`"held_out_solved": 9`), 1)
	if bytes.Equal(raw, tampered) {
		t.Fatalf("failed to apply 1-byte tamper to checkpoint JSON")
	}
	if err := os.WriteFile(cpPath, tampered, 0o644); err != nil {
		t.Fatalf("write tampered checkpoint: %v", err)
	}

	if _, err := LoadExpertCheckpoint(cpPath); err == nil {
		t.Fatalf("expected LoadExpertCheckpoint to reject 1-byte tampered checkpoint, got nil")
	}
}

func TestExpertIterPolicyGuidedProposerLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	outDir := t.TempDir()
	ctx := context.Background()

	// Train policy & value on training examples strictly disjoint from held-out goals.
	trainExamples := []ExpertTrajectoryExample{
		{GoalName: "t_lin1", Domain: "arith", Statement: "∀ n : Nat, n + 1 ≤ n + 3", StrategyAngle: "omega_linear", ProofBody: "intro n; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_lin2", Domain: "arith", Statement: "∀ a b : Nat, a ≤ b → a + 1 ≤ b + 2", StrategyAngle: "omega_linear", ProofBody: "intros; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_lin3", Domain: "arith", Statement: "∀ a b : Nat, (2 * a + 2 * b) % 2 = 0", StrategyAngle: "omega_linear", ProofBody: "intro a b; omega", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_lin_f", Domain: "arith", Statement: "∀ n : Nat, n + 1 ≤ n + 3", StrategyAngle: "decide_finite", ProofBody: "decide", Verified: false, Reward: 0.0, Depth: 1},

		{GoalName: "t_mul1", Domain: "algebra", Statement: "∀ a b c : Nat, (a + b) * c = a * c + b * c", StrategyAngle: "simp_mul_add", ProofBody: "intro a b c; simp [Nat.add_mul]", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_mul2", Domain: "algebra", Statement: "∀ a b c : Nat, a * (b + c) = a * b + a * c", StrategyAngle: "simp_mul_add", ProofBody: "intro a b c; simp [Nat.mul_add]", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_mul_f", Domain: "algebra", Statement: "∀ a b c : Nat, (a + b) * c = a * c + b * c", StrategyAngle: "omega_linear", ProofBody: "intro a b c; omega", Verified: false, Reward: 0.0, Depth: 1},

		{GoalName: "t_int1", Domain: "algebra", Statement: "∀ a b : Int, (a + b) * (a - b) = a * a - b * b", StrategyAngle: "grind_ring", ProofBody: "intro a b; grind", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_int2", Domain: "algebra", Statement: "∀ a b : Int, (a - b) * (a - b) = a * a - 2 * a * b + b * b", StrategyAngle: "grind_ring", ProofBody: "intro a b; grind", Verified: true, Reward: 1.0, Depth: 1},
		{GoalName: "t_int_f", Domain: "algebra", Statement: "∀ a b : Int, (a + b) * (a - b) = a * a - b * b", StrategyAngle: "omega_linear", ProofBody: "intro a b; omega", Verified: false, Reward: 0.0, Depth: 1},
	}

	policy := TrainTacticPolicy(trainExamples)
	value := TrainProofValueModel(trainExamples)

	fallbackCalls := 0
	fallback := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		fallbackCalls++
		return "intros; omega", nil
	}}

	proposer := NewPolicyGuidedProposer(policy, value, fallback)
	lib := NewLemmaLibrary()

	// Held-out theorem 1: unseen Int nonlinear ring identity (skeleton disjoint from train).
	heldOut1 := LeanConjecture{
		Name:        "held_out_int_sum_sq_diff",
		Statement:   "∀ x y : Int, (x + y) * (x + y) = x * x + 2 * x * y + y * y",
		Domain:      "algebra",
		MaxAttempts: 3,
	}
	out1, err := ProveConjectureLoop(ctx, heldOut1, lib, proposer, leanBin, outDir)
	if err != nil {
		t.Fatalf("ProveConjectureLoop(heldOut1) errored: %v", err)
	}
	if out1.EpistemicStatus != "PROVED" || !out1.VerifiedByLean {
		t.Fatalf("expected heldOut1 PROVED, got %+v", out1)
	}
	if out1.Attempts != 1 {
		t.Fatalf("expected heldOut1 proved on attempt 1, got %d (axioms=%s)", out1.Attempts, out1.Axioms)
	}
	for _, forbidden := range []string{"sorryAx", "ofReduceBool", "trustCompiler"} {
		if strings.Contains(out1.Axioms, forbidden) {
			t.Fatalf("forbidden axiom %q found in heldOut1 axioms: %s", forbidden, out1.Axioms)
		}
	}

	// Held-out theorem 2: unseen Nat distributive identity (skeleton disjoint from train).
	heldOut2 := LeanConjecture{
		Name:        "held_out_nat_dist_four",
		Statement:   "∀ p q r : Nat, (p + q) * r + p * r = p * r + p * r + q * r",
		Domain:      "algebra",
		MaxAttempts: 3,
	}
	out2, err := ProveConjectureLoop(ctx, heldOut2, lib, proposer, leanBin, outDir)
	if err != nil {
		t.Fatalf("ProveConjectureLoop(heldOut2) errored: %v", err)
	}
	if out2.EpistemicStatus != "PROVED" || !out2.VerifiedByLean {
		t.Fatalf("expected heldOut2 PROVED, got %+v", out2)
	}
	if out2.Attempts != 1 {
		p1, _ := proposer.Propose(ctx, heldOut2, nil, 1, "")
		p2, _ := proposer.Propose(ctx, heldOut2, nil, 2, "")
		t.Fatalf("expected heldOut2 proved on attempt 1, got %d (attempt1=%q, attempt2=%q, ranked=%+v)", out2.Attempts, p1, p2, policy.RankActions(heldOut2.Statement, 4))
	}
	if fallbackCalls != 0 {
		t.Fatalf("expected 0 fallback calls when policy+value succeeds on attempt 1, got %d", fallbackCalls)
	}
}
