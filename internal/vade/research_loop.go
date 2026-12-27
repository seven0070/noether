package vade

import (
	"bufio"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"time"
)

const rlLineageGenesisHash = "0000000000000000000000000000000000000000000000000000000000000000"

// ResearchLoopConfig configures the multi-generation Expert Iteration research loop.
type ResearchLoopConfig struct {
	OutDir              string       `json:"out_dir"`
	LeanBin             string       `json:"lean_bin"`
	LakeDir             string       `json:"lake_dir,omitempty"`
	MaxGenerations      int          `json:"max_generations"`         // default 3
	Workers             int          `json:"workers"`                 // default 4
	MaxNodesPerGoal     int          `json:"max_nodes_per_goal"`      // equal-compute budget (default 6)
	MaxLeanCallsPerGoal int          `json:"max_lean_calls_per_goal"` // equal-compute budget (default 4)
	Seed                int64        `json:"seed"`
	TrainGoals          []ExpertGoal `json:"train_goals,omitempty"`
	HeldOutGoals        []ExpertGoal `json:"held_out_goals,omitempty"`
}

// GenerationAudit records the independent leakage and 6/6 soundness gate audit
// for a single generation's held-out evaluation.
type GenerationAudit struct {
	Passed             bool     `json:"passed"`
	LeakageClean       bool     `json:"leakage_clean"`
	AllSoundnessGates  bool     `json:"all_soundness_gates"`
	VerifiedProofCount int      `json:"verified_proof_count"`
	VetoReasons        []string `json:"veto_reasons,omitempty"`
}

// GenerationRecord is one SHA-256 hash-chained entry in loop_lineage.jsonl.
type GenerationRecord struct {
	Generation           int             `json:"generation"`
	Decision             string          `json:"decision"` // "BASELINE" | "KEEP" | "REVERT"
	DecisionReason       string          `json:"decision_reason"`
	ParentCheckpointHash string          `json:"parent_checkpoint_hash,omitempty"`
	CheckpointHash       string          `json:"checkpoint_hash,omitempty"`
	CheckpointPath       string          `json:"checkpoint_path,omitempty"`
	HeldOutSolved        int             `json:"held_out_solved"`
	HeldOutTotal         int             `json:"held_out_total"`
	HeldOutLeanCalls     int             `json:"held_out_lean_calls"`
	HeldOutProofBytes    int             `json:"held_out_proof_bytes"`
	TrainTrajectories    int             `json:"train_trajectories"`
	Audit                GenerationAudit `json:"audit"`
	NextAgenda           string          `json:"next_agenda"`
	ElapsedMs            int64           `json:"elapsed_ms"`
	PrevHash             string          `json:"prev_hash"`
	EntryHash            string          `json:"entry_hash"`
}

// ResearchLoopReport summarizes the full multi-generation Expert Iteration loop.
type ResearchLoopReport struct {
	ToolchainID         string             `json:"toolchain_id"`
	SplitAudit          LeakageAuditReport `json:"split_audit"`
	GenerationsRun      int                `json:"generations_run"`
	KeptGenerations     int                `json:"kept_generations"`
	RevertedGenerations int                `json:"reverted_generations"`
	BaselineSolved      int                `json:"baseline_solved"`
	BestSolved          int                `json:"best_solved"`
	HeldOutTotal        int                `json:"held_out_total"`
	BaselineLeanCalls   int                `json:"baseline_lean_calls"`
	BestLeanCalls       int                `json:"best_lean_calls"`
	SolvedDelta         int                `json:"solved_delta"`     // BestSolved - BaselineSolved
	LeanCallsSaved      int                `json:"lean_calls_saved"` // BaselineLeanCalls - BestLeanCalls
	BestGeneration      int                `json:"best_generation"`
	BestCheckpointPath  string             `json:"best_checkpoint_path,omitempty"`
	BestCheckpointHash  string             `json:"best_checkpoint_hash,omitempty"`
	LineageFile         string             `json:"lineage_file"`
	LineageChainValid   bool               `json:"lineage_chain_valid"`
	ReportPath          string             `json:"report_path"`
	History             []GenerationRecord `json:"history"`
	ElapsedMs           int64              `json:"elapsed_ms"`
}

// rlGoalEval captures one held-out goal evaluation under fixed equal compute.
type rlGoalEval struct {
	Goal      ExpertGoal
	Result    *ANDORSearchResult
	ProofBody string
	Solved    bool
	LeanCalls int
	ProofSize int
}

// rlEvalSummary aggregates metrics across all held-out goals for one generation.
type rlEvalSummary struct {
	Solved     int
	Total      int
	LeanCalls  int
	ProofBytes int
	Evals      []rlGoalEval
	Audit      GenerationAudit
	NextAgenda string
}

// rlGenericBaselineProposer is an untuned fixed-order tactic proposer used for
// Gen 0 equal-compute baseline evaluation and as the fallback underneath
// PolicyGuidedProposer in Gen >= 1.
type rlGenericBaselineProposer struct{}

func (rlGenericBaselineProposer) Propose(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, attempt int, _ string) (string, error) {
	switch attempt {
	case 1:
		return "rfl", nil
	case 2:
		return "decide", nil
	case 3:
		return "intros; omega", nil
	case 4:
		return "intros; simp [Nat.add_mul, Nat.mul_add]; omega", nil
	default:
		return "intros; grind", nil
	}
}

// DefaultExpertLoopFixture returns a strictly leakage-resistant (train, heldOut) split of
// pure core Lean 4.37.1 theorems (ZERO exact overlap, ZERO skeleton overlap, ZERO shared
// FamilyKey) across distinct mathematical families (linear arithmetic, inequalities,
// distributivity/ring identities, modular arithmetic, finite decidable props).
func DefaultExpertLoopFixture() (train []ExpertGoal, heldOut []ExpertGoal) {
	train = []ExpertGoal{
		{
			Name:      "rl_train_lin_add_shift",
			Domain:    "linear_arithmetic",
			FamilyKey: "train_lin_add_shift",
			Statement: "∀ x y : Nat, x + y + 1 = y + x + 1",
		},
		{
			Name:      "rl_train_lin_mono_le",
			Domain:    "inequalities",
			FamilyKey: "train_lin_mono_le",
			Statement: "∀ a b : Nat, a ≤ b → a + 3 ≤ b + 3",
		},
		{
			Name:      "rl_train_mod_even_zero",
			Domain:    "modular_arithmetic",
			FamilyKey: "train_mod_even_zero",
			Statement: "∀ n : Nat, (2 * n + 4) % 2 = 0",
		},
		{
			Name:      "rl_train_mod_shift_five",
			Domain:    "modular_arithmetic",
			FamilyKey: "train_mod_shift_five",
			Statement: "∀ k : Nat, (k + 10) % 5 = k % 5",
		},
		{
			Name:      "rl_train_ring_distrib_left",
			Domain:    "ring_identities",
			FamilyKey: "train_ring_distrib_left",
			Statement: "∀ a b c : Nat, a * (b + c) = a * b + a * c",
		},
		{
			Name:      "rl_train_ring_int_diff_sq",
			Domain:    "ring_identities",
			FamilyKey: "train_ring_int_diff_sq",
			Statement: "∀ x y : Int, (x + y) * (x - y) = x * x - y * y",
		},
		{
			Name:      "rl_train_finite_conj_mod",
			Domain:    "finite_decidable",
			FamilyKey: "train_finite_conj_mod",
			Statement: "7 * 8 = 56 ∧ 56 % 7 = 0",
		},
		{
			Name:      "rl_train_finite_lt_prod",
			Domain:    "finite_decidable",
			FamilyKey: "train_finite_lt_prod",
			Statement: "12 + 19 < 40 ∧ 3 * 11 = 33",
		},
	}

	heldOut = []ExpertGoal{
		{
			Name:      "rl_heldout_lin_trans_inc",
			Domain:    "inequalities",
			FamilyKey: "heldout_lin_trans_inc",
			Statement: "∀ a b c : Nat, a ≤ b → b ≤ c → a + 1 ≤ c + 1",
		},
		{
			Name:      "rl_heldout_lin_double_lt",
			Domain:    "inequalities",
			FamilyKey: "heldout_lin_double_lt",
			Statement: "∀ p q : Nat, p < q → 2 * p + 1 < 2 * q + 1",
		},
		{
			Name:      "rl_heldout_mod_sum_two",
			Domain:    "modular_arithmetic",
			FamilyKey: "heldout_mod_sum_two",
			Statement: "∀ a b : Nat, (a + 2 * b) % 2 = a % 2",
		},
		{
			Name:      "rl_heldout_ring_distrib_right",
			Domain:    "ring_identities",
			FamilyKey: "heldout_ring_distrib_right",
			Statement: "∀ u v w : Nat, (u + v) * w = u * w + v * w",
		},
		{
			Name:      "rl_heldout_ring_int_shift",
			Domain:    "ring_identities",
			FamilyKey: "heldout_ring_int_shift",
			Statement: "∀ p q r : Int, p * (q + r) + p = p * q + p * r + p",
		},
		{
			Name:      "rl_heldout_finite_triple",
			Domain:    "finite_decidable",
			FamilyKey: "heldout_finite_triple",
			Statement: "144 % 12 = 0 ∧ 11 < 13 ∧ 9 + 4 = 13",
		},
	}

	return train, heldOut
}

// AuditGenerationOutcome independently audits a generation's held-out results:
// 1) confirms split leakage hygiene (ZeroExactOverlap && ZeroSkeletonOverlap), and
// 2) re-verifies 6/6 ValidateSoundnessGate on every claimed PROVED held-out proof.
func AuditGenerationOutcome(splitAudit LeakageAuditReport, results []*ANDORSearchResult, toolchainID string) GenerationAudit {
	audit := GenerationAudit{
		LeakageClean:      splitAudit.Passed && splitAudit.ZeroExactOverlap && splitAudit.ZeroSkeletonOverlap,
		AllSoundnessGates: true,
	}
	if !audit.LeakageClean {
		msg := "split leakage audit failed"
		if strings.TrimSpace(splitAudit.LeakDetails) != "" {
			msg += ": " + strings.TrimSpace(splitAudit.LeakDetails)
		}
		audit.VetoReasons = append(audit.VetoReasons, msg)
	}

	for i, res := range results {
		if res == nil || res.Outcome == nil {
			continue
		}
		if res.Outcome.EpistemicStatus != "PROVED" {
			continue
		}

		goalLabel := res.Outcome.Name
		if goalLabel == "" {
			goalLabel = fmt.Sprintf("goal_%d", i)
		}

		if !res.SoundnessGate.Passed {
			audit.AllSoundnessGates = false
			audit.VetoReasons = append(audit.VetoReasons, fmt.Sprintf("%s: search soundness gate failed (%s)",
				goalLabel, strings.Join(res.SoundnessGate.FailureReasons, "; ")))
			continue
		}
		if !res.TrajectoryValid {
			audit.AllSoundnessGates = false
			audit.VetoReasons = append(audit.VetoReasons, fmt.Sprintf("%s: trajectory hash chain invalid", goalLabel))
			continue
		}

		store, err := OpenTrajectoryStore(res.TrajectoryFile)
		if err != nil {
			audit.AllSoundnessGates = false
			audit.VetoReasons = append(audit.VetoReasons, fmt.Sprintf("%s: open trajectory store failed: %v", goalLabel, err))
			continue
		}
		proofBody := rlExtractVerifiedProofBody(store, res.Outcome.Name)
		gate := ValidateSoundnessGate(res.Outcome, proofBody, toolchainID, store)
		if !gate.Passed {
			audit.AllSoundnessGates = false
			audit.VetoReasons = append(audit.VetoReasons, fmt.Sprintf("%s: independent 6/6 soundness gate failed (%s)",
				goalLabel, strings.Join(gate.FailureReasons, "; ")))
			continue
		}
		audit.VerifiedProofCount++
	}

	audit.Passed = audit.LeakageClean && audit.AllSoundnessGates && len(audit.VetoReasons) == 0
	return audit
}

// RunExpertIterationLoop executes Gen 0 (untuned equal-compute baseline) followed by
// Generations 1..MaxGenerations of the looped research engine (collect trajectories ->
// train Policy + Value -> equal-compute held-out eval -> Independent Auditor Gate ->
// strict KEEP/REVERT ratchet -> PRAXIST NextAgenda -> hash-chained loop_lineage.jsonl).
func RunExpertIterationLoop(ctx context.Context, lib *LemmaLibrary, cfg ResearchLoopConfig) (*ResearchLoopReport, error) {
	loopStart := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	cfg = rlNormalizeConfig(cfg)
	if strings.TrimSpace(cfg.OutDir) == "" {
		return nil, errors.New("vade: ResearchLoopConfig.OutDir is required")
	}
	if err := os.MkdirAll(cfg.OutDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir research loop out dir: %w", err)
	}
	if lib == nil {
		lib = NewLemmaLibrary()
	}

	// Resolve Lean binary and probe pinned toolchain substrate once.
	leanBin, err := aoResolveLeanBin(cfg.LeanBin)
	if err != nil {
		return nil, fmt.Errorf("vade: resolve lean binary: %w", err)
	}
	cfg.LeanBin = leanBin

	substrate, err := ProbeLeanSubstrate(ctx, leanBin, cfg.LakeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: probe lean substrate: %w", err)
	}
	toolchainID := substrate.ToolchainID

	// Enforce Model Specializer leakage-resistant split hygiene before any search.
	split, err := BuildLeakageResistantDataset(cfg.TrainGoals, cfg.HeldOutGoals)
	if err != nil {
		return nil, fmt.Errorf("vade: leakage-resistant split check failed: %w", err)
	}

	lineagePath := filepath.Join(cfg.OutDir, "loop_lineage.jsonl")
	if err := os.Remove(lineagePath); err != nil && !os.IsNotExist(err) {
		return nil, fmt.Errorf("vade: reset loop_lineage.jsonl: %w", err)
	}

	history := make([]GenerationRecord, 0, cfg.MaxGenerations+1)
	prevHash := rlLineageGenesisHash

	// --- Generation 0: Untuned Equal-Compute Baseline ---
	gen0Start := time.Now()
	gen0Eval, err := rlEvaluateHeldOut(ctx, split.HeldOut, lib, rlGenericBaselineProposer{}, cfg, filepath.Join(cfg.OutDir, "gen_00_baseline"), toolchainID, split.Audit)
	if err != nil {
		return nil, fmt.Errorf("vade: gen 0 baseline eval: %w", err)
	}

	gen0Rec := GenerationRecord{
		Generation:        0,
		Decision:          "BASELINE",
		DecisionReason:    "untuned fixed-order generic baseline at fixed equal compute",
		HeldOutSolved:     gen0Eval.Solved,
		HeldOutTotal:      gen0Eval.Total,
		HeldOutLeanCalls:  gen0Eval.LeanCalls,
		HeldOutProofBytes: gen0Eval.ProofBytes,
		TrainTrajectories: 0,
		Audit:             gen0Eval.Audit,
		NextAgenda:        gen0Eval.NextAgenda,
		ElapsedMs:         time.Since(gen0Start).Milliseconds(),
	}
	gen0Rec, err = rlAppendLineageRecord(lineagePath, prevHash, gen0Rec)
	if err != nil {
		return nil, err
	}
	prevHash = gen0Rec.EntryHash
	history = append(history, gen0Rec)

	// ActiveBest tracks the best accepted world-model state across the ratchet.
	bestGen := 0
	bestSolved := gen0Eval.Solved
	bestLeanCalls := gen0Eval.LeanCalls
	bestProofBytes := gen0Eval.ProofBytes
	var bestPolicy *TacticPolicyModel
	var bestValue *ProofValueModel
	bestCheckpointPath := ""
	bestCheckpointHash := ""

	keptCount := 0
	revertedCount := 0
	lastAgenda := gen0Eval.NextAgenda
	var accumulatedTrajectories []ExpertTrajectoryExample

	// --- Generations 1..MaxGenerations ---
	for gen := 1; gen <= cfg.MaxGenerations; gen++ {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		genStart := time.Now()
		genDir := filepath.Join(cfg.OutDir, fmt.Sprintf("gen_%02d", gen))
		if err := os.MkdirAll(genDir, 0o755); err != nil {
			return nil, fmt.Errorf("vade: mkdir gen %d dir: %w", gen, err)
		}

		// 1. Order training goals using PRAXIST NextAgenda from the prior generation.
		orderedTrain := rlOrderTrainByAgenda(split.Train, lastAgenda)

		// 2. Collect real kernel-verified & failed Lean 4 trajectories on the training split.
		var trainProposer LeanProposer = OfflineTacticProposer{}
		if bestPolicy != nil && bestValue != nil {
			trainProposer = NewPolicyGuidedProposer(bestPolicy, bestValue, OfflineTacticProposer{})
		}
		newTrajs, err := rlCollectTrainTrajectories(ctx, orderedTrain, lib, trainProposer, cfg, filepath.Join(genDir, "train"), gen)
		if err != nil {
			return nil, fmt.Errorf("vade: gen %d collect train trajectories: %w", gen, err)
		}
		accumulatedTrajectories = append(accumulatedTrajectories, newTrajs...)

		// 3. Train updated World Model: TacticPolicyModel + ProofValueModel.
		candPolicy := TrainTacticPolicy(accumulatedTrajectories)
		candValue := TrainProofValueModel(accumulatedTrajectories)

		// 4. Evaluate PolicyGuidedProposer (wrapping the exact same generic fallback)
		// on the immutable held-out set at the EXACT SAME equal-compute budget.
		guided := NewPolicyGuidedProposer(candPolicy, candValue, rlGenericBaselineProposer{})
		candEval, err := rlEvaluateHeldOut(ctx, split.HeldOut, lib, guided, cfg, filepath.Join(genDir, "heldout"), toolchainID, split.Audit)
		if err != nil {
			return nil, fmt.Errorf("vade: gen %d held-out eval: %w", gen, err)
		}

		// 5. Karpathy autoresearch KEEP/REVERT ratchet + Model Specializer Auditor Veto.
		decision, reason := rlDecideRatchet(candEval, bestSolved, bestLeanCalls, bestProofBytes)

		cpPath := ""
		cpHash := ""
		parentHash := bestCheckpointHash

		if decision == "KEEP" {
			cpPath = filepath.Join(genDir, fmt.Sprintf("checkpoint_gen_%02d.json", gen))
			cp := &ExpertCheckpoint{
				Generation:           gen,
				ParentCheckpointHash: parentHash,
				SplitHash:            split.Audit.SplitHash,
				ToolchainID:          toolchainID,
				Policy:               candPolicy,
				Value:                candValue,
				HeldOutSolved:        candEval.Solved,
				HeldOutTotal:         candEval.Total,
				HeldOutLeanCalls:     candEval.LeanCalls,
				HeldOutProofBytes:    candEval.ProofBytes,
				CreatedAt:            time.Now().UTC().Format(time.RFC3339),
			}
			savedHash, serr := SaveExpertCheckpoint(cpPath, cp)
			if serr != nil {
				return nil, fmt.Errorf("vade: save gen %d checkpoint: %w", gen, serr)
			}
			cpHash = savedHash

			bestGen = gen
			bestSolved = candEval.Solved
			bestLeanCalls = candEval.LeanCalls
			bestProofBytes = candEval.ProofBytes
			bestPolicy = candPolicy
			bestValue = candValue
			bestCheckpointPath = cpPath
			bestCheckpointHash = cpHash
			keptCount++
		} else {
			revertedCount++
		}

		lastAgenda = candEval.NextAgenda
		rec := GenerationRecord{
			Generation:           gen,
			Decision:             decision,
			DecisionReason:       reason,
			ParentCheckpointHash: parentHash,
			CheckpointHash:       cpHash,
			CheckpointPath:       cpPath,
			HeldOutSolved:        candEval.Solved,
			HeldOutTotal:         candEval.Total,
			HeldOutLeanCalls:     candEval.LeanCalls,
			HeldOutProofBytes:    candEval.ProofBytes,
			TrainTrajectories:    len(accumulatedTrajectories),
			Audit:                candEval.Audit,
			NextAgenda:           candEval.NextAgenda,
			ElapsedMs:            time.Since(genStart).Milliseconds(),
		}
		rec, err = rlAppendLineageRecord(lineagePath, prevHash, rec)
		if err != nil {
			return nil, err
		}
		prevHash = rec.EntryHash
		history = append(history, rec)
	}

	_, chainValid, verr := VerifyLoopLineageChain(lineagePath)
	if verr != nil {
		return nil, fmt.Errorf("vade: verify loop lineage chain: %w", verr)
	}

	reportPath := filepath.Join(cfg.OutDir, "research_loop_report.json")
	report := &ResearchLoopReport{
		ToolchainID:         toolchainID,
		SplitAudit:          split.Audit,
		GenerationsRun:      cfg.MaxGenerations,
		KeptGenerations:     keptCount,
		RevertedGenerations: revertedCount,
		BaselineSolved:      gen0Eval.Solved,
		BestSolved:          bestSolved,
		HeldOutTotal:        len(split.HeldOut),
		BaselineLeanCalls:   gen0Eval.LeanCalls,
		BestLeanCalls:       bestLeanCalls,
		SolvedDelta:         bestSolved - gen0Eval.Solved,
		LeanCallsSaved:      gen0Eval.LeanCalls - bestLeanCalls,
		BestGeneration:      bestGen,
		BestCheckpointPath:  bestCheckpointPath,
		BestCheckpointHash:  bestCheckpointHash,
		LineageFile:         lineagePath,
		LineageChainValid:   chainValid,
		ReportPath:          reportPath,
		History:             history,
		ElapsedMs:           time.Since(loopStart).Milliseconds(),
	}

	repBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal research loop report: %w", err)
	}
	if err := os.WriteFile(reportPath, append(repBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write research loop report: %w", err)
	}

	return report, nil
}

// VerifyLoopLineageChain independently verifies the SHA-256 hash chain of loop_lineage.jsonl.
func VerifyLoopLineageChain(path string) ([]GenerationRecord, bool, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, false, fmt.Errorf("vade: open loop lineage %q: %w", path, err)
	}
	defer f.Close()

	var records []GenerationRecord
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 64*1024), 16*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		txt := strings.TrimSpace(sc.Text())
		if txt == "" {
			continue
		}
		var rec GenerationRecord
		if err := json.Unmarshal([]byte(txt), &rec); err != nil {
			return nil, false, fmt.Errorf("vade: loop lineage line %d invalid JSON: %w", lineNo, err)
		}
		records = append(records, rec)
	}
	if err := sc.Err(); err != nil {
		return nil, false, fmt.Errorf("vade: scan loop lineage: %w", err)
	}
	if len(records) == 0 {
		return records, false, nil
	}

	prev := rlLineageGenesisHash
	for i, rec := range records {
		if rec.Generation != i {
			return records, false, nil
		}
		if rec.PrevHash != prev {
			return records, false, nil
		}
		want, herr := rlComputeLineageHash(rec)
		if herr != nil || rec.EntryHash != want {
			return records, false, nil
		}
		prev = rec.EntryHash
	}
	return records, true, nil
}

func rlNormalizeConfig(cfg ResearchLoopConfig) ResearchLoopConfig {
	if cfg.MaxGenerations <= 0 {
		cfg.MaxGenerations = 3
	}
	if cfg.Workers <= 0 {
		cfg.Workers = 4
	}
	if cfg.Workers > 8 {
		cfg.Workers = 8
	}
	if cfg.MaxNodesPerGoal <= 0 {
		cfg.MaxNodesPerGoal = 6
	}
	if cfg.MaxLeanCallsPerGoal <= 0 {
		cfg.MaxLeanCallsPerGoal = 4
	}
	if len(cfg.TrainGoals) == 0 && len(cfg.HeldOutGoals) == 0 {
		cfg.TrainGoals, cfg.HeldOutGoals = DefaultExpertLoopFixture()
	}
	return cfg
}

func rlDecideRatchet(cand rlEvalSummary, bestSolved, bestLeanCalls, bestProofBytes int) (string, string) {
	if !cand.Audit.Passed {
		return "REVERT", "auditor veto: " + strings.Join(cand.Audit.VetoReasons, "; ")
	}
	if cand.Solved > bestSolved {
		return "KEEP", fmt.Sprintf("strictly improved held-out solved %d->%d (+%d) at equal compute",
			bestSolved, cand.Solved, cand.Solved-bestSolved)
	}
	if cand.Solved == bestSolved && cand.LeanCalls < bestLeanCalls {
		return "KEEP", fmt.Sprintf("strictly reduced held-out lean_calls %d->%d (-%d) at equal solved=%d",
			bestLeanCalls, cand.LeanCalls, bestLeanCalls-cand.LeanCalls, cand.Solved)
	}
	if cand.Solved == bestSolved && cand.LeanCalls == bestLeanCalls && cand.Solved > 0 && bestProofBytes > 0 && cand.ProofBytes < bestProofBytes {
		return "KEEP", fmt.Sprintf("strictly compressed held-out proof_bytes %d->%d (-%d) at equal solved=%d calls=%d",
			bestProofBytes, cand.ProofBytes, bestProofBytes-cand.ProofBytes, cand.Solved, cand.LeanCalls)
	}
	return "REVERT", fmt.Sprintf("no strict improvement over active best (solved=%d vs %d, calls=%d vs %d, bytes=%d vs %d)",
		cand.Solved, bestSolved, cand.LeanCalls, bestLeanCalls, cand.ProofBytes, bestProofBytes)
}

func rlEvaluateHeldOut(
	ctx context.Context,
	goals []ExpertGoal,
	lib *LemmaLibrary,
	proposer LeanProposer,
	cfg ResearchLoopConfig,
	outDir string,
	toolchainID string,
	splitAudit LeakageAuditReport,
) (rlEvalSummary, error) {
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return rlEvalSummary{}, fmt.Errorf("vade: mkdir held-out eval dir: %w", err)
	}

	evals := make([]rlGoalEval, len(goals))
	results := make([]*ANDORSearchResult, len(goals))
	errs := make([]error, len(goals))

	sem := make(chan struct{}, cfg.Workers)
	var wg sync.WaitGroup

	for i, goal := range goals {
		wg.Add(1)
		go func(idx int, g ExpertGoal) {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()

			goalDir := filepath.Join(outDir, fmt.Sprintf("%02d_%s", idx, g.Name))
			// Clone library without any colliding goal name so held-out evaluation is immutable and isolated.
			evalLib := rlCloneLibraryExcluding(lib, g.Name)
			conj := LeanConjecture{
				Name:               g.Name,
				Statement:          g.Statement,
				Domain:             g.Domain,
				MaxAttempts:        cfg.MaxLeanCallsPerGoal,
				SkipCounterexample: true,
			}
			opts := ANDORSearchOptions{
				Workers:      1, // deterministic sequential attempt ordering within equal-compute budget
				MaxNodes:     cfg.MaxNodesPerGoal,
				MaxLeanCalls: cfg.MaxLeanCallsPerGoal,
				MaxWallTime:  45 * time.Second,
				Seed:         cfg.Seed + int64(idx),
				Hints:        []string{" "}, // single clean root OR branch (attempt 1, 2, ..., MaxLeanCalls)
				LakeDir:      cfg.LakeDir,
			}
			res, err := RunParallelBestFirstSearch(ctx, conj, evalLib, proposer, nil, cfg.LeanBin, goalDir, opts)
			if err != nil {
				errs[idx] = fmt.Errorf("held-out goal %q: %w", g.Name, err)
				return
			}
			results[idx] = res

			ge := rlGoalEval{
				Goal:      g,
				Result:    res,
				LeanCalls: res.LeanCalls,
			}
			if res.Outcome != nil && res.Outcome.EpistemicStatus == "PROVED" && res.Outcome.VerifiedByLean {
				ge.Solved = true
				if store, serr := OpenTrajectoryStore(res.TrajectoryFile); serr == nil {
					ge.ProofBody = rlExtractVerifiedProofBody(store, g.Name)
					ge.ProofSize = len(strings.TrimSpace(ge.ProofBody))
				}
			}
			evals[idx] = ge
		}(i, goal)
	}
	wg.Wait()

	for _, err := range errs {
		if err != nil {
			return rlEvalSummary{}, err
		}
	}

	audit := AuditGenerationOutcome(splitAudit, results, toolchainID)
	sum := rlEvalSummary{
		Total: len(goals),
		Evals: evals,
		Audit: audit,
	}
	for _, ge := range evals {
		if ge.Solved {
			sum.Solved++
			sum.ProofBytes += ge.ProofSize
		}
		sum.LeanCalls += ge.LeanCalls
	}
	sum.NextAgenda = rlSynthesizeNextAgenda(evals)
	return sum, nil
}

func rlCollectTrainTrajectories(
	ctx context.Context,
	trainGoals []ExpertGoal,
	lib *LemmaLibrary,
	proposer LeanProposer,
	cfg ResearchLoopConfig,
	outDir string,
	gen int,
) ([]ExpertTrajectoryExample, error) {
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir train dir: %w", err)
	}

	type goalTrainOut struct {
		trajs []ExpertTrajectoryExample
		lemma *VerifiedLemma
		err   error
	}

	outs := make([]goalTrainOut, len(trainGoals))
	sem := make(chan struct{}, cfg.Workers)
	var wg sync.WaitGroup

	for i, goal := range trainGoals {
		wg.Add(1)
		go func(idx int, g ExpertGoal) {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()

			goalDir := filepath.Join(outDir, fmt.Sprintf("%02d_%s", idx, g.Name))
			trainLib := rlCloneLibraryExcluding(lib, g.Name)
			conj := LeanConjecture{
				Name:               g.Name,
				Statement:          g.Statement,
				Domain:             g.Domain,
				MaxAttempts:        6,
				SkipCounterexample: true,
			}
			opts := ANDORSearchOptions{
				Workers:      1,
				MaxNodes:     max(8, cfg.MaxNodesPerGoal*2),
				MaxLeanCalls: max(6, cfg.MaxLeanCallsPerGoal*2),
				MaxWallTime:  45 * time.Second,
				Seed:         cfg.Seed + int64(gen*1000+idx),
				Hints:        []string{" "},
				LakeDir:      cfg.LakeDir,
			}
			res, err := RunParallelBestFirstSearch(ctx, conj, trainLib, proposer, OfflinePatternDecomposer{}, cfg.LeanBin, goalDir, opts)
			if err != nil {
				outs[idx].err = fmt.Errorf("train goal %q: %w", g.Name, err)
				return
			}

			var collected []ExpertTrajectoryExample
			var verifiedLemma *VerifiedLemma

			if store, serr := OpenTrajectoryStore(res.TrajectoryFile); serr == nil {
				for _, e := range store.Entries() {
					if e.RecordType != TrajRecordTacticAttempt && e.RecordType != TrajRecordLemmaVerified {
						continue
					}
					body := strings.TrimSpace(e.ProofBody)
					if body == "" {
						continue
					}
					reward := 0.0
					if e.VerifiedByLean {
						reward = 1.0
					}
					collected = append(collected, ExpertTrajectoryExample{
						GoalName:      g.Name,
						Domain:        g.Domain,
						Statement:     g.Statement,
						StrategyAngle: ClassifyTacticStrategy(body),
						ProofBody:     body,
						Verified:      e.VerifiedByLean,
						Reward:        reward,
						Depth:         e.Depth,
						ElapsedMs:     e.ElapsedMs,
					})
				}
			}

			// In Gen 1, also run 1 real kernel-checked generic probe (attempt 1 = rfl)
			// on the training goal if no failed attempt was logged yet, so ProofValueModel
			// receives genuine kernel-verified negative (0.0) trajectories strictly from train.
			if gen == 1 && !rlHasNegativeExample(collected) {
				negDir := filepath.Join(goalDir, "neg_probe")
				negOpts := ANDORSearchOptions{
					Workers:      1,
					MaxNodes:     2,
					MaxLeanCalls: 1,
					MaxWallTime:  20 * time.Second,
					Seed:         cfg.Seed + int64(idx),
					Hints:        []string{" "},
					LakeDir:      cfg.LakeDir,
				}
				negConj := conj
				negConj.MaxAttempts = 1
				if negRes, nerr := RunParallelBestFirstSearch(ctx, negConj, rlCloneLibraryExcluding(lib, g.Name), rlGenericBaselineProposer{}, nil, cfg.LeanBin, negDir, negOpts); nerr == nil {
					if nStore, nserr := OpenTrajectoryStore(negRes.TrajectoryFile); nserr == nil {
						for _, e := range nStore.Entries() {
							if e.RecordType != TrajRecordTacticAttempt || e.VerifiedByLean {
								continue
							}
							body := strings.TrimSpace(e.ProofBody)
							if body == "" {
								continue
							}
							collected = append(collected, ExpertTrajectoryExample{
								GoalName:      g.Name,
								Domain:        g.Domain,
								Statement:     g.Statement,
								StrategyAngle: ClassifyTacticStrategy(body),
								ProofBody:     body,
								Verified:      false,
								Reward:        0.0,
								Depth:         e.Depth,
								ElapsedMs:     e.ElapsedMs,
							})
						}
					}
				}
			}

			// World-model lemma library update: promote verified training lemma.
			if res.Outcome != nil && res.Outcome.EpistemicStatus == "PROVED" && res.Outcome.VerifiedByLean && res.SoundnessGate.Passed {
				if store, serr := OpenTrajectoryStore(res.TrajectoryFile); serr == nil {
					body := rlExtractVerifiedProofBody(store, g.Name)
					if body != "" {
						verifiedLemma = &VerifiedLemma{
							Name:       g.Name,
							Statement:  g.Statement,
							Domain:     g.Domain,
							ProofBody:  body,
							Axioms:     res.Outcome.Axioms,
							LeanPath:   res.Outcome.LeanPath,
							VerifiedAt: time.Now().UTC().Format(time.RFC3339),
							ElapsedMs:  res.ElapsedMs,
						}
					}
				}
			}

			outs[idx].trajs = collected
			outs[idx].lemma = verifiedLemma
		}(i, goal)
	}
	wg.Wait()

	var all []ExpertTrajectoryExample
	for _, out := range outs {
		if out.err != nil {
			return nil, out.err
		}
		all = append(all, out.trajs...)
		if out.lemma != nil && lib != nil && !lib.Has(out.lemma.Name) {
			_ = lib.Add(*out.lemma)
		}
	}
	return all, nil
}

func rlHasNegativeExample(examples []ExpertTrajectoryExample) bool {
	for _, ex := range examples {
		if !ex.Verified {
			return true
		}
	}
	return false
}

func rlSynthesizeNextAgenda(evals []rlGoalEval) string {
	var unsolved []string
	var highCall []string
	domainSet := make(map[string]bool)

	for _, ge := range evals {
		if !ge.Solved {
			unsolved = append(unsolved, ge.Goal.Name)
			if strings.TrimSpace(ge.Goal.Domain) != "" {
				domainSet[strings.TrimSpace(ge.Goal.Domain)] = true
			}
		} else if ge.LeanCalls > 1 {
			highCall = append(highCall, ge.Goal.Name)
			if strings.TrimSpace(ge.Goal.Domain) != "" {
				domainSet[strings.TrimSpace(ge.Goal.Domain)] = true
			}
		}
	}

	domains := make([]string, 0, len(domainSet))
	for d := range domainSet {
		domains = append(domains, d)
	}
	sort.Strings(domains)

	if len(unsolved) > 0 {
		return fmt.Sprintf("focus unsolved domains=[%s] (%d goals: %s); prioritize attempt-1 tactic specialization",
			strings.Join(domains, ","), len(unsolved), strings.Join(unsolved, ","))
	}
	if len(highCall) > 0 {
		return fmt.Sprintf("sharpen attempt-1 ranking on high-call domains=[%s] (%d goals: %s)",
			strings.Join(domains, ","), len(highCall), strings.Join(highCall, ","))
	}
	return "all held-out goals solved in 1 call; explore proof compression & maintain ratchet"
}

func rlOrderTrainByAgenda(train []ExpertGoal, agenda string) []ExpertGoal {
	out := make([]ExpertGoal, len(train))
	copy(out, train)
	lowerAgenda := strings.ToLower(agenda)
	sort.SliceStable(out, func(i, j int) bool {
		di := strings.ToLower(strings.TrimSpace(out[i].Domain))
		dj := strings.ToLower(strings.TrimSpace(out[j].Domain))
		mi := di != "" && strings.Contains(lowerAgenda, di)
		mj := dj != "" && strings.Contains(lowerAgenda, dj)
		if mi != mj {
			return mi
		}
		return false
	})
	return out
}

func rlCloneLibraryExcluding(lib *LemmaLibrary, excludeName string) *LemmaLibrary {
	clone := NewLemmaLibrary()
	if lib == nil {
		return clone
	}
	for _, l := range lib.All() {
		if l.Name == excludeName {
			continue
		}
		_ = clone.Add(l)
	}
	return clone
}

func rlExtractVerifiedProofBody(store *TrajectoryStore, goalName string) string {
	if store == nil {
		return ""
	}
	entries := store.Entries()
	for i := len(entries) - 1; i >= 0; i-- {
		e := entries[i]
		if e.GoalName != goalName {
			continue
		}
		if (e.RecordType == TrajRecordLemmaVerified || e.RecordType == TrajRecordTacticAttempt) && e.VerifiedByLean && strings.TrimSpace(e.ProofBody) != "" {
			return strings.TrimSpace(e.ProofBody)
		}
	}
	return ""
}

func rlComputeLineageHash(rec GenerationRecord) (string, error) {
	rec.EntryHash = ""
	b, err := json.Marshal(rec)
	if err != nil {
		return "", fmt.Errorf("vade: marshal lineage record: %w", err)
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:]), nil
}

func rlAppendLineageRecord(path, prevHash string, rec GenerationRecord) (GenerationRecord, error) {
	rec.PrevHash = prevHash
	rec.EntryHash = ""
	h, err := rlComputeLineageHash(rec)
	if err != nil {
		return GenerationRecord{}, err
	}
	rec.EntryHash = h

	line, err := json.Marshal(rec)
	if err != nil {
		return GenerationRecord{}, fmt.Errorf("vade: marshal lineage entry: %w", err)
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return GenerationRecord{}, fmt.Errorf("vade: open loop lineage: %w", err)
	}
	_, werr := f.Write(append(line, '\n'))
	cerr := f.Close()
	if werr != nil {
		return GenerationRecord{}, fmt.Errorf("vade: write loop lineage: %w", werr)
	}
	if cerr != nil {
		return GenerationRecord{}, fmt.Errorf("vade: close loop lineage: %w", cerr)
	}
	return rec, nil
}
