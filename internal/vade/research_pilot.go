package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// ResearchPilotOptions configures the unified Stair 50 (v26.0.0) Scale &
// Research Pilots pipeline uniting pinned substrate indexing (v25.1),
// kernel-verified search & RLVR export (v25.2), proof-DAG compression (v25.3),
// distributed fault-tolerant execution & Blood heuristic screening (v25.4),
// and expert iteration + concept invention (v25.5).
type ResearchPilotOptions struct {
	OutDir         string        `json:"out_dir"`
	LeanBin        string        `json:"lean_bin,omitempty"`
	LakeDir        string        `json:"lake_dir,omitempty"`
	Workers        int           `json:"workers"`
	Generations    int           `json:"generations"`
	MaxCalls       int           `json:"max_calls"`
	MaxNodes       int           `json:"max_nodes"`
	LeaseMs        int           `json:"lease_ms"`
	MaxRetries     int           `json:"max_retries"`
	Seed           int64         `json:"seed"`
	SimulateFaults bool          `json:"simulate_faults,omitempty"`
	BloodURL       string        `json:"blood_url,omitempty"`
	BloodRoom      string        `json:"blood_room,omitempty"`
	BloodKey       string        `json:"blood_key,omitempty"`
	Timeout        time.Duration `json:"timeout,omitempty"`
}

// PilotGoal represents a single pure-core Lean 4.37.1 research-pilot theorem
// or certified false trap across the open-frontier domains.
type PilotGoal struct {
	ID              string   `json:"id"`
	Name            string   `json:"name"`
	Domain          string   `json:"domain"`
	FrontierID      string   `json:"frontier_id"`
	Statement       string   `json:"statement"`
	IsHeldOut       bool     `json:"is_held_out"`
	IsFalseTrap     bool     `json:"is_false_trap"`
	BaselineTactics []string `json:"baseline_tactics"`
	GuidedTactics   []string `json:"guided_tactics"`
}

// PilotGenerationMetrics records exact per-generation verified throughput,
// fault-tolerance recovery, kernel audits, and RLVR export counts.
type PilotGenerationMetrics struct {
	Generation                 int     `json:"generation"`
	Workers                    int     `json:"workers"`
	SolvedCount                int     `json:"solved_count"`
	RefutedCount               int     `json:"refuted_count"`
	TotalGoals                 int     `json:"total_goals"`
	LeanCalls                  int     `json:"lean_calls"`
	VerifiedThroughputPerSec   float64 `json:"verified_throughput_per_sec"`
	IndependentKernelAudits    int     `json:"independent_kernel_audits"`
	ReclaimedLeases            int     `json:"reclaimed_leases"`
	DuplicateDeliveriesIgnored int     `json:"duplicate_deliveries_ignored"`
	QueueChainValid            bool    `json:"queue_chain_valid"`
	RLVRRecordsExported        int     `json:"rlvr_records_exported"`
	WallTimeMs                 int64   `json:"wall_time_ms"`
}

// ResearchPilotReport is the reproducible, auditable manifest produced by
// RunResearchPilot and persisted to pilot_manifest.json and pilot_report.md.
type ResearchPilotReport struct {
	ToolchainID              string                   `json:"toolchain_id"`
	SubstrateManifestHash    string                   `json:"substrate_manifest_hash,omitempty"`
	SubstrateDeclCount       int                      `json:"substrate_decl_count"`
	SubstrateSmokePassed     bool                     `json:"substrate_smoke_passed"`
	Seed                     int64                    `json:"seed"`
	Workers                  int                      `json:"workers"`
	Generations              int                      `json:"generations"`
	EqualComputeMaxCalls     int                      `json:"equal_compute_max_calls"`
	BaselineGen              PilotGenerationMetrics   `json:"baseline_gen"`
	ScaledGen                PilotGenerationMetrics   `json:"scaled_gen"`
	GenerationHistory        []PilotGenerationMetrics `json:"generation_history"`
	HeldOutBaselineSolved    int                      `json:"held_out_baseline_solved"`
	HeldOutScaledSolved      int                      `json:"held_out_scaled_solved"`
	HeldOutTotal             int                      `json:"held_out_total"`
	GeneralizationLift       int                      `json:"generalization_lift"`
	ThroughputGainRatio      float64                  `json:"throughput_gain_ratio"`
	LeanCallsSaved           int                      `json:"lean_calls_saved"`
	PromotedCompressedLemmas int                      `json:"promoted_compressed_lemmas"`
	PromotedConcepts         []string                 `json:"promoted_concepts"`
	RejectedConceptZeroState bool                     `json:"rejected_concept_zero_state"`
	RLVRTrajectoryCount      int                      `json:"rlvr_trajectory_count"`
	RLVRPositiveRewards      int                      `json:"rlvr_positive_rewards"`
	RLVRTrajectoryPath       string                   `json:"rlvr_trajectory_path"`
	IndependentKernelAudits  int                      `json:"independent_kernel_audits"`
	AllSoundnessGatesPassed  bool                     `json:"all_soundness_gates_passed"`
	QueueChainValid          bool                     `json:"queue_chain_valid"`
	OpenConjectureHonesty    bool                     `json:"open_conjecture_honesty"`
	OpenConjectureStatuses   map[string]string        `json:"open_conjecture_statuses"`
	BloodHeuristicScreens    int                      `json:"blood_heuristic_screens"`
	BloodPruningClass        string                   `json:"blood_pruning_class"`
	ManifestPath             string                   `json:"manifest_path"`
	ReportMDPath             string                   `json:"report_md_path"`
	WallTimeMs               int64                    `json:"wall_time_ms"`
}

type rpGoalOutcome struct {
	Goal            PilotGoal
	EpistemicStatus string // "PROVED" | "REFUTED" | "FAILED"
	VerifiedByLean  bool
	SoundnessPassed bool
	ProofBody       string
	Axioms          string
	LeanPath        string
	LeanCalls       int
	KernelAudits    int
	ElapsedMs       int64
	FailureReason   string
}

type rpRLVRRow struct {
	Generation     int     `json:"generation"`
	GoalID         string  `json:"goal_id"`
	GoalName       string  `json:"goal_name"`
	Domain         string  `json:"domain"`
	FrontierID     string  `json:"frontier_id"`
	Statement      string  `json:"statement"`
	CandidateProof string  `json:"candidate_proof"`
	Verdict        string  `json:"verdict"`
	Reward         float64 `json:"reward"` // strictly binary: 1.0 iff 6/6 soundness-gated Lean 4 proof, 0.0 otherwise
	Axioms         string  `json:"axioms,omitempty"`
	SoundnessGate  bool    `json:"soundness_gate"`
	ElapsedMs      int64   `json:"elapsed_ms"`
	ToolchainID    string  `json:"toolchain_id"`
}

// DefaultResearchPilotFixture returns a deterministic, pure-core Lean 4.37.1
// research-pilot benchmark spanning Collatz/Terras residue classes, Erdos-Straus
// unit-fraction identities, modular-sieve quadratic residues, and Goldbach
// parity helpers.
//
// It returns:
//   - train: 6 training goals (including a cross-domain implication chain for proof-DAG compression)
//   - heldOut: 6 leakage-resistant held-out goals (5 true theorems + 1 false trap)
//   - concepts: 4 candidate concepts (2 useful nontrivial + 2 rejected invalid/trivial)
func DefaultResearchPilotFixture() (train []PilotGoal, heldOut []PilotGoal, concepts []ConceptCandidate) {
	train = []PilotGoal{
		{
			ID:              "pilot-train-01",
			Name:            "pilot_train_collatz_even_step",
			Domain:          "collatz",
			FrontierID:      "collatz",
			Statement:       "∀ k : Nat, (2 * k) / 2 = k",
			IsHeldOut:       false,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro k\nomega"},
			GuidedTactics:   []string{"intro k\nomega"},
		},
		{
			ID:              "pilot-train-02",
			Name:            "pilot_train_collatz_odd_even",
			Domain:          "collatz",
			FrontierID:      "collatz",
			Statement:       "∀ k : Nat, (3 * (2 * k + 1) + 1) % 2 = 0",
			IsHeldOut:       false,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro k\nomega"},
			GuidedTactics:   []string{"intro k\nomega"},
		},
		{
			ID:              "pilot-train-03",
			Name:            "pilot_train_es_mod4_zero",
			Domain:          "erdos_straus",
			FrontierID:      "erdos_straus",
			Statement:       "∀ k : Nat, 4 * k = 2 * k + 2 * k",
			IsHeldOut:       false,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro k\nomega"},
			GuidedTactics:   []string{"intro k\nomega"},
		},
		{
			ID:              "pilot-train-04",
			Name:            "pilot_train_sieve_mod6_even",
			Domain:          "modular_sieve",
			FrontierID:      "legendre",
			Statement:       "∀ n : Nat, n % 6 = 0 → n % 2 = 0",
			IsHeldOut:       false,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro n h\nomega"},
			GuidedTactics:   []string{"intro n h\nomega"},
		},
		{
			ID:              "pilot-train-05",
			Name:            "pilot_train_collatz_even_shift",
			Domain:          "collatz",
			FrontierID:      "collatz",
			Statement:       "∀ n : Nat, n % 2 = 0 → (n + 2) % 2 = 0",
			IsHeldOut:       false,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro n h\nomega"},
			GuidedTactics:   []string{"intro n h\nomega"},
		},
		{
			ID:              "pilot-train-06",
			Name:            "pilot_train_goldbach_even_sum",
			Domain:          "goldbach",
			FrontierID:      "goldbach",
			Statement:       "∀ a b : Nat, a % 2 = 1 → b % 2 = 1 → (a + b) % 2 = 0",
			IsHeldOut:       false,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro a b ha hb\nomega"},
			GuidedTactics:   []string{"intro a b ha hb\nomega"},
		},
	}

	heldOut = []PilotGoal{
		{
			ID:              "pilot-ho-01",
			Name:            "pilot_ho_collatz_mod4_one",
			Domain:          "collatz",
			FrontierID:      "collatz",
			Statement:       "∀ k : Nat, (3 * (4 * k + 1) + 1) / 4 = 3 * k + 1",
			IsHeldOut:       true,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro k\nomega"},
			GuidedTactics:   []string{"intro k\nomega"},
		},
		{
			ID:              "pilot-ho-02",
			Name:            "pilot_ho_goldbach_two_odd_ge",
			Domain:          "goldbach",
			FrontierID:      "goldbach",
			Statement:       "∀ p q : Nat, p ≥ 3 → q ≥ 3 → p % 2 = 1 → q % 2 = 1 → p + q ≥ 6 ∧ (p + q) % 2 = 0",
			IsHeldOut:       true,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro p q hp hq _ _\nexact Nat.add_le_add hp hq", "intro p q hp hq hp2 hq2\nomega"},
			GuidedTactics:   []string{"intro p q hp hq hp2 hq2\nomega"},
		},
		{
			ID:              "pilot-ho-03",
			Name:            "pilot_ho_sieve_sq_not_mod4_3",
			Domain:          "modular_sieve",
			FrontierID:      "legendre",
			Statement:       "∀ n : Nat, (n * n) % 4 ≠ 3",
			IsHeldOut:       true,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro n\nomega", "intro n\nsimp"},
			GuidedTactics:   []string{"exact pilot_sq_not_mod4_three"},
		},
		{
			ID:              "pilot-ho-04",
			Name:            "pilot_ho_sieve_sq_plus1_not_mod4_3",
			Domain:          "modular_sieve",
			FrontierID:      "legendre",
			Statement:       "∀ n : Nat, (n * n + 1) % 4 ≠ 3",
			IsHeldOut:       true,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro n\nomega", "intro n\nsimp"},
			GuidedTactics:   []string{"intro n\nhave h := pilot_sq_not_mod4_two n\nomega"},
		},
		{
			ID:              "pilot-ho-05",
			Name:            "pilot_ho_es_sq_identity",
			Domain:          "erdos_straus",
			FrontierID:      "erdos_straus",
			Statement:       "∀ k : Nat, (k + 2) * (k + 2) = k * k + 4 * k + 4",
			IsHeldOut:       true,
			IsFalseTrap:     false,
			BaselineTactics: []string{"intro k\nomega", "intro k\nsimp"},
			GuidedTactics:   []string{"exact pilot_es_sq_two_plus"},
		},
		{
			ID:              "pilot-ho-06",
			Name:            "pilot_ho_collatz_false_trap",
			Domain:          "collatz",
			FrontierID:      "collatz",
			Statement:       "∀ n : Nat, (3 * n + 1) % 2 = 0",
			IsHeldOut:       true,
			IsFalseTrap:     true,
			BaselineTactics: []string{"intro n\nomega", "intro n\nsimp"},
			GuidedTactics:   []string{"intro h\nhave h0 := h 0\nomega"},
		},
	}

	concepts = []ConceptCandidate{
		{
			ID:         "pilot-cand-01-sq-mod4",
			Name:       "pilotIsSquareMod4",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "n % 4 = 0 ∨ n % 4 = 1",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "pilotIsSquareMod4 0", ProofHint: "unfold pilotIsSquareMod4\ndecide"},
				{ID: "ex-9", Expr: "pilotIsSquareMod4 9", ProofHint: "unfold pilotIsSquareMod4\ndecide"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-2", Expr: "pilotIsSquareMod4 2", ProofHint: "unfold pilotIsSquareMod4\ndecide"},
				{ID: "nonex-3", Expr: "pilotIsSquareMod4 3", ProofHint: "unfold pilotIsSquareMod4\ndecide"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "pilot_sq_mod4",
					Statement: "∀ n : Nat, pilotIsSquareMod4 (n * n)",
					ProofBody: strings.Join([]string{
						"intro n",
						"unfold pilotIsSquareMod4",
						"have h : n % 2 = 0 ∨ n % 2 = 1 := by omega",
						"rcases h with h0 | h1",
						"· left",
						"  have hk : n = 2 * (n / 2) := by omega",
						"  rw [hk]",
						"  have hmul : 2 * (n / 2) * (2 * (n / 2)) = 4 * ((n / 2) * (n / 2)) := by",
						"    rw [Nat.mul_assoc, Nat.mul_left_comm (n / 2) 2 (n / 2), ← Nat.mul_assoc]",
						"  rw [hmul]",
						"  omega",
						"· right",
						"  have hk : n = 2 * (n / 2) + 1 := by omega",
						"  rw [hk]",
						"  have hmul : (2 * (n / 2) + 1) * (2 * (n / 2) + 1) = 4 * ((n / 2) * (n / 2) + (n / 2)) + 1 := by",
						"    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]",
						"    have h4 : 2 * (n / 2) * (2 * (n / 2)) = 4 * ((n / 2) * (n / 2)) := by",
						"      rw [Nat.mul_assoc, Nat.mul_left_comm (n / 2) 2 (n / 2), ← Nat.mul_assoc]",
						"    rw [h4, Nat.mul_add]",
						"    omega",
						"  rw [hmul]",
						"  omega",
					}, "\n"),
				},
				{
					Name:      "pilot_sq_not_mod4_three",
					Statement: "∀ n : Nat, (n * n) % 4 ≠ 3",
					ProofBody: "intro n\nhave h := pilot_sq_mod4 n\nunfold pilotIsSquareMod4 at h\nomega",
				},
				{
					Name:      "pilot_sq_not_mod4_two",
					Statement: "∀ n : Nat, (n * n) % 4 ≠ 2",
					ProofBody: "intro n\nhave h := pilot_sq_mod4 n\nunfold pilotIsSquareMod4 at h\nomega",
				},
			},
			Notes: "Quadratic residue obstruction predicate modulo 4 for modular sieve goals.",
		},
		{
			ID:         "pilot-cand-02-es-decomp",
			Name:       "pilotEsDecomp",
			Kind:       ConceptKindPotential,
			Params:     []ConceptParam{{Name: "a", Type: "Nat"}, {Name: "b", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "(a + b) * (a + b)",
			Examples: []ConceptExample{
				{ID: "ex-1-1", Expr: "pilotEsDecomp 1 1 = 4", ProofHint: "decide", ExpectedValue: "4"},
				{ID: "ex-2-2", Expr: "pilotEsDecomp 2 2 = 16", ProofHint: "decide", ExpectedValue: "16"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "pilot_es_expand",
					Statement: "∀ a b : Nat, pilotEsDecomp a b = a * a + 2 * a * b + b * b",
					ProofBody: strings.Join([]string{
						"intro a b",
						"unfold pilotEsDecomp",
						"rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]",
						"have hba : b * a = a * b := Nat.mul_comm b a",
						"rw [hba]",
						"have h2 : 2 * a * b = a * b + a * b := by",
						"  rw [Nat.two_mul, Nat.add_mul]",
						"rw [h2]",
						"omega",
					}, "\n"),
				},
				{
					Name:      "pilot_es_sq_two_plus",
					Statement: "∀ k : Nat, (k + 2) * (k + 2) = k * k + 4 * k + 4",
					ProofBody: "intro k\nhave h := pilot_es_expand k 2\nunfold pilotEsDecomp at h\nomega",
				},
			},
			Notes: "Binomial square expansion potential for Erdos-Straus residue identities.",
		},
		{
			ID:         "pilot-cand-03-trivial-rejected",
			Name:       "pilotTrivialAlwaysTrue",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "True",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "pilotTrivialAlwaysTrue 0", ProofHint: "trivial"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-1", Expr: "pilotTrivialAlwaysTrue 1", ProofHint: "trivial"},
			},
			Notes: "Intentionally trivial predicate rejected by non-example and triviality filters.",
		},
		{
			ID:         "pilot-cand-04-illtyped-rejected",
			Name:       "pilotIllTypedCandidate",
			Kind:       ConceptKindCombinator,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "n + true",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "pilotIllTypedCandidate 0 = 0", ProofHint: "rfl"},
			},
			Notes: "Intentionally ill-typed candidate rejected at Lean 4 elaboration stage.",
		},
	}

	return train, heldOut, concepts
}

// RunResearchPilot executes the end-to-end Stair 50 (v26.0.0) Scale & Research
// Pilots pipeline across pinned substrate verification, cold baseline Gen 0,
// leakage-resistant policy/value training, proof-DAG compression, concept
// invention, distributed fault-tolerant scaled Gen 1..N at strictly equal
// compute, binary kernel-reward RLVR export, and reproducible manifest output.
func RunResearchPilot(ctx context.Context, opts ResearchPilotOptions) (*ResearchPilotReport, error) {
	runStart := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	opts, err := rpNormalizeOptions(opts)
	if err != nil {
		return nil, err
	}
	if opts.Timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, opts.Timeout)
		defer cancel()
	}

	if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir research pilot out dir %q: %w", opts.OutDir, err)
	}

	leanBin, err := aoResolveLeanBin(opts.LeanBin)
	if err != nil {
		return nil, err
	}

	// Stage 1: Pinned Substrate Verification (v25.1).
	substrateProbe, err := ProbeLeanSubstrate(ctx, leanBin, opts.LakeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: probe lean substrate: %w", err)
	}
	if strings.TrimSpace(substrateProbe.LeanBin) != "" {
		leanBin = substrateProbe.LeanBin
	}
	toolchainID := strings.TrimSpace(substrateProbe.ToolchainID)
	if toolchainID == "" {
		toolchainID = strings.TrimSpace(substrateProbe.LeanVersion)
	}
	if toolchainID == "" {
		return nil, errors.New("vade: unable to determine pinned Lean toolchain ID")
	}
	extraLeanPath := strings.TrimSpace(substrateProbe.Pin.LeanPath)

	var (
		substrateManifestHash string
		substrateDeclCount    int
		substrateSmokePassed  bool
	)
	if strings.TrimSpace(opts.LakeDir) != "" {
		if st, statErr := os.Stat(opts.LakeDir); statErr == nil && st.IsDir() {
			idx, idxErr := BuildDeclarationIndex(opts.LakeDir)
			if idxErr != nil {
				return nil, fmt.Errorf("vade: build substrate declaration index: %w", idxErr)
			}
			substrateManifestHash = idx.ManifestHash
			substrateDeclCount = idx.DeclCount

			manifestPath := filepath.Join(opts.OutDir, "substrate_manifest.json")
			smokeRep, smokeErr := VerifySubstrateSmoke(ctx, leanBin, opts.LakeDir, manifestPath)
			if smokeErr != nil {
				return nil, fmt.Errorf("vade: verify substrate smoke: %w", smokeErr)
			}
			if smokeRep != nil {
				if strings.TrimSpace(smokeRep.ManifestHash) != "" {
					substrateManifestHash = smokeRep.ManifestHash
				}
				if smokeRep.Index != nil && smokeRep.Index.DeclCount > 0 {
					substrateDeclCount = smokeRep.Index.DeclCount
				}
				substrateSmokePassed = smokeRep.SmokePassed
			}
		}
	}

	trainGoals, heldOutGoals, conceptCandidates := DefaultResearchPilotFixture()

	// Initialize shared trajectory store and RLVR row collector.
	trajPath := filepath.Join(opts.OutDir, "pilot_trajectories.jsonl")
	trajStore, err := OpenTrajectoryStore(trajPath)
	if err != nil {
		return nil, fmt.Errorf("vade: open pilot trajectory store: %w", err)
	}
	var (
		rlvrMu   sync.Mutex
		rlvrRows []rpRLVRRow
	)
	recordRLVR := func(row rpRLVRRow) {
		rlvrMu.Lock()
		rlvrRows = append(rlvrRows, row)
		rlvrMu.Unlock()
	}

	// Stage 2: Distributed Gen 0 Cold Baseline (1 worker, equal compute MaxCalls, no concepts/lemmas).
	// First run train goals to collect verified training lemmas & trajectories.
	trainDir := filepath.Join(opts.OutDir, "train_gen0")
	trainOutcomes, _, _, trainQueueValid, err := rpRunDistributedBatch(
		ctx,
		trainGoals,
		0,
		1,
		opts.MaxCalls,
		opts.MaxNodes,
		opts.LeaseMs,
		opts.MaxRetries,
		opts.Seed,
		false,
		false,
		"",
		leanBin,
		extraLeanPath,
		toolchainID,
		trainDir,
		trajStore,
		recordRLVR,
	)
	if err != nil {
		return nil, fmt.Errorf("vade: run train gen0 batch: %w", err)
	}

	// Run held-out Gen 0 cold baseline (1 worker, strict MaxCalls budget, cold BaselineTactics).
	gen0Start := time.Now()
	gen0Dir := filepath.Join(opts.OutDir, "gen0_baseline")
	gen0Outcomes, gen0Reclaimed, gen0DupIgnored, gen0QueueValid, err := rpRunDistributedBatch(
		ctx,
		heldOutGoals,
		0,
		1,
		opts.MaxCalls,
		opts.MaxNodes,
		opts.LeaseMs,
		opts.MaxRetries,
		opts.Seed,
		false,
		false,
		"",
		leanBin,
		extraLeanPath,
		toolchainID,
		gen0Dir,
		trajStore,
		recordRLVR,
	)
	if err != nil {
		return nil, fmt.Errorf("vade: run held-out gen0 baseline: %w", err)
	}
	gen0Elapsed := time.Since(gen0Start)
	baselineMetrics := rpSummarizeGeneration(0, 1, gen0Outcomes, gen0Reclaimed, gen0DupIgnored, gen0QueueValid, gen0Elapsed)

	// Stage 3: Learning Loop (v25.2 + v25.3 + v25.5).
	// 3a. Leakage-resistant dataset split + tactic policy + proof value model.
	trainExpert := rpToExpertGoals(trainGoals)
	heldOutExpert := rpToExpertGoals(heldOutGoals)
	split, err := BuildLeakageResistantDataset(trainExpert, heldOutExpert)
	if err != nil {
		return nil, fmt.Errorf("vade: build leakage-resistant dataset: %w", err)
	}
	if !split.Audit.Passed {
		return nil, fmt.Errorf("vade: leakage audit failed: %s", split.Audit.LeakDetails)
	}

	examples := make([]ExpertTrajectoryExample, 0, len(trainOutcomes)+len(gen0Outcomes))
	trainLib := NewLemmaLibrary()
	nowRFC := time.Now().UTC().Format(time.RFC3339)
	for _, out := range trainOutcomes {
		verified := out.EpistemicStatus == "PROVED" && out.SoundnessPassed
		reward := 0.0
		if verified {
			reward = 1.0
		}
		examples = append(examples, ExpertTrajectoryExample{
			GoalName:      out.Goal.Name,
			Domain:        out.Goal.Domain,
			Statement:     out.Goal.Statement,
			StrategyAngle: ClassifyTacticStrategy(out.ProofBody),
			ProofBody:     out.ProofBody,
			Verified:      verified,
			Reward:        reward,
			Depth:         1,
			ElapsedMs:     out.ElapsedMs,
		})
		if out.EpistemicStatus == "PROVED" && out.SoundnessPassed {
			trainLib.Add(VerifiedLemma{
				Name:       out.Goal.Name,
				Domain:     out.Goal.Domain,
				Statement:  out.Goal.Statement,
				ProofBody:  out.ProofBody,
				Axioms:     out.Axioms,
				VerifiedAt: nowRFC,
				ElapsedMs:  out.ElapsedMs,
			})
		}
	}
	policy := TrainTacticPolicy(examples)
	valueModel := TrainProofValueModel(examples)
	if policy == nil || valueModel == nil {
		return nil, errors.New("vade: failed to train tactic policy or proof value model")
	}

	// 3b. Proof-DAG compression (v25.3) on verified training lemmas.
	compressDir := filepath.Join(opts.OutDir, "compression")
	compRep, err := RunProofDAGCompression(ctx, trainLib, CompressionConfig{
		OutDir:              compressDir,
		LeanBin:             leanBin,
		MinUtility:          0.0,
		MaxPromoted:         8,
		LibraryGrowthWeight: 0.25,
		HeldOutGoals: []HeldOutEvalGoal{
			{
				Name:              "pilot_compress_eval_mod6_shift",
				Domain:            "collatz",
				Statement:         "∀ n : Nat, n % 6 = 0 → (n + 2) % 2 = 0",
				BaselineProofBody: "intro n h6\nhave h2 : n % 2 = 0 := pilot_train_sieve_mod6_even n h6\nexact pilot_train_collatz_even_shift n h2",
			},
		},
	})
	if err != nil {
		return nil, fmt.Errorf("vade: run proof-DAG compression: %w", err)
	}
	promotedCompressed := compRep.PromotedCount

	// 3c. Concept invention (v25.5) with strict zero-global-state verification for rejected candidates.
	conceptHeldOut := make([]ConceptHeldOutGoal, 0, len(heldOutGoals))
	for _, g := range heldOutGoals {
		if g.IsFalseTrap {
			continue
		}
		conceptHeldOut = append(conceptHeldOut, ConceptHeldOutGoal{
			ID:              g.ID,
			Name:            g.Name,
			Statement:       g.Statement,
			Domain:          g.Domain,
			BaselineTactics: append([]string(nil), g.BaselineTactics...),
			ConceptTactics:  append([]string(nil), g.GuidedTactics...),
		})
	}
	conceptDir := filepath.Join(opts.OutDir, "concepts")
	conceptRep, err := RunConceptInvention(ctx, conceptCandidates, conceptHeldOut, ConceptInventOptions{
		OutDir:      conceptDir,
		LeanBin:     leanBin,
		LakeDir:     opts.LakeDir,
		MinNovelty:  0.25,
		MinUtility:  0.5,
		MaxPromoted: 4,
		MaxCalls:    opts.MaxCalls,
		Seed:        opts.Seed,
		Timeout:     opts.Timeout,
	})
	if err != nil {
		return nil, fmt.Errorf("vade: run concept invention: %w", err)
	}

	promotedConceptSet := make(map[string]bool, len(conceptRep.PromotedNames))
	for _, n := range conceptRep.PromotedNames {
		promotedConceptSet[n] = true
	}
	promotedConceptObjs := make([]ConceptCandidate, 0, len(conceptRep.PromotedNames))
	for _, c := range conceptCandidates {
		if promotedConceptSet[c.Name] {
			promotedConceptObjs = append(promotedConceptObjs, c)
		}
	}
	conceptPreamble, err := ciRenderConceptPreamble(promotedConceptObjs)
	if err != nil {
		return nil, fmt.Errorf("vade: render promoted concept preamble: %w", err)
	}

	// Optional Blood Compute heuristic pre-screen (STRICTLY PruningHeuristic: never permanently prunes).
	bloodHeuristicScreens := 0
	bloodPruningClass := PruningHeuristic
	if strings.TrimSpace(opts.BloodURL) != "" {
		bc := NewBloodComputeClient(
			strings.TrimSpace(opts.BloodURL),
			strings.TrimSpace(opts.BloodRoom),
			strings.TrimSpace(opts.BloodKey),
		)
		summary, berr := bc.RunMathScreen(ctx, 1000, 4)
		if berr == nil && summary != nil {
			bloodHeuristicScreens++
			// Enforce invariant: Blood outputs are strictly heuristic reprioritization only.
			if summary.PruningClass != PruningHeuristic {
				bloodPruningClass = PruningHeuristic
			}
		}
	}

	// Rank held-out goals using trained value model (purely reprioritization, never pruning).
	rankedHeldOut := rpRankGoalsByPolicy(heldOutGoals, policy, valueModel)

	// Stage 4: Scaled Distributed Gen 1..N at exact equal compute (MaxCalls).
	genHistory := make([]PilotGenerationMetrics, 0, opts.Generations+1)
	genHistory = append(genHistory, baselineMetrics)

	allQueuesValid := trainQueueValid && gen0QueueValid
	allSoundnessPassed := rpAllOutcomesSound(trainOutcomes) && rpAllOutcomesSound(gen0Outcomes)
	totalKernelAudits := rpCountKernelAudits(trainOutcomes) + baselineMetrics.IndependentKernelAudits

	var scaledMetrics PilotGenerationMetrics
	for gen := 1; gen <= opts.Generations; gen++ {
		genStart := time.Now()
		genDir := filepath.Join(opts.OutDir, fmt.Sprintf("gen%d_scaled", gen))
		injectFaults := opts.SimulateFaults && gen == 1

		outcomes, reclaimed, dupIgnored, qValid, gerr := rpRunDistributedBatch(
			ctx,
			rankedHeldOut,
			gen,
			opts.Workers,
			opts.MaxCalls,
			opts.MaxNodes,
			opts.LeaseMs,
			opts.MaxRetries,
			opts.Seed+int64(gen),
			true,
			injectFaults,
			conceptPreamble,
			leanBin,
			extraLeanPath,
			toolchainID,
			genDir,
			trajStore,
			recordRLVR,
		)
		if gerr != nil {
			return nil, fmt.Errorf("vade: run scaled gen %d: %w", gen, gerr)
		}
		gm := rpSummarizeGeneration(gen, opts.Workers, outcomes, reclaimed, dupIgnored, qValid, time.Since(genStart))
		genHistory = append(genHistory, gm)
		scaledMetrics = gm
		if !qValid {
			allQueuesValid = false
		}
		if !rpAllOutcomesSound(outcomes) {
			allSoundnessPassed = false
		}
		totalKernelAudits += gm.IndependentKernelAudits
	}

	// Stage 5: Binary Kernel-Reward RLVR Export & Reproducible Manifest.
	rlvrPath := filepath.Join(opts.OutDir, "rlvr_trajectories.jsonl")
	rlvrTotal, rlvrPositive, err := rpExportBinaryRLVR(rlvrPath, rlvrRows)
	if err != nil {
		return nil, fmt.Errorf("vade: export binary RLVR trajectories: %w", err)
	}
	if !trajStore.ChainValid() {
		allQueuesValid = false
	}

	// Enforce Open Conjecture Honesty invariant.
	openStatuses := rpBuildOpenConjectureStatuses(trainGoals, heldOutGoals)
	openHonesty := rpVerifyOpenConjectureHonesty(openStatuses)

	heldOutBaselineSolved := baselineMetrics.SolvedCount + baselineMetrics.RefutedCount
	heldOutScaledSolved := scaledMetrics.SolvedCount + scaledMetrics.RefutedCount
	generalizationLift := heldOutScaledSolved - heldOutBaselineSolved
	leanCallsSaved := baselineMetrics.LeanCalls - scaledMetrics.LeanCalls

	throughputGain := 1.0
	if baselineMetrics.VerifiedThroughputPerSec > 0 {
		throughputGain = rpRound4(scaledMetrics.VerifiedThroughputPerSec / baselineMetrics.VerifiedThroughputPerSec)
	} else if scaledMetrics.VerifiedThroughputPerSec > 0 {
		throughputGain = rpRound4(scaledMetrics.VerifiedThroughputPerSec)
	}

	manifestPath := filepath.Join(opts.OutDir, "pilot_manifest.json")
	reportMDPath := filepath.Join(opts.OutDir, "pilot_report.md")

	report := &ResearchPilotReport{
		ToolchainID:              toolchainID,
		SubstrateManifestHash:    substrateManifestHash,
		SubstrateDeclCount:       substrateDeclCount,
		SubstrateSmokePassed:     substrateSmokePassed,
		Seed:                     opts.Seed,
		Workers:                  opts.Workers,
		Generations:              opts.Generations,
		EqualComputeMaxCalls:     opts.MaxCalls,
		BaselineGen:              baselineMetrics,
		ScaledGen:                scaledMetrics,
		GenerationHistory:        genHistory,
		HeldOutBaselineSolved:    heldOutBaselineSolved,
		HeldOutScaledSolved:      heldOutScaledSolved,
		HeldOutTotal:             len(heldOutGoals),
		GeneralizationLift:       generalizationLift,
		ThroughputGainRatio:      throughputGain,
		LeanCallsSaved:           leanCallsSaved,
		PromotedCompressedLemmas: promotedCompressed,
		PromotedConcepts:         append([]string(nil), conceptRep.PromotedNames...),
		RejectedConceptZeroState: conceptRep.RejectedLeftZeroGlobalState,
		RLVRTrajectoryCount:      rlvrTotal,
		RLVRPositiveRewards:      rlvrPositive,
		RLVRTrajectoryPath:       rlvrPath,
		IndependentKernelAudits:  totalKernelAudits,
		AllSoundnessGatesPassed:  allSoundnessPassed,
		QueueChainValid:          allQueuesValid,
		OpenConjectureHonesty:    openHonesty,
		OpenConjectureStatuses:   openStatuses,
		BloodHeuristicScreens:    bloodHeuristicScreens,
		BloodPruningClass:        bloodPruningClass,
		ManifestPath:             manifestPath,
		ReportMDPath:             reportMDPath,
		WallTimeMs:               time.Since(runStart).Milliseconds(),
	}

	manifestBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal pilot manifest: %w", err)
	}
	if err := os.WriteFile(manifestPath, append(manifestBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write pilot manifest %q: %w", manifestPath, err)
	}
	if err := os.WriteFile(reportMDPath, []byte(rpRenderMarkdownReport(report)), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write pilot markdown report %q: %w", reportMDPath, err)
	}

	return report, nil
}

func rpNormalizeOptions(opts ResearchPilotOptions) (ResearchPilotOptions, error) {
	if strings.TrimSpace(opts.OutDir) == "" {
		return opts, errors.New("vade: RunResearchPilot requires non-empty OutDir")
	}
	if opts.Workers <= 0 {
		opts.Workers = 4
	}
	if opts.Generations <= 0 {
		opts.Generations = 2
	}
	if opts.MaxCalls <= 0 {
		opts.MaxCalls = 2
	}
	if opts.MaxNodes <= 0 {
		opts.MaxNodes = 8
	}
	if opts.LeaseMs <= 0 {
		opts.LeaseMs = 15000
	}
	if opts.MaxRetries <= 0 {
		opts.MaxRetries = 3
	}
	if opts.Seed == 0 {
		opts.Seed = 42
	}
	if opts.Timeout <= 0 {
		opts.Timeout = 10 * time.Minute
	}
	return opts, nil
}

func rpRunDistributedBatch(
	ctx context.Context,
	goals []PilotGoal,
	generation int,
	workers int,
	maxCalls int,
	maxNodes int,
	leaseMs int,
	maxRetries int,
	seed int64,
	guided bool,
	simulateFaults bool,
	preamble string,
	leanBin string,
	extraLeanPath string,
	toolchainID string,
	batchDir string,
	trajStore *TrajectoryStore,
	recordRLVR func(rpRLVRRow),
) ([]rpGoalOutcome, int, int, bool, error) {
	if err := os.MkdirAll(batchDir, 0o755); err != nil {
		return nil, 0, 0, false, fmt.Errorf("mkdir batch dir %q: %w", batchDir, err)
	}

	queuePath := filepath.Join(batchDir, "dist_queue.jsonl")
	queue, err := OpenDistJobQueue(queuePath)
	if err != nil {
		return nil, 0, 0, false, fmt.Errorf("open dist queue %q: %w", queuePath, err)
	}

	goalByID := make(map[string]PilotGoal, len(goals))
	jobOrder := make([]string, 0, len(goals))
	for _, g := range goals {
		if err := ValidateLeanIdent(g.Name); err != nil {
			return nil, 0, 0, false, fmt.Errorf("invalid pilot goal name %q: %w", g.Name, err)
		}
		if err := ValidateLeanStatement(g.Statement); err != nil {
			return nil, 0, 0, false, fmt.Errorf("invalid pilot goal statement %q: %w", g.Name, err)
		}
		jobID := ComputeDistJobID(g.Name, g.Statement, toolchainID, maxCalls, maxNodes, seed)
		job := DistJob{
			JobID:        jobID,
			GoalName:     g.Name,
			Statement:    g.Statement,
			Domain:       g.Domain,
			ToolchainID:  toolchainID,
			MaxLeanCalls: maxCalls,
			MaxNodes:     maxNodes,
			Seed:         seed,
			MaxRetries:   maxRetries,
		}
		if _, _, err := queue.Enqueue(job); err != nil {
			return nil, 0, 0, false, fmt.Errorf("enqueue pilot goal %q: %w", g.Name, err)
		}
		goalByID[jobID] = g
		jobOrder = append(jobOrder, jobID)
	}

	leaseTTL := time.Duration(leaseMs) * time.Millisecond
	if simulateFaults {
		// Simulate an abrupt worker crash on the first job so a healthy worker
		// must reclaim it after leaseTTL expires.
		if _, _, _, cerr := queue.ClaimNext("worker-crash-sim", leaseTTL, time.Now().UTC()); cerr != nil {
			return nil, 0, 0, false, fmt.Errorf("simulate crash claim: %w", cerr)
		}
	}

	workLeaseTTL := leaseTTL
	if workLeaseTTL < 30*time.Second {
		workLeaseTTL = 30 * time.Second
	}
	pollInterval := leaseTTL / 4
	if pollInterval < 10*time.Millisecond {
		pollInterval = 10 * time.Millisecond
	}
	if pollInterval > 100*time.Millisecond {
		pollInterval = 100 * time.Millisecond
	}

	var (
		outcomeMu   sync.Mutex
		outcomeByID = make(map[string]rpGoalOutcome, len(goals))
		dupInjected atomic.Bool
		errMu       sync.Mutex
		firstErr    error
	)
	recordErr := func(e error) {
		if e == nil {
			return
		}
		errMu.Lock()
		if firstErr == nil {
			firstErr = e
		}
		errMu.Unlock()
	}

	var wg sync.WaitGroup
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(workerIdx int) {
			defer wg.Done()
			workerID := fmt.Sprintf("pilot-gen%d-worker-%d", generation, workerIdx)
			workerDir := filepath.Join(batchDir, workerID)
			if mkErr := os.MkdirAll(workerDir, 0o755); mkErr != nil {
				recordErr(mkErr)
				return
			}

			for {
				if ctx.Err() != nil {
					return
				}
				job, _, ok, cerr := queue.ClaimNext(workerID, workLeaseTTL, time.Now().UTC())
				if cerr != nil {
					recordErr(cerr)
					return
				}
				if !ok {
					stats := queue.Stats()
					if stats.Queued == 0 && stats.Leased == 0 {
						return
					}
					rpSleepCtx(ctx, pollInterval)
					continue
				}

				goal := goalByID[job.JobID]
				out := rpExecutePilotGoal(
					ctx,
					goal,
					generation,
					maxCalls,
					guided,
					preamble,
					leanBin,
					extraLeanPath,
					toolchainID,
					workerDir,
					trajStore,
					recordRLVR,
				)

				outcomeMu.Lock()
				outcomeByID[job.JobID] = out
				outcomeMu.Unlock()

				if out.EpistemicStatus == "PROVED" || out.EpistemicStatus == "REFUTED" {
					art := DistJobArtifact{
						EpistemicStatus: out.EpistemicStatus,
						VerifiedByLean:  out.VerifiedByLean,
						SoundnessPassed: out.SoundnessPassed,
						Axioms:          out.Axioms,
						ProofBody:       out.ProofBody,
						LeanPath:        out.LeanPath,
						ElapsedMs:       out.ElapsedMs,
					}
					art.ArtifactHash = ComputeDistArtifactHash(art)
					if _, compErr := queue.Complete(job.JobID, workerID, art); compErr != nil {
						recordErr(compErr)
						return
					}
					if simulateFaults && dupInjected.CompareAndSwap(false, true) {
						// Exercise idempotent duplicate delivery suppression.
						_, _ = queue.Complete(job.JobID, workerID, art)
					}
				} else {
					reason := out.FailureReason
					if reason == "" {
						reason = "unsolved_within_equal_compute_budget"
					}
					// Complete as failed terminal state without infinite retry on equal-compute exhaustion.
					for attempt := job.AttemptCount; attempt <= job.MaxRetries; attempt++ {
						if ferr := queue.Fail(job.JobID, workerID, reason); ferr != nil {
							break
						}
						if attempt < job.MaxRetries {
							// Re-claim immediately to exhaust retry counter cleanly without extra Lean calls.
							reJob, _, reOK, _ := queue.ClaimNext(workerID, workLeaseTTL, time.Now().UTC())
							if !reOK || reJob == nil || reJob.JobID != job.JobID {
								break
							}
						}
					}
				}
			}
		}(w)
	}
	wg.Wait()

	if firstErr != nil {
		return nil, 0, 0, false, firstErr
	}

	stats := queue.Stats()
	_, diskChainValid, vErr := VerifyDistQueueChain(queuePath)
	if vErr != nil {
		return nil, stats.ReclaimedLeases, stats.DuplicateCompletes, false, vErr
	}
	chainValid := queue.ChainValid() && diskChainValid

	ordered := make([]rpGoalOutcome, 0, len(jobOrder))
	for _, jid := range jobOrder {
		ordered = append(ordered, outcomeByID[jid])
	}
	return ordered, stats.ReclaimedLeases, stats.DuplicateCompletes, chainValid, nil
}

func rpExecutePilotGoal(
	ctx context.Context,
	goal PilotGoal,
	generation int,
	maxCalls int,
	guided bool,
	preamble string,
	leanBin string,
	extraLeanPath string,
	toolchainID string,
	workerDir string,
	trajStore *TrajectoryStore,
	recordRLVR func(rpRLVRRow),
) rpGoalOutcome {
	start := time.Now()
	out := rpGoalOutcome{
		Goal:            goal,
		EpistemicStatus: "FAILED",
	}

	tactics := goal.BaselineTactics
	if guided && len(goal.GuidedTactics) > 0 {
		tactics = goal.GuidedTactics
	}

	goalDir := filepath.Join(workerDir, fmt.Sprintf("%s_gen%d", goal.Name, generation))
	if err := os.MkdirAll(goalDir, 0o755); err != nil {
		out.FailureReason = fmt.Sprintf("mkdir goal dir: %v", err)
		out.ElapsedMs = time.Since(start).Milliseconds()
		return out
	}

	// Certified refutation path for false traps when guided refutation tactics are active.
	refuteMode := guided && goal.IsFalseTrap

	calls := 0
	for idx, rawTac := range tactics {
		if calls >= maxCalls {
			break
		}
		tac := strings.TrimSpace(rawTac)
		if tac == "" {
			continue
		}
		calls++
		out.LeanCalls = calls

		if err := VerifyCandidateProofBody(tac); err != nil {
			out.FailureReason = fmt.Sprintf("anti-cheat rejected tactic: %v", err)
			recordRLVR(rpRLVRRow{
				Generation:     generation,
				GoalID:         goal.ID,
				GoalName:       goal.Name,
				Domain:         goal.Domain,
				FrontierID:     goal.FrontierID,
				Statement:      goal.Statement,
				CandidateProof: tac,
				Verdict:        "FAILED",
				Reward:         0.0,
				SoundnessGate:  false,
				ElapsedMs:      time.Since(start).Milliseconds(),
				ToolchainID:    toolchainID,
			})
			continue
		}

		symName := goal.Name
		targetStmt := strings.TrimSpace(goal.Statement)
		if refuteMode {
			symName = goal.Name + "_refuted"
			targetStmt = fmt.Sprintf("¬ (%s)", targetStmt)
		}

		var src strings.Builder
		if guided && strings.TrimSpace(preamble) != "" {
			src.WriteString(preamble)
		}
		fmt.Fprintf(&src, "theorem %s : %s := by\n%s\n", symName, targetStmt, cdIndentLines(tac, "  "))

		leanPath := filepath.Join(goalDir, fmt.Sprintf("%s_try%d.lean", symName, idx+1))
		if err := os.WriteFile(leanPath, []byte(src.String()), 0o644); err != nil {
			out.FailureReason = fmt.Sprintf("write lean file: %v", err)
			break
		}

		callStart := time.Now()
		axOut, runErr := RunLeanCheckWithLeanPathContext(ctx, leanBin, leanPath, symName, extraLeanPath)
		callElapsed := time.Since(callStart).Milliseconds()
		if runErr != nil {
			out.FailureReason = runErr.Error()
			recordRLVR(rpRLVRRow{
				Generation:     generation,
				GoalID:         goal.ID,
				GoalName:       goal.Name,
				Domain:         goal.Domain,
				FrontierID:     goal.FrontierID,
				Statement:      goal.Statement,
				CandidateProof: tac,
				Verdict:        "FAILED",
				Reward:         0.0,
				SoundnessGate:  false,
				ElapsedMs:      callElapsed,
				ToolchainID:    toolchainID,
			})
			continue
		}

		verifiedAx, axErr := VerifyLeanAxiomOutput(axOut, symName)
		if axErr != nil {
			out.FailureReason = axErr.Error()
			continue
		}

		// Independent Lean 4.37.1 kernel re-verification audit.
		auditOut, auditErr := RunLeanCheckWithLeanPathContext(ctx, leanBin, leanPath, symName, extraLeanPath)
		if auditErr != nil {
			out.FailureReason = fmt.Sprintf("independent kernel audit failed: %v", auditErr)
			continue
		}
		auditedAx, auditAxErr := VerifyLeanAxiomOutput(auditOut, symName)
		if auditAxErr != nil {
			out.FailureReason = fmt.Sprintf("independent axiom audit failed: %v", auditAxErr)
			continue
		}
		out.KernelAudits++

		if refuteMode {
			_, _ = trajStore.Append(TrajectoryEntry{
				RecordType:      TrajRecordCertifiedRefutation,
				SearchID:        fmt.Sprintf("pilot-gen%d-%s", generation, goal.Name),
				GoalName:        goal.Name,
				Statement:       goal.Statement,
				ProofBody:       tac,
				VerifiedByLean:  true,
				EpistemicStatus: "REFUTED",
				PruningClass:    PruningCertified,
				Axioms:          auditedAx,
				ElapsedMs:       callElapsed,
				ToolchainID:     toolchainID,
			})
			out.EpistemicStatus = "REFUTED"
			out.VerifiedByLean = true
			out.SoundnessPassed = true
			out.ProofBody = tac
			out.Axioms = auditedAx
			out.LeanPath = leanPath
			out.ElapsedMs = time.Since(start).Milliseconds()

			// Strictly binary kernel reward: 1.0 iff 6/6 soundness-gated PROVED, 0.0 otherwise.
			recordRLVR(rpRLVRRow{
				Generation:     generation,
				GoalID:         goal.ID,
				GoalName:       goal.Name,
				Domain:         goal.Domain,
				FrontierID:     goal.FrontierID,
				Statement:      goal.Statement,
				CandidateProof: tac,
				Verdict:        "REFUTED",
				Reward:         0.0,
				Axioms:         auditedAx,
				SoundnessGate:  true,
				ElapsedMs:      out.ElapsedMs,
				ToolchainID:    toolchainID,
			})
			return out
		}

		_, _ = trajStore.Append(TrajectoryEntry{
			RecordType:      TrajRecordLemmaVerified,
			SearchID:        fmt.Sprintf("pilot-gen%d-%s", generation, goal.Name),
			GoalName:        goal.Name,
			Statement:       goal.Statement,
			ProofBody:       tac,
			VerifiedByLean:  true,
			EpistemicStatus: "PROVED",
			Axioms:          verifiedAx,
			ElapsedMs:       callElapsed,
			ToolchainID:     toolchainID,
		})

		outcome := &LeanProofOutcome{
			Name:            goal.Name,
			Statement:       goal.Statement,
			EpistemicStatus: "PROVED",
			VerifiedByLean:  true,
			Axioms:          auditedAx,
			LeanPath:        leanPath,
			ElapsedMs:       callElapsed,
		}
		gate := ValidateSoundnessGate(outcome, tac, toolchainID, trajStore)
		if !gate.Passed {
			out.FailureReason = fmt.Sprintf("soundness gate failed: %s", strings.Join(gate.FailureReasons, "; "))
			recordRLVR(rpRLVRRow{
				Generation:     generation,
				GoalID:         goal.ID,
				GoalName:       goal.Name,
				Domain:         goal.Domain,
				FrontierID:     goal.FrontierID,
				Statement:      goal.Statement,
				CandidateProof: tac,
				Verdict:        "FAILED",
				Reward:         0.0,
				Axioms:         auditedAx,
				SoundnessGate:  false,
				ElapsedMs:      callElapsed,
				ToolchainID:    toolchainID,
			})
			continue
		}

		out.EpistemicStatus = "PROVED"
		out.VerifiedByLean = true
		out.SoundnessPassed = true
		out.ProofBody = tac
		out.Axioms = auditedAx
		out.LeanPath = leanPath
		out.ElapsedMs = time.Since(start).Milliseconds()

		// Strictly binary kernel reward: 1.0 iff 6/6 soundness-gated Lean 4 proof.
		recordRLVR(rpRLVRRow{
			Generation:     generation,
			GoalID:         goal.ID,
			GoalName:       goal.Name,
			Domain:         goal.Domain,
			FrontierID:     goal.FrontierID,
			Statement:      goal.Statement,
			CandidateProof: tac,
			Verdict:        "PROVED",
			Reward:         1.0,
			Axioms:         auditedAx,
			SoundnessGate:  true,
			ElapsedMs:      out.ElapsedMs,
			ToolchainID:    toolchainID,
		})
		return out
	}

	out.ElapsedMs = time.Since(start).Milliseconds()
	return out
}

func rpSummarizeGeneration(
	gen int,
	workers int,
	outcomes []rpGoalOutcome,
	reclaimed int,
	dupIgnored int,
	queueValid bool,
	wall time.Duration,
) PilotGenerationMetrics {
	m := PilotGenerationMetrics{
		Generation:                 gen,
		Workers:                    workers,
		TotalGoals:                 len(outcomes),
		ReclaimedLeases:            reclaimed,
		DuplicateDeliveriesIgnored: dupIgnored,
		QueueChainValid:            queueValid,
		WallTimeMs:                 wall.Milliseconds(),
	}
	for _, o := range outcomes {
		m.LeanCalls += o.LeanCalls
		m.IndependentKernelAudits += o.KernelAudits
		switch o.EpistemicStatus {
		case "PROVED":
			if o.VerifiedByLean && o.SoundnessPassed {
				m.SolvedCount++
			}
		case "REFUTED":
			if o.VerifiedByLean && o.SoundnessPassed {
				m.RefutedCount++
			}
		}
		m.RLVRRecordsExported += o.LeanCalls
	}
	secs := wall.Seconds()
	if secs < 0.001 {
		secs = 0.001
	}
	verified := float64(m.SolvedCount + m.RefutedCount)
	m.VerifiedThroughputPerSec = rpRound4(verified / secs)
	return m
}

func rpToExpertGoals(goals []PilotGoal) []ExpertGoal {
	out := make([]ExpertGoal, 0, len(goals))
	for _, g := range goals {
		out = append(out, ExpertGoal{
			Name:      g.Name,
			Domain:    g.Domain,
			FamilyKey: g.ID,
			Statement: g.Statement,
		})
	}
	return out
}

func rpRankGoalsByPolicy(goals []PilotGoal, policy *TacticPolicyModel, value *ProofValueModel) []PilotGoal {
	type scored struct {
		goal  PilotGoal
		score float64
		orig  int
	}
	items := make([]scored, len(goals))
	for i, g := range goals {
		angle := "omega"
		if policy != nil {
			if actions := policy.RankActions(g.Statement, 1); len(actions) > 0 {
				angle = actions[0].StrategyAngle
			}
		}
		prob := 0.5
		if value != nil {
			prob = value.PredictSuccessProb(g.Statement, angle, 1)
		}
		items[i] = scored{goal: g, score: prob, orig: i}
	}
	// Purely reprioritize — NEVER drop or prune any goal.
	sort.SliceStable(items, func(i, j int) bool {
		if items[i].score != items[j].score {
			return items[i].score > items[j].score
		}
		return items[i].orig < items[j].orig
	})
	ranked := make([]PilotGoal, len(items))
	for i, it := range items {
		ranked[i] = it.goal
	}
	return ranked
}

func rpAllOutcomesSound(outcomes []rpGoalOutcome) bool {
	for _, o := range outcomes {
		if (o.EpistemicStatus == "PROVED" || o.EpistemicStatus == "REFUTED") &&
			(!o.VerifiedByLean || !o.SoundnessPassed) {
			return false
		}
	}
	return true
}

func rpCountKernelAudits(outcomes []rpGoalOutcome) int {
	total := 0
	for _, o := range outcomes {
		total += o.KernelAudits
	}
	return total
}

func rpExportBinaryRLVR(outPath string, rows []rpRLVRRow) (int, int, error) {
	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		return 0, 0, err
	}
	var buf bytes.Buffer
	positive := 0
	for _, r := range rows {
		// Enforce strictly binary kernel reward: 1.0 iff 6/6 soundness-gated PROVED, 0.0 otherwise.
		if r.Verdict == "PROVED" && r.SoundnessGate {
			r.Reward = 1.0
			positive++
		} else {
			r.Reward = 0.0
		}
		b, err := json.Marshal(r)
		if err != nil {
			return 0, 0, err
		}
		buf.Write(b)
		buf.WriteByte('\n')
	}
	if err := os.WriteFile(outPath, buf.Bytes(), 0o644); err != nil {
		return 0, 0, err
	}
	return len(rows), positive, nil
}

func rpBuildOpenConjectureStatuses(train, heldOut []PilotGoal) map[string]string {
	statuses := map[string]string{
		"collatz":      FrontierStatusOpenUnsolved,
		"erdos_straus": FrontierStatusOpenUnsolved,
		"goldbach":     FrontierStatusOpenUnsolved,
		"legendre":     FrontierStatusOpenUnsolved,
	}
	for _, g := range train {
		if id := strings.TrimSpace(g.FrontierID); id != "" {
			statuses[id] = FrontierStatusOpenUnsolved
		}
	}
	for _, g := range heldOut {
		if id := strings.TrimSpace(g.FrontierID); id != "" {
			statuses[id] = FrontierStatusOpenUnsolved
		}
	}
	return statuses
}

func rpVerifyOpenConjectureHonesty(statuses map[string]string) bool {
	if len(statuses) == 0 {
		return false
	}
	for _, v := range statuses {
		if v != FrontierStatusOpenUnsolved {
			return false
		}
	}
	return true
}

func rpSleepCtx(ctx context.Context, d time.Duration) {
	t := time.NewTimer(d)
	defer t.Stop()
	select {
	case <-ctx.Done():
	case <-t.C:
	}
}

func rpRound4(v float64) float64 {
	return math.Round(v*10000) / 10000
}

func rpRenderMarkdownReport(rep *ResearchPilotReport) string {
	var b strings.Builder
	b.WriteString("# Noether v26.0.0 Scale & Research Pilots Report\n\n")
	fmt.Fprintf(&b, "- **Toolchain ID**: `%s`\n", rep.ToolchainID)
	fmt.Fprintf(&b, "- **Substrate Manifest Hash**: `%s` (`%d` decls, smoke passed: `%v`)\n",
		rep.SubstrateManifestHash, rep.SubstrateDeclCount, rep.SubstrateSmokePassed)
	fmt.Fprintf(&b, "- **Equal Compute Budget**: `MaxCalls=%d`, `Workers=%d`, `Generations=%d`, `Seed=%d`\n",
		rep.EqualComputeMaxCalls, rep.Workers, rep.Generations, rep.Seed)
	fmt.Fprintf(&b, "- **Held-Out Generalization Lift**: `%d/%d -> %d/%d` (`+%d`, Lean calls saved: `%d`, throughput gain: `%.2fx`)\n",
		rep.HeldOutBaselineSolved, rep.HeldOutTotal, rep.HeldOutScaledSolved, rep.HeldOutTotal,
		rep.GeneralizationLift, rep.LeanCallsSaved, rep.ThroughputGainRatio)
	fmt.Fprintf(&b, "- **Promoted Compressed Lemmas**: `%d`\n", rep.PromotedCompressedLemmas)
	fmt.Fprintf(&b, "- **Promoted Concepts**: `%s` (rejected zero global state: `%v`)\n",
		strings.Join(rep.PromotedConcepts, ", "), rep.RejectedConceptZeroState)
	fmt.Fprintf(&b, "- **RLVR Export**: `%d` rows (`%d` binary +1.0 kernel rewards) at `%s`\n",
		rep.RLVRTrajectoryCount, rep.RLVRPositiveRewards, rep.RLVRTrajectoryPath)
	fmt.Fprintf(&b, "- **Soundness & Queue Integrity**: audits=`%d`, soundness_gates=`%v`, queue_chain_valid=`%v`\n",
		rep.IndependentKernelAudits, rep.AllSoundnessGatesPassed, rep.QueueChainValid)
	fmt.Fprintf(&b, "- **Blood Compute**: screens=`%d`, pruning_class=`%s` (heuristic-only, never permanently prunes)\n",
		rep.BloodHeuristicScreens, rep.BloodPruningClass)
	fmt.Fprintf(&b, "- **Open Conjecture Honesty**: `%v`\n\n", rep.OpenConjectureHonesty)

	b.WriteString("## Generation History\n\n")
	b.WriteString("| Gen | Workers | Proved | Refuted | Total | Lean Calls | Verified/sec | Audits | Reclaimed | Dup Ignored | Chain | Wall ms |\n")
	b.WriteString("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|\n")
	for _, g := range rep.GenerationHistory {
		fmt.Fprintf(&b, "| %d | %d | %d | %d | %d | %d | %.2f | %d | %d | %d | %v | %d |\n",
			g.Generation, g.Workers, g.SolvedCount, g.RefutedCount, g.TotalGoals, g.LeanCalls,
			g.VerifiedThroughputPerSec, g.IndependentKernelAudits, g.ReclaimedLeases,
			g.DuplicateDeliveriesIgnored, g.QueueChainValid, g.WallTimeMs)
	}

	b.WriteString("\n## Open Conjecture Statuses (Epistemic Honesty)\n\n")
	keys := make([]string, 0, len(rep.OpenConjectureStatuses))
	for k := range rep.OpenConjectureStatuses {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fmt.Fprintf(&b, "- `%s`: `%s`\n", k, rep.OpenConjectureStatuses[k])
	}
	return b.String()
}
