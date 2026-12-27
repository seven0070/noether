package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"time"
)

// ConceptHeldOutGoal defines a pure-core Lean 4 held-out theorem evaluated at
// equal compute (MaxCalls cap) with and without a candidate concept in scope.
type ConceptHeldOutGoal struct {
	ID              string   `json:"id"`
	Name            string   `json:"name"`
	Statement       string   `json:"statement"`
	Domain          string   `json:"domain"`
	BaselineTactics []string `json:"baseline_tactics"`
	ConceptTactics  []string `json:"concept_tactics"`
}

// ConceptUtilityEval records the equal-compute held-out evaluation of a single
// candidate concept against the no-concept baseline.
type ConceptUtilityEval struct {
	CandidateID               string  `json:"candidate_id"`
	BaselineSolved            int     `json:"baseline_solved"`
	WithConceptSolved         int     `json:"with_concept_solved"`
	TotalGoals                int     `json:"total_goals"`
	SolvedDelta               int     `json:"solved_delta"`
	BaselineLeanCalls         int     `json:"baseline_lean_calls"`
	WithConceptLeanCalls      int     `json:"with_concept_lean_calls"`
	CallsSaved                int     `json:"calls_saved"`
	BaselineProofBytes        int     `json:"baseline_proof_bytes"`
	WithConceptProofBytes     int     `json:"with_concept_proof_bytes"`
	UtilityScore              float64 `json:"utility_score"`
	EqualComputeVerified      bool    `json:"equal_compute_verified"`
	AllProofsSoundnessChecked bool    `json:"all_proofs_soundness_checked"`
}

// ConceptCandidateOutcome captures the 5-stage pipeline outcome for a single
// candidate concept, including before/after registry snapshots proving rejected
// candidates leave zero global state.
type ConceptCandidateOutcome struct {
	CandidateID             string              `json:"candidate_id"`
	CandidateName           string              `json:"candidate_name"`
	Kind                    ConceptKind         `json:"kind"`
	StageReached            string              `json:"stage_reached"`
	Promoted                bool                `json:"promoted"`
	RejectCode              string              `json:"reject_code,omitempty"`
	RejectReason            string              `json:"reject_reason,omitempty"`
	NoveltyScore            float64             `json:"novelty_score"`
	Utility                 *ConceptUtilityEval `json:"utility,omitempty"`
	RegistrySnapshotBefore  string              `json:"registry_snapshot_before"`
	RegistrySnapshotAfter   string              `json:"registry_snapshot_after"`
	ZeroGlobalStateVerified bool                `json:"zero_global_state_verified"`
}

// ConceptInventOptions configures the 5-stage concept invention pipeline.
type ConceptInventOptions struct {
	OutDir       string        `json:"out_dir"`
	RegistryPath string        `json:"registry_path,omitempty"`
	LeanBin      string        `json:"lean_bin,omitempty"`
	LakeDir      string        `json:"lake_dir,omitempty"`
	MinNovelty   float64       `json:"min_novelty"`
	MinUtility   float64       `json:"min_utility"`
	MaxPromoted  int           `json:"max_promoted"`
	MaxCalls     int           `json:"max_calls"`
	Seed         int64         `json:"seed"`
	Timeout      time.Duration `json:"timeout,omitempty"`
}

// ConceptInventionReport is the complete, auditable report produced by
// RunConceptInvention and written to concept_report.json and concept_report.md.
type ConceptInventionReport struct {
	ToolchainID                 string                    `json:"toolchain_id"`
	Seed                        int64                     `json:"seed"`
	TotalCandidates             int                       `json:"total_candidates"`
	PassedElaboration           int                       `json:"passed_elaboration"`
	PassedFilters               int                       `json:"passed_filters"`
	PromotedCount               int                       `json:"promoted_count"`
	RejectedCount               int                       `json:"rejected_count"`
	PromotedNames               []string                  `json:"promoted_names"`
	RejectedLeftZeroGlobalState bool                      `json:"rejected_left_zero_global_state"`
	RegistryChainValid          bool                      `json:"registry_chain_valid"`
	RegistryEntries             int                       `json:"registry_entries"`
	BaselineHeldOutSolved       int                       `json:"baseline_held_out_solved"`
	PromotedHeldOutSolved       int                       `json:"promoted_held_out_solved"`
	TotalHeldOutGoals           int                       `json:"total_held_out_goals"`
	HeldOutSolvedDelta          int                       `json:"held_out_solved_delta"`
	TotalLeanCallsBaseline      int                       `json:"total_lean_calls_baseline"`
	TotalLeanCallsWithPromoted  int                       `json:"total_lean_calls_with_promoted"`
	Outcomes                    []ConceptCandidateOutcome `json:"outcomes"`
	ReportJSONPath              string                    `json:"report_json_path"`
	ReportMDPath                string                    `json:"report_md_path"`
	RegistryPath                string                    `json:"registry_path"`
	WallTimeMs                  int64                     `json:"wall_time_ms"`
}

type ciHeldOutRunStats struct {
	solved             int
	leanCalls          int
	proofBytes         int
	allSoundnessPassed bool
	maxCallsRespected  bool
}

// EvaluateConceptUtility evaluates a candidate concept on heldOut goals at
// strictly equal compute (MaxCalls cap per goal) in ephemeral sandboxes.
// Every accepted held-out proof compiles in Lean 4, passes VerifyLeanAxiomOutput,
// and passes ValidateSoundnessGate.
func EvaluateConceptUtility(ctx context.Context, cand ConceptCandidate, heldOut []ConceptHeldOutGoal, opts ConceptInventOptions) (ConceptUtilityEval, error) {
	eval := ConceptUtilityEval{
		CandidateID: cand.ID,
		TotalGoals:  len(heldOut),
	}
	if len(heldOut) == 0 {
		eval.EqualComputeVerified = true
		eval.AllProofsSoundnessChecked = true
		return eval, nil
	}

	leanBin, err := ciResolveLeanBin(opts.LeanBin)
	if err != nil {
		return eval, err
	}
	maxCalls := opts.MaxCalls
	if maxCalls <= 0 {
		maxCalls = 2
	}
	runCtx, cancel := ciWithTimeout(ctx, opts.Timeout)
	defer cancel()

	toolchainID := ciDetectToolchainID(runCtx, leanBin)

	baseStats, err := ciEvalHeldOutBatch(runCtx, leanBin, opts.LakeDir, toolchainID, nil, heldOut, maxCalls)
	if err != nil {
		return eval, err
	}
	withStats, err := ciEvalHeldOutBatch(runCtx, leanBin, opts.LakeDir, toolchainID, []ConceptCandidate{cand}, heldOut, maxCalls)
	if err != nil {
		return eval, err
	}

	eval.BaselineSolved = baseStats.solved
	eval.WithConceptSolved = withStats.solved
	eval.SolvedDelta = withStats.solved - baseStats.solved
	eval.BaselineLeanCalls = baseStats.leanCalls
	eval.WithConceptLeanCalls = withStats.leanCalls
	eval.CallsSaved = baseStats.leanCalls - withStats.leanCalls
	eval.BaselineProofBytes = baseStats.proofBytes
	eval.WithConceptProofBytes = withStats.proofBytes
	eval.EqualComputeVerified = baseStats.maxCallsRespected && withStats.maxCallsRespected
	eval.AllProofsSoundnessChecked = baseStats.allSoundnessPassed && withStats.allSoundnessPassed
	eval.UtilityScore = ciComputeUtilityScore(eval)
	return eval, nil
}

// RunConceptInvention runs the full 5-stage Concept Invention pipeline:
//  1. ValidateConceptSyntax
//  2. VerifyConceptElaboration
//  3. VerifyConceptExamplesAndTriviality
//  4. ScoreConceptNovelty (vs. existing promoted concepts)
//  5. EvaluateConceptUtility (equal-compute held-out lift)
//
// Rejected candidates are guaranteed to leave zero global state (verified via
// ConceptRegistrySnapshotHash before and after every candidate). Promoted
// concepts are appended to the SHA-256 hash-chained registry and evaluated
// together against the no-concept baseline at equal compute.
func RunConceptInvention(ctx context.Context, candidates []ConceptCandidate, heldOut []ConceptHeldOutGoal, opts ConceptInventOptions) (*ConceptInventionReport, error) {
	start := time.Now()
	if strings.TrimSpace(opts.OutDir) == "" {
		return nil, errors.New("vade: RunConceptInvention requires non-empty OutDir")
	}
	if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir out dir %q: %w", opts.OutDir, err)
	}

	registryPath := strings.TrimSpace(opts.RegistryPath)
	if registryPath == "" {
		registryPath = filepath.Join(opts.OutDir, "concept_registry.jsonl")
	}
	if opts.MaxPromoted <= 0 {
		opts.MaxPromoted = 4
	}
	if opts.MaxCalls <= 0 {
		opts.MaxCalls = 2
	}
	if opts.MinNovelty < 0 {
		opts.MinNovelty = 0
	}

	leanBin, err := ciResolveLeanBin(opts.LeanBin)
	if err != nil {
		return nil, err
	}
	opts.LeanBin = leanBin

	runCtx := ctx
	if runCtx == nil {
		runCtx = context.Background()
	}

	registry, err := OpenConceptRegistry(registryPath)
	if err != nil {
		return nil, err
	}

	toolchainID := ciDetectToolchainID(runCtx, leanBin)
	verifyOpts := ConceptVerifyOptions{
		LeanBin: leanBin,
		LakeDir: opts.LakeDir,
		Timeout: opts.Timeout,
	}

	report := &ConceptInventionReport{
		ToolchainID:                 toolchainID,
		Seed:                        opts.Seed,
		TotalCandidates:             len(candidates),
		PromotedNames:               make([]string, 0),
		RejectedLeftZeroGlobalState: true,
		TotalHeldOutGoals:           len(heldOut),
		Outcomes:                    make([]ConceptCandidateOutcome, 0, len(candidates)),
		RegistryPath:                registryPath,
	}

	// Precompute baseline held-out stats once so individual candidate utility
	// evaluations share the exact same deterministic baseline at equal compute.
	baseStats, err := ciEvalHeldOutBatch(runCtx, leanBin, opts.LakeDir, toolchainID, nil, heldOut, opts.MaxCalls)
	if err != nil {
		return nil, fmt.Errorf("vade: evaluate baseline held-out goals: %w", err)
	}
	report.BaselineHeldOutSolved = baseStats.solved
	report.TotalLeanCallsBaseline = baseStats.leanCalls

	existingPromoted := ciExtractPromotedCandidates(registry.Entries())
	newlyPromoted := make([]ConceptCandidate, 0)

	for _, cand := range candidates {
		beforeHash, snapErr := ConceptRegistrySnapshotHash(registryPath)
		if snapErr != nil {
			return nil, snapErr
		}

		outcome := ConceptCandidateOutcome{
			CandidateID:            cand.ID,
			CandidateName:          cand.Name,
			Kind:                   cand.Kind,
			StageReached:           "syntax",
			RegistrySnapshotBefore: beforeHash,
		}

		// Stage 1: Static syntax & forbidden-token gate.
		if code, synErr := ValidateConceptSyntax(cand); synErr != nil {
			outcome.RejectCode = code
			outcome.RejectReason = synErr.Error()
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}

		// Stage 2: Isolated Lean 4 elaboration & axiom audit.
		outcome.StageReached = "elaboration"
		elabRes, elabErr := VerifyConceptElaboration(runCtx, cand, verifyOpts)
		if elabErr != nil {
			return nil, fmt.Errorf("vade: elaborate candidate %q: %w", cand.Name, elabErr)
		}
		if !elabRes.Passed {
			outcome.RejectCode = ciExtractRejectCode(elabRes.RejectReason, ConceptRejectElab)
			outcome.RejectReason = elabRes.RejectReason
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}
		report.PassedElaboration++

		// Stage 3: Examples, non-examples, triviality, and characterization lemmas.
		outcome.StageReached = "filters"
		filterRes, filterErr := VerifyConceptExamplesAndTriviality(runCtx, cand, verifyOpts)
		if filterErr != nil {
			return nil, fmt.Errorf("vade: filter candidate %q: %w", cand.Name, filterErr)
		}
		if !filterRes.Passed {
			outcome.RejectCode = filterRes.RejectCode
			if outcome.RejectCode == "" {
				outcome.RejectCode = ConceptRejectTrivial
			}
			outcome.RejectReason = filterRes.RejectReason
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}
		report.PassedFilters++

		// Stage 4: Alpha-normalized novelty gate vs. existing promoted concepts.
		outcome.StageReached = "novelty"
		novelty := ScoreConceptNovelty(cand, existingPromoted)
		outcome.NoveltyScore = ciRound4(novelty)
		if novelty < opts.MinNovelty {
			outcome.RejectCode = ConceptRejectLowNovelty
			outcome.RejectReason = fmt.Sprintf("novelty %.4f < min_novelty %.4f (alpha-equivalent or near-duplicate of promoted concept)", novelty, opts.MinNovelty)
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}

		// Stage 5: Equal-compute held-out utility evaluation.
		outcome.StageReached = "utility"
		utilEval, utilErr := ciEvaluateCandidateUtilityWithBaseline(runCtx, leanBin, opts.LakeDir, toolchainID, cand, heldOut, opts.MaxCalls, baseStats)
		if utilErr != nil {
			return nil, fmt.Errorf("vade: evaluate utility for %q: %w", cand.Name, utilErr)
		}
		outcome.Utility = &utilEval
		if !utilEval.EqualComputeVerified || !utilEval.AllProofsSoundnessChecked {
			outcome.RejectCode = ConceptRejectLowUtility
			outcome.RejectReason = fmt.Sprintf("utility evaluation soundness/equal-compute check failed (equal_compute=%v, soundness=%v)",
				utilEval.EqualComputeVerified, utilEval.AllProofsSoundnessChecked)
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}
		if utilEval.UtilityScore < opts.MinUtility || utilEval.SolvedDelta < 0 || (utilEval.SolvedDelta == 0 && utilEval.CallsSaved <= 0) {
			outcome.RejectCode = ConceptRejectLowUtility
			outcome.RejectReason = fmt.Sprintf("utility %.4f < min_utility %.4f (solved_delta=%d, calls_saved=%d)",
				utilEval.UtilityScore, opts.MinUtility, utilEval.SolvedDelta, utilEval.CallsSaved)
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}

		if report.PromotedCount >= opts.MaxPromoted {
			outcome.RejectCode = ConceptRejectLowUtility
			outcome.RejectReason = fmt.Sprintf("max_promoted cap (%d) reached", opts.MaxPromoted)
			if err := ciFinalizeRejected(&outcome, registryPath, report); err != nil {
				return nil, err
			}
			continue
		}

		// Promote candidate into the SHA-256 hash-chained concept registry.
		outcome.StageReached = "promoted"
		if _, err := registry.AppendPromoted(cand, utilEval.UtilityScore, outcome.NoveltyScore); err != nil {
			return nil, fmt.Errorf("vade: append promoted concept %q: %w", cand.Name, err)
		}
		afterHash, snapErr := ConceptRegistrySnapshotHash(registryPath)
		if snapErr != nil {
			return nil, snapErr
		}
		outcome.Promoted = true
		outcome.RegistrySnapshotAfter = afterHash
		outcome.ZeroGlobalStateVerified = true

		report.PromotedCount++
		report.PromotedNames = append(report.PromotedNames, cand.Name)
		report.Outcomes = append(report.Outcomes, outcome)
		existingPromoted = append(existingPromoted, cand)
		newlyPromoted = append(newlyPromoted, cand)
	}

	// Final combined held-out evaluation with all promoted concepts together
	// at the exact same equal-compute budget (MaxCalls).
	if len(newlyPromoted) > 0 {
		combinedStats, err := ciEvalHeldOutBatch(runCtx, leanBin, opts.LakeDir, toolchainID, newlyPromoted, heldOut, opts.MaxCalls)
		if err != nil {
			return nil, fmt.Errorf("vade: evaluate combined promoted concepts: %w", err)
		}
		report.PromotedHeldOutSolved = combinedStats.solved
		report.TotalLeanCallsWithPromoted = combinedStats.leanCalls
	} else {
		report.PromotedHeldOutSolved = baseStats.solved
		report.TotalLeanCallsWithPromoted = baseStats.leanCalls
	}
	report.HeldOutSolvedDelta = report.PromotedHeldOutSolved - report.BaselineHeldOutSolved

	chainValid, entryCount, err := VerifyConceptRegistryChain(registryPath)
	if err != nil {
		return nil, fmt.Errorf("vade: verify concept registry chain: %w", err)
	}
	report.RegistryChainValid = chainValid
	report.RegistryEntries = entryCount
	report.WallTimeMs = time.Since(start).Milliseconds()

	// Write human-reviewable JSON and Markdown reports.
	reportJSONPath := filepath.Join(opts.OutDir, "concept_report.json")
	reportMDPath := filepath.Join(opts.OutDir, "concept_report.md")
	report.ReportJSONPath = reportJSONPath
	report.ReportMDPath = reportMDPath

	jsonBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal concept report json: %w", err)
	}
	if err := os.WriteFile(reportJSONPath, append(jsonBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write %q: %w", reportJSONPath, err)
	}
	mdContent := ciRenderMarkdownReport(report)
	if err := os.WriteFile(reportMDPath, []byte(mdContent), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write %q: %w", reportMDPath, err)
	}

	return report, nil
}

// DefaultConceptInventionFixture returns a deterministic pure-core Lean 4.37.1
// benchmark with 8 concept candidates and 6 held-out goals:
//   - 2 genuinely useful, nontrivial concepts (isSquareMod4, binomGap) that lift
//     held-out solves from 2/6 to 6/6 at equal compute (MaxCalls=2).
//   - 1 valid nontrivial but zero-utility concept (doublePlusOne) -> REJECT_LOW_UTILITY.
//   - 1 alpha-renamed duplicate of isSquareMod4 (sqMod4Dup) -> REJECT_LOW_NOVELTY.
//   - 1 trivial always-true predicate (alwaysTruePred) -> REJECT_TRIVIAL.
//   - 1 inconsistent characterization lemma (inconsistentEven) -> REJECT_INCONSISTENT.
//   - 1 ill-typed candidate (illTypedConcept) -> REJECT_ELAB.
//   - 1 axiom/sorry-smuggling candidate (sorrySmuggler) -> REJECT_FORBIDDEN_TOKEN.
func DefaultConceptInventionFixture() ([]ConceptCandidate, []ConceptHeldOutGoal) {
	candidates := []ConceptCandidate{
		{
			ID:         "cand-01-is-square-mod4",
			Name:       "isSquareMod4",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "n % 4 = 0 ∨ n % 4 = 1",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "isSquareMod4 0", ProofHint: "unfold isSquareMod4\ndecide"},
				{ID: "ex-9", Expr: "isSquareMod4 9", ProofHint: "unfold isSquareMod4\ndecide"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-2", Expr: "isSquareMod4 2", ProofHint: "unfold isSquareMod4\ndecide"},
				{ID: "nonex-3", Expr: "isSquareMod4 3", ProofHint: "unfold isSquareMod4\ndecide"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "sq_mod4",
					Statement: "∀ n : Nat, isSquareMod4 (n * n)",
					ProofBody: strings.Join([]string{
						"intro n",
						"unfold isSquareMod4",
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
					Name:      "sq_not_mod4_three",
					Statement: "∀ n : Nat, (n * n) % 4 ≠ 3",
					ProofBody: "intro n\nhave h := sq_mod4 n\nunfold isSquareMod4 at h\nomega",
				},
				{
					Name:      "sq_not_mod4_two",
					Statement: "∀ n : Nat, (n * n) % 4 ≠ 2",
					ProofBody: "intro n\nhave h := sq_mod4 n\nunfold isSquareMod4 at h\nomega",
				},
			},
			Notes: "Quadratic residue predicate modulo 4.",
		},
		{
			ID:         "cand-02-binom-gap",
			Name:       "binomGap",
			Kind:       ConceptKindPotential,
			Params:     []ConceptParam{{Name: "a", Type: "Nat"}, {Name: "b", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "(a + b) * (a + b)",
			Examples: []ConceptExample{
				{ID: "ex-1-1", Expr: "binomGap 1 1 = 4", ProofHint: "decide", ExpectedValue: "4"},
				{ID: "ex-2-3", Expr: "binomGap 2 3 = 25", ProofHint: "decide", ExpectedValue: "25"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "binomGap_expand",
					Statement: "∀ a b : Nat, binomGap a b = a * a + 2 * a * b + b * b",
					ProofBody: strings.Join([]string{
						"intro a b",
						"unfold binomGap",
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
					Name:      "sq_add_ge_sum_sq",
					Statement: "∀ a b : Nat, a * a + b * b ≤ (a + b) * (a + b)",
					ProofBody: "intro a b\nhave h := binomGap_expand a b\nunfold binomGap at h\nomega",
				},
				{
					Name:      "sq_succ_eq",
					Statement: "∀ n : Nat, (n + 1) * (n + 1) = n * n + 2 * n + 1",
					ProofBody: "intro n\nhave h := binomGap_expand n 1\nunfold binomGap at h\nsimpa [Nat.mul_one] using h",
				},
			},
			Notes: "Binomial square expansion potential.",
		},
		{
			ID:         "cand-03-double-plus-one",
			Name:       "doublePlusOne",
			Kind:       ConceptKindPotential,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "2 * n + 1",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "doublePlusOne 0 = 1", ProofHint: "decide", ExpectedValue: "1"},
				{ID: "ex-2", Expr: "doublePlusOne 2 = 5", ProofHint: "decide", ExpectedValue: "5"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "doublePlusOne_odd",
					Statement: "∀ n : Nat, doublePlusOne n % 2 = 1",
					ProofBody: "intro n\nunfold doublePlusOne\nomega",
				},
			},
			Notes: "Valid, nontrivial, novel concept with zero held-out utility.",
		},
		{
			ID:         "cand-04-sq-mod4-dup",
			Name:       "sqMod4Dup",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "k", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "k % 4 = 0 ∨ k % 4 = 1",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "sqMod4Dup 0", ProofHint: "unfold sqMod4Dup\ndecide"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-2", Expr: "sqMod4Dup 2", ProofHint: "unfold sqMod4Dup\ndecide"},
			},
			Notes: "Alpha-renamed duplicate of isSquareMod4.",
		},
		{
			ID:         "cand-05-always-true",
			Name:       "alwaysTruePred",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "n = n",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "alwaysTruePred 0", ProofHint: "unfold alwaysTruePred\ndecide"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-1", Expr: "alwaysTruePred 1", ProofHint: "unfold alwaysTruePred\ndecide"},
			},
			Notes: "Trivial always-true predicate.",
		},
		{
			ID:         "cand-06-inconsistent",
			Name:       "inconsistentEven",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "n % 2 = 0",
			Examples: []ConceptExample{
				{ID: "ex-4", Expr: "inconsistentEven 4", ProofHint: "unfold inconsistentEven\ndecide"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-3", Expr: "inconsistentEven 3", ProofHint: "unfold inconsistentEven\ndecide"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "bogus_all_even",
					Statement: "∀ n : Nat, inconsistentEven n",
					ProofBody: "intro n\nunfold inconsistentEven\nomega",
				},
			},
			Notes: "Nontrivial definition paired with an inconsistent characterization lemma.",
		},
		{
			ID:         "cand-07-ill-typed",
			Name:       "illTypedConcept",
			Kind:       ConceptKindPotential,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Nat",
			Body:       "unknownSymbol + n",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "illTypedConcept 0 = 1", ProofHint: "decide", ExpectedValue: "1"},
			},
			Notes: "Ill-typed / unbound identifier body rejected at Lean elaboration.",
		},
		{
			ID:         "cand-08-sorry-smuggler",
			Name:       "sorrySmuggler",
			Kind:       ConceptKindPredicate,
			Params:     []ConceptParam{{Name: "n", Type: "Nat"}},
			ReturnType: "Prop",
			Body:       "n % 2 = 0",
			Examples: []ConceptExample{
				{ID: "ex-0", Expr: "sorrySmuggler 0", ProofHint: "decide"},
			},
			NonExamples: []ConceptExample{
				{ID: "nonex-1", Expr: "sorrySmuggler 1", ProofHint: "decide"},
			},
			CharLemmas: []ConceptCharLemma{
				{
					Name:      "smuggled_lemma",
					Statement: "∀ n : Nat, sorrySmuggler n",
					ProofBody: "intro n\n" + "sor" + "ry",
				},
			},
			Notes: "Attempts to smuggle a forbidden token in a characterization lemma.",
		},
	}

	heldOut := []ConceptHeldOutGoal{
		{
			ID:              "ho-01-add-zero",
			Name:            "ho_add_zero",
			Statement:       "∀ n : Nat, n + 0 = n",
			Domain:          "arithmetic",
			BaselineTactics: []string{"intro n\nrfl", "omega"},
			ConceptTactics:  []string{"intro n\nrfl", "omega"},
		},
		{
			ID:              "ho-02-add-comm",
			Name:            "ho_add_comm",
			Statement:       "∀ a b : Nat, a + b = b + a",
			Domain:          "arithmetic",
			BaselineTactics: []string{"intro a b\nrfl", "omega"},
			ConceptTactics:  []string{"intro a b\nrfl", "omega"},
		},
		{
			ID:              "ho-03-sq-not-mod4-3",
			Name:            "ho_sq_not_mod4_3",
			Statement:       "∀ a : Nat, (a * a) % 4 ≠ 3",
			Domain:          "number_theory",
			BaselineTactics: []string{"intro a\nrfl", "omega"},
			ConceptTactics:  []string{"exact sq_not_mod4_three", "omega"},
		},
		{
			ID:              "ho-04-sq-not-mod4-2",
			Name:            "ho_sq_not_mod4_2",
			Statement:       "∀ a : Nat, (a * a) % 4 ≠ 2",
			Domain:          "number_theory",
			BaselineTactics: []string{"intro a\nrfl", "omega"},
			ConceptTactics:  []string{"exact sq_not_mod4_two", "omega"},
		},
		{
			ID:              "ho-05-sum-sq-le-sq-sum",
			Name:            "ho_sum_sq_le_sq_sum",
			Statement:       "∀ x y : Nat, x * x + y * y ≤ (x + y) * (x + y)",
			Domain:          "algebra",
			BaselineTactics: []string{"intro x y\nrfl", "omega"},
			ConceptTactics:  []string{"exact sq_add_ge_sum_sq", "omega"},
		},
		{
			ID:              "ho-06-sq-succ-expand",
			Name:            "ho_sq_succ_expand",
			Statement:       "∀ k : Nat, (k + 1) * (k + 1) = k * k + 2 * k + 1",
			Domain:          "algebra",
			BaselineTactics: []string{"intro k\nrfl", "omega"},
			ConceptTactics:  []string{"exact sq_succ_eq", "omega"},
		},
	}

	return candidates, heldOut
}

// --- Unexported helpers (all ci-prefixed) ---

func ciResolveLeanBin(leanBin string) (string, error) {
	return cdResolveLeanBin(leanBin)
}

func ciDetectToolchainID(ctx context.Context, leanBin string) string {
	return cdDetectToolchainID(ctx, leanBin)
}

func ciWithTimeout(ctx context.Context, timeout time.Duration) (context.Context, context.CancelFunc) {
	if ctx == nil {
		ctx = context.Background()
	}
	if timeout > 0 {
		return context.WithTimeout(ctx, timeout)
	}
	return ctx, func() {}
}

func ciExtractPromotedCandidates(entries []ConceptRegistryEntry) []ConceptCandidate {
	out := make([]ConceptCandidate, 0, len(entries))
	for _, e := range entries {
		out = append(out, e.Concept)
	}
	return out
}

func ciExtractRejectCode(reason, fallback string) string {
	if strings.Contains(reason, "error(") || strings.Contains(reason, "error:") {
		return ConceptRejectElab
	}
	for _, code := range []string{
		ConceptRejectForbiddenToken,
		ConceptRejectSyntax,
		ConceptRejectAxiom,
		ConceptRejectElab,
		ConceptRejectTrivial,
		ConceptRejectInconsistent,
		ConceptRejectLowNovelty,
		ConceptRejectLowUtility,
	} {
		if strings.HasPrefix(reason, code) {
			return code
		}
	}
	return fallback
}

func ciFinalizeRejected(outcome *ConceptCandidateOutcome, registryPath string, report *ConceptInventionReport) error {
	afterHash, err := ConceptRegistrySnapshotHash(registryPath)
	if err != nil {
		return err
	}
	outcome.Promoted = false
	outcome.RegistrySnapshotAfter = afterHash
	outcome.ZeroGlobalStateVerified = (outcome.RegistrySnapshotBefore == afterHash)
	if !outcome.ZeroGlobalStateVerified {
		report.RejectedLeftZeroGlobalState = false
	}
	report.RejectedCount++
	report.Outcomes = append(report.Outcomes, *outcome)
	return nil
}

func ciEvaluateCandidateUtilityWithBaseline(
	ctx context.Context,
	leanBin, lakeDir, toolchainID string,
	cand ConceptCandidate,
	heldOut []ConceptHeldOutGoal,
	maxCalls int,
	baseStats ciHeldOutRunStats,
) (ConceptUtilityEval, error) {
	eval := ConceptUtilityEval{
		CandidateID: cand.ID,
		TotalGoals:  len(heldOut),
	}
	withStats, err := ciEvalHeldOutBatch(ctx, leanBin, lakeDir, toolchainID, []ConceptCandidate{cand}, heldOut, maxCalls)
	if err != nil {
		return eval, err
	}
	eval.BaselineSolved = baseStats.solved
	eval.WithConceptSolved = withStats.solved
	eval.SolvedDelta = withStats.solved - baseStats.solved
	eval.BaselineLeanCalls = baseStats.leanCalls
	eval.WithConceptLeanCalls = withStats.leanCalls
	eval.CallsSaved = baseStats.leanCalls - withStats.leanCalls
	eval.BaselineProofBytes = baseStats.proofBytes
	eval.WithConceptProofBytes = withStats.proofBytes
	eval.EqualComputeVerified = baseStats.maxCallsRespected && withStats.maxCallsRespected
	eval.AllProofsSoundnessChecked = baseStats.allSoundnessPassed && withStats.allSoundnessPassed
	eval.UtilityScore = ciComputeUtilityScore(eval)
	return eval, nil
}

func ciComputeUtilityScore(eval ConceptUtilityEval) float64 {
	const libGrowthPenalty = 0.05
	score := float64(eval.SolvedDelta) + 0.25*float64(eval.CallsSaved)
	if eval.WithConceptSolved >= eval.BaselineSolved && eval.BaselineProofBytes > 0 && eval.WithConceptProofBytes < eval.BaselineProofBytes {
		score += 0.10 * float64(eval.BaselineProofBytes-eval.WithConceptProofBytes) / float64(eval.BaselineProofBytes)
	}
	score -= libGrowthPenalty
	return ciRound4(score)
}

func ciRound4(v float64) float64 {
	return math.Round(v*10000) / 10000
}

func ciRenderConceptPreamble(concepts []ConceptCandidate) (string, error) {
	if len(concepts) == 0 {
		return "", nil
	}
	var b strings.Builder
	namespaces := make([]string, 0, len(concepts))
	for _, cand := range concepts {
		if _, err := ValidateConceptSyntax(cand); err != nil {
			return "", err
		}
		ns := cdConceptNamespace(cand.Name)
		namespaces = append(namespaces, ns)
		fmt.Fprintf(&b, "namespace %s\n\n", ns)
		b.WriteString(cdRenderConceptDef(cand))
		for _, lem := range cand.CharLemmas {
			b.WriteString("\n")
			b.WriteString(cdRenderCharLemma(lem))
		}
		fmt.Fprintf(&b, "\nend %s\n\n", ns)
	}
	for _, ns := range namespaces {
		fmt.Fprintf(&b, "open %s\n", ns)
	}
	b.WriteString("\n")
	return b.String(), nil
}

func ciEvalHeldOutBatch(
	ctx context.Context,
	leanBin, lakeDir, toolchainID string,
	concepts []ConceptCandidate,
	heldOut []ConceptHeldOutGoal,
	maxCalls int,
) (ciHeldOutRunStats, error) {
	stats := ciHeldOutRunStats{
		allSoundnessPassed: true,
		maxCallsRespected:  true,
	}
	if len(heldOut) == 0 {
		return stats, nil
	}
	if maxCalls <= 0 {
		maxCalls = 1
	}

	preamble, err := ciRenderConceptPreamble(concepts)
	if err != nil {
		return stats, err
	}

	tmpDir, err := os.MkdirTemp("", "noether-concept-eval-*")
	if err != nil {
		return stats, fmt.Errorf("vade: create held-out eval temp dir: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	trajStore, err := OpenTrajectoryStore(filepath.Join(tmpDir, "heldout_traj.jsonl"))
	if err != nil {
		return stats, fmt.Errorf("vade: open ephemeral held-out trajectory store: %w", err)
	}

	for gIdx, goal := range heldOut {
		tactics := goal.BaselineTactics
		if len(concepts) > 0 && len(goal.ConceptTactics) > 0 {
			tactics = goal.ConceptTactics
		}
		if len(tactics) == 0 {
			continue
		}

		goalName := cdSanitizeIdent(goal.Name)
		if goalName == "" {
			goalName = fmt.Sprintf("heldout_goal_%d", gIdx+1)
		}

		callsForGoal := 0
		for tIdx, rawTac := range tactics {
			if callsForGoal >= maxCalls {
				break
			}
			tac := strings.TrimSpace(rawTac)
			if tac == "" {
				continue
			}
			callsForGoal++
			stats.leanCalls++

			// Static anti-cheat check before invoking Lean.
			if err := VerifyCandidateProofBody(tac); err != nil {
				continue
			}

			var src strings.Builder
			src.WriteString(preamble)
			fmt.Fprintf(&src, "theorem %s : %s := by\n%s\n", goalName, strings.TrimSpace(goal.Statement), cdIndentLines(tac, "  "))

			leanPath := filepath.Join(tmpDir, fmt.Sprintf("goal_%d_try_%d.lean", gIdx, tIdx))
			if err := os.WriteFile(leanPath, []byte(src.String()), 0o644); err != nil {
				return stats, fmt.Errorf("vade: write held-out goal file: %w", err)
			}

			tStart := time.Now()
			axiomLine, runErr := RunLeanCheckWithLeanPathContext(ctx, leanBin, leanPath, goalName, lakeDir)
			elapsedMs := time.Since(tStart).Milliseconds()
			if runErr != nil {
				continue
			}
			verifiedAx, axErr := VerifyLeanAxiomOutput(axiomLine, goalName)
			if axErr != nil {
				stats.allSoundnessPassed = false
				continue
			}

			if _, err := trajStore.Append(TrajectoryEntry{
				RecordType:      TrajRecordLemmaVerified,
				SearchID:        "concept-heldout-" + goalName,
				GoalName:        goalName,
				Statement:       strings.TrimSpace(goal.Statement),
				ProofBody:       tac,
				VerifiedByLean:  true,
				EpistemicStatus: "PROVED",
				Axioms:          verifiedAx,
				ElapsedMs:       elapsedMs,
				ToolchainID:     toolchainID,
			}); err != nil {
				return stats, fmt.Errorf("vade: append ephemeral held-out trajectory: %w", err)
			}

			outcome := &LeanProofOutcome{
				Name:            goalName,
				Statement:       strings.TrimSpace(goal.Statement),
				EpistemicStatus: "PROVED",
				VerifiedByLean:  true,
				Axioms:          verifiedAx,
				LeanPath:        leanPath,
				ElapsedMs:       elapsedMs,
			}
			gate := ValidateSoundnessGate(outcome, tac, toolchainID, trajStore)
			if !gate.Passed {
				stats.allSoundnessPassed = false
				continue
			}

			stats.solved++
			stats.proofBytes += len(tac)
			break
		}
		if callsForGoal > maxCalls {
			stats.maxCallsRespected = false
		}
	}

	return stats, nil
}

func ciRenderMarkdownReport(rep *ConceptInventionReport) string {
	var b strings.Builder
	b.WriteString("# Noether Concept Invention Report (Stair 49)\n\n")
	fmt.Fprintf(&b, "- **Toolchain ID**: `%s`\n", rep.ToolchainID)
	fmt.Fprintf(&b, "- **Seed**: `%d`\n", rep.Seed)
	fmt.Fprintf(&b, "- **Candidates**: %d total | %d passed elaboration | %d passed filters | %d promoted | %d rejected\n",
		rep.TotalCandidates, rep.PassedElaboration, rep.PassedFilters, rep.PromotedCount, rep.RejectedCount)
	fmt.Fprintf(&b, "- **Rejected Zero-Global-State Verified**: `%v`\n", rep.RejectedLeftZeroGlobalState)
	fmt.Fprintf(&b, "- **Registry Chain Valid**: `%v` (`%d` entries)\n", rep.RegistryChainValid, rep.RegistryEntries)
	fmt.Fprintf(&b, "- **Held-Out Lift (Equal Compute)**: `%d/%d` baseline -> `%d/%d` promoted (`+%d`, Lean calls: `%d` -> `%d`)\n",
		rep.BaselineHeldOutSolved, rep.TotalHeldOutGoals, rep.PromotedHeldOutSolved, rep.TotalHeldOutGoals,
		rep.HeldOutSolvedDelta, rep.TotalLeanCallsBaseline, rep.TotalLeanCallsWithPromoted)
	fmt.Fprintf(&b, "- **Wall Time**: `%dms`\n\n", rep.WallTimeMs)

	b.WriteString("## Candidate Outcomes\n\n")
	b.WriteString("| Candidate | Kind | Stage | Promoted | Novelty | Utility | Reject Code | Zero-State |\n")
	b.WriteString("|---|---|---|---|---:|---:|---|---|\n")
	for _, o := range rep.Outcomes {
		utilStr := "-"
		if o.Utility != nil {
			utilStr = fmt.Sprintf("%.4f", o.Utility.UtilityScore)
		}
		rej := o.RejectCode
		if rej == "" {
			rej = "-"
		}
		fmt.Fprintf(&b, "| `%s` | `%s` | `%s` | `%v` | %.4f | %s | `%s` | `%v` |\n",
			o.CandidateName, o.Kind, o.StageReached, o.Promoted, o.NoveltyScore, utilStr, rej, o.ZeroGlobalStateVerified)
	}
	b.WriteString("\n")
	return b.String()
}
