package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"time"
	"unicode"
)

// UtilityScoreBreakdown records the explicit utility components used to decide
// whether a kernel-verified compressed lemma candidate should be promoted into
// LemmaLibrary or rolled back.
type UtilityScoreBreakdown struct {
	SearchCostSaved      float64 `json:"search_cost_saved"`      // held-out Lean calls / ms saved at equal compute
	ProofSizeReduction   float64 `json:"proof_size_reduction"`   // held-out proof-byte reduction via lemma reuse
	CrossDomainReuse     float64 `json:"cross_domain_reuse"`     // bonus for multi-domain / multi-source generalization
	LibraryGrowthPenalty float64 `json:"library_growth_penalty"` // explicit bloat + premise-search overhead cost
	TotalUtility         float64 `json:"total_utility"`          // SearchCostSaved + ProofSizeReduction + CrossDomainReuse - LibraryGrowthPenalty
}

// HeldOutEvalGoal specifies a held-out theorem used to measure equal-compute
// search cost and proof-size reduction before and after lemma compression.
type HeldOutEvalGoal struct {
	Name              string `json:"name"`
	Domain            string `json:"domain,omitempty"`
	Statement         string `json:"statement"`
	BaselineProofBody string `json:"baseline_proof_body,omitempty"`
}

// CompressionCandidateResult records kernel verification, utility evaluation,
// and transactional promotion/rollback outcome for one mined candidate.
type CompressionCandidateResult struct {
	Candidate       MinedLemmaCandidate   `json:"candidate"`
	VerifiedByLean  bool                  `json:"verified_by_lean"`
	Axioms          string                `json:"axioms,omitempty"`
	VerifyError     string                `json:"verify_error,omitempty"`
	Utility         UtilityScoreBreakdown `json:"utility"`
	Promoted        bool                  `json:"promoted"`
	RollbackReason  string                `json:"rollback_reason,omitempty"`
	VerifyElapsedMs int64                 `json:"verify_elapsed_ms"`
}

// CompressionConfig configures proof-DAG compression and held-out utility gating.
type CompressionConfig struct {
	TrajectoriesPath    string            `json:"trajectories_path,omitempty"`
	OutDir              string            `json:"out_dir"`
	LeanBin             string            `json:"lean_bin"`
	MinUtility          float64           `json:"min_utility"`           // default 0.0 (strictly > MinUtility required to promote)
	MaxPromoted         int               `json:"max_promoted"`          // cap active premise growth (default 8)
	LibraryGrowthWeight float64           `json:"library_growth_weight"` // explicit penalty per promoted lemma (default 0.25)
	HeldOutGoals        []HeldOutEvalGoal `json:"held_out_goals,omitempty"`
}

// CompressionReport summarizes the proof DAG, mined candidates, Lean 4 kernel
// verification, equal-compute held-out delta, and transactional promotion results.
type CompressionReport struct {
	DAGHash                     string                       `json:"dag_hash"`
	DAGNodeCount                int                          `json:"dag_node_count"`
	DAGEdgeCount                int                          `json:"dag_edge_count"`
	RecurringSubproofCount      int                          `json:"recurring_subproof_count"`
	CandidatesMined             int                          `json:"candidates_mined"`
	CandidatesKernelVerified    int                          `json:"candidates_kernel_verified"`
	PromotedCount               int                          `json:"promoted_count"`
	RolledBackCount             int                          `json:"rolled_back_count"`
	LibrarySizeBefore           int                          `json:"library_size_before"`
	LibrarySizeAfter            int                          `json:"library_size_after"`
	LibraryGrowth               int                          `json:"library_growth"`
	HeldOutGoalCount            int                          `json:"held_out_goal_count"`
	HeldOutBaselineSolved       int                          `json:"held_out_baseline_solved"`
	HeldOutCompressedSolved     int                          `json:"held_out_compressed_solved"`
	HeldOutBaselineProofBytes   int                          `json:"held_out_baseline_proof_bytes"`
	HeldOutCompressedProofBytes int                          `json:"held_out_compressed_proof_bytes"`
	HeldOutProofSizeDelta       int                          `json:"held_out_proof_size_delta"` // Baseline - Compressed (> 0 means smaller proofs!)
	HeldOutBaselineLeanCalls    int                          `json:"held_out_baseline_lean_calls"`
	HeldOutCompressedLeanCalls  int                          `json:"held_out_compressed_lean_calls"`
	HeldOutSearchCostDelta      int                          `json:"held_out_search_cost_delta"` // Baseline - Compressed (>= 0 means fewer/equal calls!)
	Candidates                  []CompressionCandidateResult `json:"candidates"`
	ReportPath                  string                       `json:"report_path,omitempty"`
	PromotedLibraryPath         string                       `json:"promoted_library_path,omitempty"`
	ElapsedMs                   int64                        `json:"elapsed_ms"`
}

type lcGoalEvalResult struct {
	Solved     bool
	ProofBody  string
	ProofBytes int
	LeanCalls  int
	Axioms     string
}

type lcHeldOutSummary struct {
	Solved     int
	ProofBytes int
	LeanCalls  int
	PerGoal    []lcGoalEvalResult
}

type lcVerifyOutcome struct {
	Verified bool
	Axioms   string
	ErrMsg   string
}

// DefaultCompressionDemoFixture returns a self-contained multi-domain seed
// lemma library and held-out evaluation goal suite that exercises implication
// chain composition, anti-unification, assumption minimization, measurable
// held-out proof-size/search-cost reduction at equal compute, and transactional
// rollback of low-utility/bloat and unsound candidates.
func DefaultCompressionDemoFixture() ([]VerifiedLemma, []HeldOutEvalGoal) {
	now := "2026-12-27T00:00:00Z"
	seed := []VerifiedLemma{
		// Pair 1: Implication chain across algebra -> number_theory (nonlinear square bound).
		{
			Name:       "seed_sq_ge_16",
			Domain:     "algebra",
			Statement:  "∀ n : Nat, n ≥ 4 → n * n ≥ 16",
			ProofBody:  "intro n h\nexact Nat.mul_le_mul h h",
			Axioms:     "'seed_sq_ge_16' does not depend on any axioms",
			VerifiedAt: now,
		},
		{
			Name:       "seed_sq_succ_ge_17",
			Domain:     "number_theory",
			Statement:  "∀ n : Nat, n * n ≥ 16 → n * n + 1 ≥ 17",
			ProofBody:  "intro n h\nomega",
			Axioms:     "'seed_sq_succ_ge_17' does not depend on any axioms",
			VerifiedAt: now,
		},
		// Pair 2: Concrete constant-instance nonlinear identities for anti-unification (k = 2, 3 -> ∀ k n).
		{
			Name:       "seed_dist_sq_2",
			Domain:     "algebra",
			Statement:  "∀ n : Nat, n * (n + 2) = n * n + 2 * n",
			ProofBody:  "intro n\nsimp [Nat.mul_add, Nat.mul_comm]",
			Axioms:     "'seed_dist_sq_2' does not depend on any axioms",
			VerifiedAt: now,
		},
		{
			Name:       "seed_dist_sq_3",
			Domain:     "number_theory",
			Statement:  "∀ n : Nat, n * (n + 3) = n * n + 3 * n",
			ProofBody:  "intro n\nsimp [Nat.mul_add, Nat.mul_comm]",
			Axioms:     "'seed_dist_sq_3' does not depend on any axioms",
			VerifiedAt: now,
		},
		// Single theorem with a redundant hypothesis (n < 100) for assumption minimization.
		{
			Name:       "seed_sq_ge_9_redundant",
			Domain:     "algebra",
			Statement:  "∀ n : Nat, n ≥ 3 → n < 100 → n * n ≥ 9",
			ProofBody:  "intro n h1 _\nexact Nat.mul_le_mul h1 h1",
			Axioms:     "'seed_sq_ge_9_redundant' does not depend on any axioms",
			VerifiedAt: now,
		},
		// Pair 3: Same-domain low-utility / bloat chain (valid in Lean 4, unused by held-out goals -> rolled back).
		{
			Name:       "seed_bloat_ge_10_to_8",
			Domain:     "order",
			Statement:  "∀ n : Nat, n ≥ 10 → n ≥ 8",
			ProofBody:  "intro n h\nomega",
			Axioms:     "'seed_bloat_ge_10_to_8' does not depend on any axioms",
			VerifiedAt: now,
		},
		{
			Name:       "seed_bloat_ge_8_to_5",
			Domain:     "order",
			Statement:  "∀ n : Nat, n ≥ 8 → n ≥ 5",
			ProofBody:  "intro n h\nomega",
			Axioms:     "'seed_bloat_ge_8_to_5' does not depend on any axioms",
			VerifiedAt: now,
		},
	}

	heldOut := []HeldOutEvalGoal{
		{
			Name:      "heldout_sq_chain_bound",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n ≥ 4 → n * n + 1 ≥ 17",
		},
		{
			Name:      "heldout_dist_sq_7",
			Domain:    "algebra",
			Statement: "∀ n : Nat, n * (n + 7) = n * n + 7 * n",
		},
		{
			Name:      "heldout_dist_sq_11",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n * (n + 11) = n * n + 11 * n",
		},
		{
			Name:      "heldout_sq_ge_9",
			Domain:    "algebra",
			Statement: "∀ n : Nat, n ≥ 3 → n * n ≥ 9",
		},
	}

	return seed, heldOut
}

// RunProofDAGCompression builds a canonical proof DAG from lib and optional
// trajectories, mines candidate compressed lemmas, kernel-verifies every
// candidate in Lean 4, evaluates held-out equal-compute utility, and
// transactionally promotes only strictly useful lemmas into lib (rolling back
// any unverified, low-utility, or regressing candidate with zero residual
// mutation to lib).
func RunProofDAGCompression(ctx context.Context, lib *LemmaLibrary, cfg CompressionConfig) (*CompressionReport, error) {
	start := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	if lib == nil {
		lib = NewLemmaLibrary()
	}
	if cfg.MaxPromoted <= 0 {
		cfg.MaxPromoted = 8
	}
	if cfg.LibraryGrowthWeight <= 0 {
		cfg.LibraryGrowthWeight = 0.25
	}

	leanBin, err := lcResolveLeanBin(cfg.LeanBin)
	if err != nil {
		return nil, err
	}

	var trajEntries []TrajectoryEntry
	if strings.TrimSpace(cfg.TrajectoriesPath) != "" {
		entries, chainValid, lerr := LoadTrajectoryEntries(cfg.TrajectoriesPath)
		if lerr != nil {
			return nil, fmt.Errorf("vade: load trajectories for compression: %w", lerr)
		}
		if !chainValid {
			return nil, fmt.Errorf("vade: trajectory store %q failed hash-chain verification", cfg.TrajectoriesPath)
		}
		trajEntries = entries
	}

	initialLemmas := lib.All()
	libSizeBefore := len(initialLemmas)

	dag := BuildCanonicalProofDAG(trajEntries, initialLemmas)
	recurring := MineRecurringSubproofs(dag, 2)

	rawCandidates := make([]MinedLemmaCandidate, 0)
	rawCandidates = append(rawCandidates, MineImplicationChains(dag)...)
	rawCandidates = append(rawCandidates, AntiUnifyStatements(dag)...)
	rawCandidates = append(rawCandidates, MinimizeAssumptions(dag)...)
	candidates := lcDeduplicateCandidates(rawCandidates, initialLemmas)

	scratchDir, err := os.MkdirTemp("", "noether-lean-compress-*")
	if err != nil {
		return nil, fmt.Errorf("vade: create compression scratch dir: %w", err)
	}
	defer os.RemoveAll(scratchDir)

	verifyCache := make(map[string]lcVerifyOutcome)

	// Baseline held-out evaluation against the pre-compression library.
	baselineEval := lcEvalHeldOut(ctx, leanBin, scratchDir, cfg.HeldOutGoals, initialLemmas, verifyCache)
	currentEval := baselineEval
	currentLemmas := append([]VerifiedLemma(nil), initialLemmas...)

	promotedLib := NewLemmaLibrary()
	results := make([]CompressionCandidateResult, 0, len(candidates))
	verifiedCount := 0
	promotedCount := 0
	rolledBackCount := 0

	for idx, cand := range candidates {
		cand.Name = lcUniqueCandidateName(cand.Name, currentLemmas, idx)
		res := CompressionCandidateResult{
			Candidate: cand,
		}

		// 1. Kernel-verify the candidate itself in Lean 4.37.1.
		vStart := time.Now()
		axioms, verr := lcVerifyCandidateInLean(ctx, leanBin, scratchDir, cand, currentLemmas, idx)
		res.VerifyElapsedMs = time.Since(vStart).Milliseconds()
		if verr != nil {
			res.VerifiedByLean = false
			res.VerifyError = verr.Error()
			res.Promoted = false
			res.RollbackReason = "lean_verification_failed"
			rolledBackCount++
			results = append(results, res)
			continue
		}

		res.VerifiedByLean = true
		res.Axioms = axioms
		verifiedCount++

		// 2. Evaluate held-out utility on a scratch copy of the library (never mutating caller's lib yet).
		candLemma := VerifiedLemma{
			Name:       cand.Name,
			Domain:     cand.Domain,
			Statement:  cand.Statement,
			ProofBody:  cand.ProofBody,
			Axioms:     axioms,
			VerifiedAt: time.Now().UTC().Format(time.RFC3339),
			ElapsedMs:  res.VerifyElapsedMs,
		}
		trialLemmas := make([]VerifiedLemma, len(currentLemmas)+1)
		copy(trialLemmas, currentLemmas)
		trialLemmas[len(currentLemmas)] = candLemma

		trialEval := lcEvalHeldOut(ctx, leanBin, scratchDir, cfg.HeldOutGoals, trialLemmas, verifyCache)
		res.Utility = lcComputeUtility(cand, currentEval, trialEval, len(currentLemmas), cfg.LibraryGrowthWeight)

		// 3. Transactional promotion / rollback gate.
		switch {
		case promotedCount >= cfg.MaxPromoted:
			res.Promoted = false
			res.RollbackReason = "max_promoted_cap"
			rolledBackCount++
		case trialEval.Solved < currentEval.Solved:
			res.Promoted = false
			res.RollbackReason = "heldout_regression"
			rolledBackCount++
		case res.Utility.TotalUtility <= cfg.MinUtility:
			res.Promoted = false
			res.RollbackReason = "utility_below_threshold"
			rolledBackCount++
		default:
			if addErr := lib.Add(candLemma); addErr != nil {
				res.Promoted = false
				res.RollbackReason = "library_add_failed: " + addErr.Error()
				rolledBackCount++
			} else {
				_ = promotedLib.Add(candLemma)
				currentLemmas = trialLemmas
				currentEval = trialEval
				res.Promoted = true
				promotedCount++
			}
		}
		results = append(results, res)
	}

	libSizeAfter := len(lib.All())
	report := &CompressionReport{
		DAGHash:                     dag.DAGHash,
		DAGNodeCount:                len(dag.Nodes),
		DAGEdgeCount:                len(dag.Edges),
		RecurringSubproofCount:      len(recurring),
		CandidatesMined:             len(candidates),
		CandidatesKernelVerified:    verifiedCount,
		PromotedCount:               promotedCount,
		RolledBackCount:             rolledBackCount,
		LibrarySizeBefore:           libSizeBefore,
		LibrarySizeAfter:            libSizeAfter,
		LibraryGrowth:               libSizeAfter - libSizeBefore,
		HeldOutGoalCount:            len(cfg.HeldOutGoals),
		HeldOutBaselineSolved:       baselineEval.Solved,
		HeldOutCompressedSolved:     currentEval.Solved,
		HeldOutBaselineProofBytes:   baselineEval.ProofBytes,
		HeldOutCompressedProofBytes: currentEval.ProofBytes,
		HeldOutProofSizeDelta:       baselineEval.ProofBytes - currentEval.ProofBytes,
		HeldOutBaselineLeanCalls:    baselineEval.LeanCalls,
		HeldOutCompressedLeanCalls:  currentEval.LeanCalls,
		HeldOutSearchCostDelta:      baselineEval.LeanCalls - currentEval.LeanCalls,
		Candidates:                  results,
		ElapsedMs:                   time.Since(start).Milliseconds(),
	}

	if strings.TrimSpace(cfg.OutDir) != "" {
		if err := os.MkdirAll(cfg.OutDir, 0o755); err != nil {
			return nil, fmt.Errorf("vade: mkdir compression out_dir: %w", err)
		}
		libPath := filepath.Join(cfg.OutDir, "compressed_library.jsonl")
		if err := promotedLib.SaveJSONL(libPath); err != nil {
			return nil, fmt.Errorf("vade: save compressed library: %w", err)
		}
		report.PromotedLibraryPath = libPath

		reportPath := filepath.Join(cfg.OutDir, "compression_report.json")
		report.ReportPath = reportPath
		b, err := json.MarshalIndent(report, "", "  ")
		if err != nil {
			return nil, fmt.Errorf("vade: marshal compression report: %w", err)
		}
		if err := os.WriteFile(reportPath, append(b, '\n'), 0o644); err != nil {
			return nil, fmt.Errorf("vade: write compression report: %w", err)
		}
	}

	return report, nil
}

func lcResolveLeanBin(leanBin string) (string, error) {
	trimmed := strings.TrimSpace(leanBin)
	if trimmed != "" && trimmed != "lean" {
		if p, err := exec.LookPath(trimmed); err == nil {
			return p, nil
		}
		if st, err := os.Stat(trimmed); err == nil && !st.IsDir() {
			return trimmed, nil
		}
		return "", fmt.Errorf("vade: lean binary %q not found", trimmed)
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p, nil
	}
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if st, serr := os.Stat(cand); serr == nil && !st.IsDir() {
			return cand, nil
		}
	}
	return "", errors.New("vade: lean binary not found in PATH or ~/.elan/bin/lean")
}

func lcDeduplicateCandidates(cands []MinedLemmaCandidate, existing []VerifiedLemma) []MinedLemmaCandidate {
	existingStmts := make(map[string]bool, len(existing))
	for _, l := range existing {
		existingStmts[lcNormStmtKey(l.Statement)] = true
	}
	seenStmt := make(map[string]bool, len(cands))
	out := make([]MinedLemmaCandidate, 0, len(cands))
	for _, c := range cands {
		key := lcNormStmtKey(c.Statement)
		if key == "" || existingStmts[key] || seenStmt[key] {
			continue
		}
		seenStmt[key] = true
		out = append(out, c)
	}
	return out
}

func lcUniqueCandidateName(raw string, existing []VerifiedLemma, idx int) string {
	used := make(map[string]bool, len(existing))
	for _, l := range existing {
		used[l.Name] = true
	}
	base := lcSanitizeIdent(raw, idx)
	if !used[base] {
		return base
	}
	for suffix := 2; ; suffix++ {
		cand := fmt.Sprintf("%s_%d", base, suffix)
		if !used[cand] {
			return cand
		}
	}
}

func lcSanitizeIdent(raw string, idx int) string {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return fmt.Sprintf("cmp_lemma_%d", idx+1)
	}
	var sb strings.Builder
	for i, r := range trimmed {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || r == '_' || (i > 0 && r >= '0' && r <= '9') {
			sb.WriteRune(r)
		} else {
			sb.WriteByte('_')
		}
	}
	out := sb.String()
	if out == "" || (out[0] >= '0' && out[0] <= '9') {
		out = "cmp_" + out
	}
	if err := ValidateLeanIdent(out); err != nil {
		return fmt.Sprintf("cmp_lemma_%d", idx+1)
	}
	return out
}

func lcVerifyCandidateInLean(ctx context.Context, leanBin, scratchDir string, cand MinedLemmaCandidate, prior []VerifiedLemma, idx int) (string, error) {
	if err := ValidateLeanIdent(cand.Name); err != nil {
		return "", fmt.Errorf("invalid candidate name %q: %w", cand.Name, err)
	}
	if err := ValidateLeanStatement(cand.Statement); err != nil {
		return "", fmt.Errorf("invalid candidate statement: %w", err)
	}
	if err := VerifyCandidateProofBody(cand.ProofBody); err != nil {
		return "", fmt.Errorf("invalid candidate proof body: %w", err)
	}

	needed := lcSelectPreambleLemmas(cand.Statement, cand.ProofBody, cand.SourceLemmas, prior)
	src := lcRenderCheckSource(needed, cand.Name, cand.Statement, cand.ProofBody)
	leanPath := filepath.Join(scratchDir, fmt.Sprintf("cand_%03d_%s.lean", idx, cand.Name))
	if err := os.WriteFile(leanPath, []byte(src), 0o644); err != nil {
		return "", fmt.Errorf("write candidate lean file: %w", err)
	}

	rawAxioms, err := RunLeanCheckContext(ctx, leanBin, leanPath, cand.Name)
	if err != nil {
		return "", err
	}
	axioms, err := VerifyLeanAxiomOutput(rawAxioms, cand.Name)
	if err != nil {
		return "", err
	}
	return axioms, nil
}

func lcSelectPreambleLemmas(stmt, body string, extraNames []string, prior []VerifiedLemma) []VerifiedLemma {
	if len(prior) == 0 {
		return nil
	}
	combinedBody := body
	if len(extraNames) > 0 {
		combinedBody = body + "\n" + strings.Join(extraNames, " ")
	}
	return extractReferencedPrior(stmt, combinedBody, prior)
}

func lcRenderCheckSource(preambleLemmas []VerifiedLemma, name, stmt, body string) string {
	var sb strings.Builder
	for _, l := range preambleLemmas {
		sb.WriteString(renderLeanTheorem(l.Name, l.Statement, l.ProofBody))
		sb.WriteByte('\n')
	}
	preamble := EnsureCoreDefsFor(sb.String(), stmt+"\n"+body)
	var out strings.Builder
	if strings.TrimSpace(preamble) != "" {
		out.WriteString(preamble)
		if !strings.HasSuffix(preamble, "\n") {
			out.WriteByte('\n')
		}
		out.WriteByte('\n')
	}
	out.WriteString(renderLeanTheorem(name, stmt, body))
	return out.String()
}

func lcEvalHeldOut(ctx context.Context, leanBin, scratchDir string, goals []HeldOutEvalGoal, lemmas []VerifiedLemma, cache map[string]lcVerifyOutcome) lcHeldOutSummary {
	summary := lcHeldOutSummary{
		PerGoal: make([]lcGoalEvalResult, len(goals)),
	}
	for i, g := range goals {
		res := lcEvalSingleGoal(ctx, leanBin, scratchDir, g, lemmas, cache, i)
		summary.PerGoal[i] = res
		summary.LeanCalls += res.LeanCalls
		if res.Solved {
			summary.Solved++
			summary.ProofBytes += res.ProofBytes
		}
	}
	return summary
}

func lcEvalSingleGoal(ctx context.Context, leanBin, scratchDir string, goal HeldOutEvalGoal, lemmas []VerifiedLemma, cache map[string]lcVerifyOutcome, goalIdx int) lcGoalEvalResult {
	const maxAttempts = 4
	calls := 0
	prevErr := ""

	goalName := lcSanitizeIdent(goal.Name, goalIdx)
	if err := ValidateLeanStatement(goal.Statement); err != nil {
		return lcGoalEvalResult{}
	}

	// Phase 1: Try compact direct lemma reuse from the active library.
	directBodies := lcProposeDirectLemmaBodies(goal.Statement, lemmas)
	for _, body := range directBodies {
		if calls >= maxAttempts {
			break
		}
		calls++
		outcome := lcVerifyGoalAttemptCached(ctx, leanBin, scratchDir, goalName, goal.Statement, body, lemmas, cache)
		if outcome.Verified {
			return lcGoalEvalResult{
				Solved:     true,
				ProofBody:  body,
				ProofBytes: len(body),
				LeanCalls:  calls,
				Axioms:     outcome.Axioms,
			}
		}
		prevErr = outcome.ErrMsg
	}

	// Phase 2: Optional pre-measured baseline proof body (still live-verified in Lean 4).
	if baseBody := strings.TrimSpace(goal.BaselineProofBody); baseBody != "" && calls < maxAttempts {
		calls++
		outcome := lcVerifyGoalAttemptCached(ctx, leanBin, scratchDir, goalName, goal.Statement, baseBody, lemmas, cache)
		if outcome.Verified {
			return lcGoalEvalResult{
				Solved:     true,
				ProofBody:  baseBody,
				ProofBytes: len(baseBody),
				LeanCalls:  calls,
				Axioms:     outcome.Axioms,
			}
		}
		prevErr = outcome.ErrMsg
	}

	// Phase 3: Equal-compute fallback via OfflineTacticProposer.
	proposer := OfflineTacticProposer{}
	conj := LeanConjecture{
		Name:      goalName,
		Statement: goal.Statement,
		Domain:    goal.Domain,
	}
	for attempt := 1; calls < maxAttempts; attempt++ {
		body, err := proposer.Propose(ctx, conj, nil, attempt, prevErr)
		if err != nil {
			break
		}
		body = strings.TrimSpace(body)
		if body == "" {
			continue
		}
		calls++
		outcome := lcVerifyGoalAttemptCached(ctx, leanBin, scratchDir, goalName, goal.Statement, body, lemmas, cache)
		if outcome.Verified {
			return lcGoalEvalResult{
				Solved:     true,
				ProofBody:  body,
				ProofBytes: len(body),
				LeanCalls:  calls,
				Axioms:     outcome.Axioms,
			}
		}
		prevErr = outcome.ErrMsg
	}

	return lcGoalEvalResult{
		Solved:    false,
		LeanCalls: calls,
	}
}

func lcVerifyGoalAttemptCached(ctx context.Context, leanBin, scratchDir, goalName, stmt, body string, lemmas []VerifiedLemma, cache map[string]lcVerifyOutcome) lcVerifyOutcome {
	if err := VerifyCandidateProofBody(body); err != nil {
		return lcVerifyOutcome{Verified: false, ErrMsg: err.Error()}
	}
	needed := extractReferencedPrior(stmt, body, lemmas)
	var keyParts []string
	keyParts = append(keyParts, goalName, lcNormStmtKey(stmt), strings.TrimSpace(body))
	for _, l := range needed {
		keyParts = append(keyParts, l.Name+"="+lcNormStmtKey(l.Statement))
	}
	cacheKey := strings.Join(keyParts, "|")
	if cache != nil {
		if hit, ok := cache[cacheKey]; ok {
			return hit
		}
	}

	src := lcRenderCheckSource(needed, goalName, stmt, body)
	leanPath := filepath.Join(scratchDir, fmt.Sprintf("eval_%s_%d.lean", goalName, len(cache)))
	if err := os.WriteFile(leanPath, []byte(src), 0o644); err != nil {
		return lcVerifyOutcome{Verified: false, ErrMsg: err.Error()}
	}

	rawAxioms, err := RunLeanCheckContext(ctx, leanBin, leanPath, goalName)
	var out lcVerifyOutcome
	if err != nil {
		out = lcVerifyOutcome{Verified: false, ErrMsg: err.Error()}
	} else if axioms, aerr := VerifyLeanAxiomOutput(rawAxioms, goalName); aerr != nil {
		out = lcVerifyOutcome{Verified: false, ErrMsg: aerr.Error()}
	} else {
		out = lcVerifyOutcome{Verified: true, Axioms: axioms}
	}
	if cache != nil {
		cache[cacheKey] = out
	}
	return out
}

func lcProposeDirectLemmaBodies(goalStmt string, lemmas []VerifiedLemma) []string {
	goalNorm := lcNormStmtKey(goalStmt)
	seen := make(map[string]bool)
	var cands []string
	add := func(b string) {
		b = strings.TrimSpace(b)
		if b != "" && !seen[b] {
			seen[b] = true
			cands = append(cands, b)
		}
	}

	for _, l := range lemmas {
		// 1. Exact statement match.
		if lcNormStmtKey(l.Statement) == goalNorm {
			add("exact " + l.Name)
			continue
		}
		// 2. Anti-unified universal constant instantiation match.
		if body, ok := lcMatchInstantiatedLemmaProof(l, goalStmt); ok {
			add(body)
		}
		// 3. Minimized-assumption reuse (goal has extra hypotheses).
		if body, ok := lcMatchWeakenedHypProof(l, goalStmt); ok {
			add(body)
		}
	}

	sort.Slice(cands, func(i, j int) bool {
		if len(cands[i]) != len(cands[j]) {
			return len(cands[i]) < len(cands[j])
		}
		return cands[i] < cands[j]
	})
	if len(cands) > 2 {
		cands = cands[:2]
	}
	return cands
}

// lcMatchInstantiatedLemmaProof checks whether a universally quantified lemma L
// (e.g. `∀ (k n : Nat), n * (n + k) = n * n + k * n`) instantiates directly to
// goalStmt (e.g. `∀ n : Nat, n * (n + 7) = n * n + 7 * n`) by substituting one
// leading Nat binder with a constant literal.
func lcMatchInstantiatedLemmaProof(l VerifiedLemma, goalStmt string) (string, bool) {
	lVars, lBody := lcParseLeadingBinders(l.Statement)
	gVars, gBody := lcParseLeadingBinders(goalStmt)
	if len(lVars) != len(gVars)+1 {
		return "", false
	}

	lToks := lcTokenize(lBody)
	gToks := lcTokenize(gBody)
	if len(lToks) == 0 || len(lToks) != len(gToks) {
		return "", false
	}

	for varIdx, genVar := range lVars {
		// Build remaining variable mapping (order-preserving).
		remLVars := make([]string, 0, len(gVars))
		for i, v := range lVars {
			if i != varIdx {
				remLVars = append(remLVars, v)
			}
		}
		varMap := make(map[string]string, len(remLVars))
		for i := range remLVars {
			varMap[remLVars[i]] = gVars[i]
		}

		matchedConst := ""
		ok := true
		for i := range lToks {
			lt := lToks[i]
			gt := gToks[i]
			if lt == genVar {
				if !lcIsNatLiteral(gt) {
					ok = false
					break
				}
				if matchedConst == "" {
					matchedConst = gt
				} else if matchedConst != gt {
					ok = false
					break
				}
				continue
			}
			if mapped, isBound := varMap[lt]; isBound {
				if gt != mapped {
					ok = false
					break
				}
				continue
			}
			if lt != gt {
				ok = false
				break
			}
		}
		if !ok || matchedConst == "" {
			continue
		}
		if varIdx == 0 {
			return fmt.Sprintf("exact %s %s", l.Name, matchedConst), true
		}
		args := make([]string, len(lVars))
		gPos := 0
		for i := range lVars {
			if i == varIdx {
				args[i] = matchedConst
			} else {
				args[i] = gVars[gPos]
				gPos++
			}
		}
		return fmt.Sprintf("intro %s; exact %s %s", strings.Join(gVars, " "), l.Name, strings.Join(args, " ")), true
	}
	return "", false
}

// lcMatchWeakenedHypProof checks whether lemma L proves a stronger implication
// (subset of goalStmt's premises with identical binders and conclusion), e.g.,
// L: `∀ n : Nat, P → C` and goal: `∀ n : Nat, P → Q → C`.
func lcMatchWeakenedHypProof(l VerifiedLemma, goalStmt string) (string, bool) {
	lVars, lBody := lcParseLeadingBinders(l.Statement)
	gVars, gBody := lcParseLeadingBinders(goalStmt)
	if len(lVars) != len(gVars) {
		return "", false
	}
	lParts := lcSplitTopLevelImplications(lBody)
	gParts := lcSplitTopLevelImplications(gBody)
	if len(lParts) < 2 || len(gParts) <= len(lParts) {
		return "", false
	}

	lConcl := lcNormStmtKey(lParts[len(lParts)-1])
	gConcl := lcNormStmtKey(gParts[len(gParts)-1])
	if lConcl != gConcl {
		return "", false
	}

	lHyps := lParts[:len(lParts)-1]
	gHyps := gParts[:len(gParts)-1]
	usedGoalHyps := make([]string, 0, len(lHyps))
	matchedIdx := make(map[int]bool, len(lHyps))
	for _, lh := range lHyps {
		lhKey := lcNormStmtKey(lh)
		found := -1
		for j, gh := range gHyps {
			if !matchedIdx[j] && lcNormStmtKey(gh) == lhKey {
				found = j
				break
			}
		}
		if found < 0 {
			return "", false
		}
		matchedIdx[found] = true
		usedGoalHyps = append(usedGoalHyps, fmt.Sprintf("h%d", found+1))
	}

	introNames := append([]string(nil), gVars...)
	for j := range gHyps {
		if matchedIdx[j] {
			introNames = append(introNames, fmt.Sprintf("h%d", j+1))
		} else {
			introNames = append(introNames, "_")
		}
	}
	callArgs := append([]string(nil), gVars...)
	callArgs = append(callArgs, usedGoalHyps...)
	return fmt.Sprintf("intro %s; exact %s %s", strings.Join(introNames, " "), l.Name, strings.Join(callArgs, " ")), true
}

func lcComputeUtility(cand MinedLemmaCandidate, before, after lcHeldOutSummary, currentLibSize int, growthWeight float64) UtilityScoreBreakdown {
	callsSaved := before.LeanCalls - after.LeanCalls
	extraSolved := after.Solved - before.Solved
	searchCostSaved := 0.0
	if callsSaved > 0 {
		searchCostSaved += float64(callsSaved)
	} else if callsSaved < 0 {
		searchCostSaved += 0.5 * float64(callsSaved)
	}
	if extraSolved > 0 {
		searchCostSaved += 2.0 * float64(extraSolved)
	}

	proofSizeReduction := 0.0
	if after.Solved >= before.Solved {
		bytesSaved := before.ProofBytes - after.ProofBytes
		proofSizeReduction = float64(bytesSaved) / 20.0
	}

	crossDomain := 0.20 * float64(cand.CrossDomainReuse)
	if crossDomain > 1.0 {
		crossDomain = 1.0
	}
	if crossDomain < 0 {
		crossDomain = 0
	}

	growthPenalty := growthWeight * (1.0 + 0.05*float64(currentLibSize))
	total := searchCostSaved + proofSizeReduction + crossDomain - growthPenalty

	return UtilityScoreBreakdown{
		SearchCostSaved:      searchCostSaved,
		ProofSizeReduction:   proofSizeReduction,
		CrossDomainReuse:     crossDomain,
		LibraryGrowthPenalty: growthPenalty,
		TotalUtility:         total,
	}
}

func lcNormStmtKey(stmt string) string {
	return strings.Join(strings.Fields(strings.TrimSpace(stmt)), " ")
}

func lcIsNatLiteral(tok string) bool {
	if tok == "" {
		return false
	}
	for _, r := range tok {
		if !unicode.IsDigit(r) {
			return false
		}
	}
	return true
}

// lcParseLeadingBinders extracts top-level universally quantified variable names
// and the remaining body from statements like:
//   - `∀ n : Nat, ...`
//   - `∀ (k n : Nat), ...`
//   - `∀ (k : Nat) (n : Nat), ...`
//   - `∀ k : Nat, ∀ n : Nat, ...`
func lcParseLeadingBinders(stmt string) ([]string, string) {
	rest := strings.TrimSpace(stmt)
	var vars []string
	for {
		if strings.HasPrefix(rest, "∀") {
			rest = strings.TrimSpace(strings.TrimPrefix(rest, "∀"))
		} else if strings.HasPrefix(rest, "forall ") {
			rest = strings.TrimSpace(strings.TrimPrefix(rest, "forall"))
		} else {
			break
		}
		commaIdx := lcFindTopLevelComma(rest)
		if commaIdx < 0 {
			break
		}
		header := strings.TrimSpace(rest[:commaIdx])
		vars = append(vars, lcExtractBinderVarNames(header)...)
		rest = strings.TrimSpace(rest[commaIdx+1:])
	}
	return vars, rest
}

func lcFindTopLevelComma(s string) int {
	depth := 0
	for i, r := range s {
		switch r {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				return i
			}
		}
	}
	return -1
}

func lcExtractBinderVarNames(header string) []string {
	var vars []string
	trimmed := strings.TrimSpace(header)
	if trimmed == "" {
		return nil
	}
	// Handle parenthesized binder groups: `(k n : Nat) (m : Nat)`
	if strings.Contains(trimmed, "(") {
		depth := 0
		start := -1
		for i, r := range trimmed {
			if r == '(' {
				if depth == 0 {
					start = i + 1
				}
				depth++
			} else if r == ')' {
				depth--
				if depth == 0 && start >= 0 {
					group := strings.TrimSpace(trimmed[start:i])
					vars = append(vars, lcExtractSimpleBinderVars(group)...)
					start = -1
				}
			}
		}
		if len(vars) > 0 {
			return vars
		}
	}
	return lcExtractSimpleBinderVars(trimmed)
}

func lcExtractSimpleBinderVars(group string) []string {
	beforeColon := group
	if idx := strings.IndexByte(group, ':'); idx >= 0 {
		beforeColon = group[:idx]
	}
	fields := strings.Fields(strings.TrimSpace(beforeColon))
	var out []string
	for _, f := range fields {
		f = strings.Trim(f, "(){}")
		if f != "" && ValidateLeanIdent(f) == nil {
			out = append(out, f)
		}
	}
	return out
}

func lcSplitTopLevelImplications(s string) []string {
	var parts []string
	depth := 0
	start := 0
	runes := []rune(s)
	for i := 0; i < len(runes); i++ {
		switch runes[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case '→':
			if depth == 0 {
				parts = append(parts, strings.TrimSpace(string(runes[start:i])))
				start = i + 1
			}
		case '-':
			if depth == 0 && i+1 < len(runes) && runes[i+1] == '>' {
				parts = append(parts, strings.TrimSpace(string(runes[start:i])))
				start = i + 2
				i++
			}
		}
	}
	parts = append(parts, strings.TrimSpace(string(runes[start:])))
	return parts
}

func lcTokenize(s string) []string {
	var toks []string
	runes := []rune(s)
	i := 0
	for i < len(runes) {
		r := runes[i]
		if unicode.IsSpace(r) {
			i++
			continue
		}
		if unicode.IsLetter(r) || r == '_' {
			j := i + 1
			for j < len(runes) && (unicode.IsLetter(runes[j]) || unicode.IsDigit(runes[j]) || runes[j] == '_' || runes[j] == '\'') {
				j++
			}
			toks = append(toks, string(runes[i:j]))
			i = j
			continue
		}
		if unicode.IsDigit(r) {
			j := i + 1
			for j < len(runes) && unicode.IsDigit(runes[j]) {
				j++
			}
			toks = append(toks, string(runes[i:j]))
			i = j
			continue
		}
		// Two-character ASCII operators.
		if i+1 < len(runes) {
			pair := string(runes[i : i+2])
			switch pair {
			case "->", "<=", ">=", "!=", "/\\", "\\/", ":=":
				toks = append(toks, pair)
				i += 2
				continue
			}
		}
		toks = append(toks, string(r))
		i++
	}
	return toks
}
