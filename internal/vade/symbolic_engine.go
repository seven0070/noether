package vade

// SymbolicEngineHit records a zero-AI symbolic proof synthesized by one of
// Noether's deterministic pure-core Lean 4 proof engines.
type SymbolicEngineHit struct {
	Engine string `json:"engine"`
	Tactic string `json:"tactic"`
}

const (
	SymbolicEngineQuotientRing       = "quotient_ring"
	SymbolicEngineGCDDescent         = "gcd_descent"
	SymbolicEngineAlgebraicGapCone   = "algebraic_gap_cone_sos"
	SymbolicEngineThresholdInduction = "threshold_induction"
	SymbolicEngineCombGraph          = "comb_graph"
	SymbolicEngineOrderDivDescent    = "order_div_descent"
	SymbolicEnginePrimeNTField       = "prime_nt_field"
	SymbolicEngineRatField           = "rat_field"
	SymbolicEngineAlgebraList        = "algebra_list"
	SymbolicEngineHOQuantifier       = "ho_quantifier"
	SymbolicEngineMultiStepComposer  = "multi_step_composer"
)

// SymbolicEngineNames returns a fresh copy of the ordered registry of Noether's
// zero-AI symbolic proof synthesis engines (10 atomic engines + Stage-2 composer).
func SymbolicEngineNames() []string {
	return []string{
		SymbolicEngineQuotientRing,
		SymbolicEngineGCDDescent,
		SymbolicEngineAlgebraicGapCone,
		SymbolicEngineThresholdInduction,
		SymbolicEngineCombGraph,
		SymbolicEngineOrderDivDescent,
		SymbolicEnginePrimeNTField,
		SymbolicEngineRatField,
		SymbolicEngineAlgebraList,
		SymbolicEngineHOQuantifier,
		SymbolicEngineMultiStepComposer,
	}
}

// SynthesizeAtomicSymbolicProof dispatches stmt in priority order across
// Noether's 10 atomic zero-AI, zero-Mathlib pure core Lean 4 symbolic
// synthesizers without invoking Stage-2 multi-step composition:
//  1. quotient_ring (`SynthesizeQuotientProof`)
//  2. gcd_descent (`SynthesizeGCDDescentProof`)
//  3. algebraic_gap_cone_sos (`SynthesizeAlgebraicProof`)
//  4. threshold_induction (`SynthesizeInductionProof`)
//  5. comb_graph (`SynthesizeCombGraphProof`)
//  6. order_div_descent (`SynthesizeOrderDivProof`)
//  7. prime_nt_field (`SynthesizePrimeNTProof`)
//  8. rat_field (`SynthesizeRatFieldProof`)
//  9. algebra_list (`SynthesizeAlgebraListProof`)
//  10. ho_quantifier (`SynthesizeHOQuantifierProof`)
func SynthesizeAtomicSymbolicProof(stmt string) (SymbolicEngineHit, bool) {
	if tac, ok := SynthesizeQuotientProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineQuotientRing, Tactic: tac}, true
	}
	if tac, ok := SynthesizeGCDDescentProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineGCDDescent, Tactic: tac}, true
	}
	if tac, ok := SynthesizeAlgebraicProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineAlgebraicGapCone, Tactic: tac}, true
	}
	if tac, ok := SynthesizeInductionProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineThresholdInduction, Tactic: tac}, true
	}
	if tac, ok := SynthesizeCombGraphProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineCombGraph, Tactic: tac}, true
	}
	if tac, ok := SynthesizeOrderDivProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineOrderDivDescent, Tactic: tac}, true
	}
	if tac, ok := SynthesizePrimeNTProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEnginePrimeNTField, Tactic: tac}, true
	}
	if tac, ok := SynthesizeRatFieldProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineRatField, Tactic: tac}, true
	}
	if tac, ok := SynthesizeAlgebraListProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineAlgebraList, Tactic: tac}, true
	}
	if tac, ok := SynthesizeHOQuantifierProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineHOQuantifier, Tactic: tac}, true
	}
	return SymbolicEngineHit{}, false
}

// SynthesizeSymbolicProof dispatches stmt in two stages across Noether's
// zero-AI, zero-Mathlib pure core Lean 4 symbolic synthesizers:
//   - Stage 1: the 10 atomic engines via `SynthesizeAtomicSymbolicProof`
//   - Stage 2 (invoked only if all 10 atomic engines return false):
//     `multi_step_composer` (`SynthesizeComposedProof`)
//
// Every emitted tactic body is still independently anti-cheat checked,
// kernel-verified by Lean 4, and axiom-audited via `#print axioms`.
func SynthesizeSymbolicProof(stmt string) (SymbolicEngineHit, bool) {
	if hit, ok := SynthesizeAtomicSymbolicProof(stmt); ok {
		return hit, true
	}
	if composed, ok := SynthesizeComposedProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineMultiStepComposer, Tactic: composed.Tactic}, true
	}
	return SymbolicEngineHit{}, false
}
