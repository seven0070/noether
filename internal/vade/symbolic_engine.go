package vade

// SymbolicEngineHit records a zero-AI symbolic proof synthesized by one of
// Noether's deterministic pure-core Lean 4 proof engines.
type SymbolicEngineHit struct {
	Engine string `json:"engine"`
	Tactic string `json:"tactic"`
}

const (
	SymbolicEngineQuotientRing       = "quotient_ring"
	SymbolicEngineAlgebraicGapCone   = "algebraic_gap_cone_sos"
	SymbolicEngineThresholdInduction = "threshold_induction"
)

// SymbolicEngineNames returns the ordered registry of Noether's zero-AI
// symbolic proof synthesis engines.
func SymbolicEngineNames() []string {
	return []string{
		SymbolicEngineQuotientRing,
		SymbolicEngineAlgebraicGapCone,
		SymbolicEngineThresholdInduction,
	}
}

// SynthesizeSymbolicProof dispatches stmt in priority order across Noether's
// zero-AI, zero-Mathlib pure core Lean 4 symbolic synthesizers:
//  1. quotient_ring (`SynthesizeQuotientProof`)
//  2. algebraic_gap_cone_sos (`SynthesizeAlgebraicProof`)
//  3. threshold_induction (`SynthesizeInductionProof`)
//
// Every emitted tactic body is still independently anti-cheat checked,
// kernel-verified by Lean 4, and axiom-audited via `#print axioms`.
func SynthesizeSymbolicProof(stmt string) (SymbolicEngineHit, bool) {
	if tac, ok := SynthesizeQuotientProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineQuotientRing, Tactic: tac}, true
	}
	if tac, ok := SynthesizeAlgebraicProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineAlgebraicGapCone, Tactic: tac}, true
	}
	if tac, ok := SynthesizeInductionProof(stmt); ok {
		return SymbolicEngineHit{Engine: SymbolicEngineThresholdInduction, Tactic: tac}, true
	}
	return SymbolicEngineHit{}, false
}
