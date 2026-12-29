package vade

import (
	"context"
	"fmt"
	"time"
)

// DefaultFrontierBeamGoals returns the 3-depth compounding Erdős–Straus
// p ≡ 1 (mod 4) frontier goal sequence extending MordellMod1.lean (beyond p=73):
//   - Depth 1: p = 101 (classes 0, 99, 63 mod 101)
//   - Depth 2: p = 109 (classes 0, 107, 68 mod 109) + combined p∈{101,109}
//   - Depth 3: p = 113 (classes 0, 108, 96 mod 113) + combined p∈{101,109,113}
func DefaultFrontierBeamGoals() []string {
	return []string{
		"frontier_es101",
		"frontier_es109_chain",
		"frontier_es113_chain",
	}
}

// FrontierESMod101Source returns pure-core Lean 4.37.1 source for p = 101
// importing pinned NoetherSubstrate.MordellMod1.
func FrontierESMod101Source() string {
	return `import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended
import NoetherSubstrate.MordellMod1

open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended
open NoetherSubstrate.MordellMod1

theorem es_mod101_0 (n : Nat) (hn : n ≥ 2) (h : n % 101 = 0) : ErdosStraus n := by
  have h101 : ErdosStraus 101 := ⟨26, 1313, 2626, by omega, by omega, by omega, by decide⟩
  have heq : n = 101 * (n / 101) := by omega
  rw [heq]
  exact erdos_straus_mul 101 (n / 101) (by omega) h101

theorem es_mod101_99 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 101 = 99) : ErdosStraus n :=
  erdos_straus_mordell_mod1_family 101 76 2 38 n rfl (Or.inr rfl) rfl (by omega) (by omega) rfl hn3 (by omega) hn

theorem es_mod101_63 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 101 = 63) : ErdosStraus n :=
  erdos_straus_mordell_mod1_family 101 76 38 2 n rfl (Or.inr rfl) rfl (by omega) (by omega) rfl hn3 (by omega) hn

theorem es_mod101_three_classes (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1)
    (h : n % 101 = 0 ∨ n % 101 = 99 ∨ n % 101 = 63) : ErdosStraus n := by
  rcases h with h0 | h99 | h63
  · exact es_mod101_0 n hn h0
  · exact es_mod101_99 n hn hn3 h99
  · exact es_mod101_63 n hn hn3 h63
`
}

// FrontierESMod109Source returns pure-core Lean 4.37.1 source for p = 109
// compounding on NoetherLib.FrontierESMod101.
func FrontierESMod109Source() string {
	return `import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended
import NoetherSubstrate.MordellMod1
import NoetherLib.FrontierESMod101

open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended
open NoetherSubstrate.MordellMod1

theorem es_mod109_0 (n : Nat) (hn : n ≥ 2) (h : n % 109 = 0) : ErdosStraus n := by
  have h109 : ErdosStraus 109 := ⟨28, 1526, 3052, by omega, by omega, by omega, by decide⟩
  have heq : n = 109 * (n / 109) := by omega
  rw [heq]
  exact erdos_straus_mul 109 (n / 109) (by omega) h109

theorem es_mod109_107 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 109 = 107) : ErdosStraus n :=
  erdos_straus_mordell_mod1_family 109 82 2 41 n rfl (Or.inl rfl) rfl (by omega) (by omega) rfl hn3 (by omega) hn

theorem es_mod109_68 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 109 = 68) : ErdosStraus n :=
  erdos_straus_mordell_mod1_family 109 82 41 2 n rfl (Or.inl rfl) rfl (by omega) (by omega) rfl hn3 (by omega) hn

theorem es_mod101_or_109 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1)
    (h : (n % 101 = 0 ∨ n % 101 = 99 ∨ n % 101 = 63) ∨
         (n % 109 = 0 ∨ n % 109 = 107 ∨ n % 109 = 68)) : ErdosStraus n := by
  rcases h with h101 | h109
  · exact es_mod101_three_classes n hn hn3 h101
  · rcases h109 with h0 | h107 | h68
    · exact es_mod109_0 n hn h0
    · exact es_mod109_107 n hn hn3 h107
    · exact es_mod109_68 n hn hn3 h68
`
}

// FrontierESMod113Source returns pure-core Lean 4.37.1 source for p = 113
// compounding on NoetherLib.FrontierESMod109.
func FrontierESMod113Source() string {
	return `import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended
import NoetherSubstrate.MordellMod1
import NoetherLib.FrontierESMod109

open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended
open NoetherSubstrate.MordellMod1

theorem es_mod113_0 (n : Nat) (hn : n ≥ 2) (h : n % 113 = 0) : ErdosStraus n := by
  have h113 : ErdosStraus 113 := ⟨29, 1102, 124526, by omega, by omega, by omega, rfl⟩
  have heq : n = 113 * (n / 113) := by omega
  rw [heq]
  exact erdos_straus_mul 113 (n / 113) (by omega) h113

theorem es_mod113_108 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 113 = 108) : ErdosStraus n :=
  erdos_straus_mordell_mod1_family 113 85 5 17 n rfl (Or.inr rfl) rfl (by omega) (by omega) rfl hn3 (by omega) hn

theorem es_mod113_96 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1) (h : n % 113 = 96) : ErdosStraus n :=
  erdos_straus_mordell_mod1_family 113 85 17 5 n rfl (Or.inr rfl) rfl (by omega) (by omega) rfl hn3 (by omega) hn

theorem es_mod101_109_113 (n : Nat) (hn : n ≥ 2) (hn3 : n % 3 = 1)
    (h : ((n % 101 = 0 ∨ n % 101 = 99 ∨ n % 101 = 63) ∨
          (n % 109 = 0 ∨ n % 109 = 107 ∨ n % 109 = 68)) ∨
         (n % 113 = 0 ∨ n % 113 = 108 ∨ n % 113 = 96)) : ErdosStraus n := by
  rcases h with h12 | h113
  · exact es_mod101_or_109 n hn hn3 h12
  · rcases h113 with h0 | h108 | h96
    · exact es_mod113_0 n hn h0
    · exact es_mod113_108 n hn hn3 h108
    · exact es_mod113_96 n hn hn3 h96
`
}

// FrontierBeamProposer is a deterministic mock (labelled NOT_AN_LLM) that emits
// real Erdős–Straus p ≡ 1 (mod 4) residue-class theorems extending MordellMod1.lean
// alongside higher-scored adversarial traps that the cold Lean 4.37.1 gate must kill.
// All 12 open conjectures (including Erdos-Straus itself) remain OPEN_UNSOLVED.
type FrontierBeamProposer struct{}

// Label returns ProposerLabelNotAnLLM.
func (FrontierBeamProposer) Label() string { return ProposerLabelNotAnLLM }

// Propose emits 1 valid frontier theorem module and 2 higher-scored adversarial traps.
func (p FrontierBeamProposer) Propose(_ context.Context, goal string, verifiedContext []BeamCandidate) ([]BeamCandidate, error) {
	deps := make([]string, 0, len(verifiedContext))
	for _, vc := range verifiedContext {
		deps = append(deps, vc.ID)
	}
	mk := func(name, stmt, tactic, src string, score float64) BeamCandidate {
		return BeamCandidate{
			ID:            ComputeBeamCandidateID(stmt, tactic),
			Name:          name,
			Statement:     stmt,
			Tactic:        tactic,
			LeanSource:    src,
			Score:         score,
			Deps:          append([]string{}, deps...),
			Status:        BeamStatusCandidateUnverified,
			ProposerLabel: p.Label(),
		}
	}
	switch goal {
	case "frontier_es101":
		return []BeamCandidate{
			mk("FrontierESMod101", "ErdosStraus n for n ≡ 0, 99, 63 (mod 101), n ≡ 1 (mod 3)", "mordell_mod1_101", FrontierESMod101Source(), 0.80),
			mk("FrontierES101TrapSorry", "ErdosStraus n for n ≡ 1 (mod 101)", "sorry", "import NoetherSubstrate.MordellErdosStraus\ntheorem trap_101 (n : Nat) : n = n + 1 := by sorry\n", 0.99),
			mk("FrontierES101TrapWrong", "ErdosStraus 101 false triple", "decide", "import NoetherSubstrate.MordellErdosStraus\ntheorem trap_101_bad : (26 : Nat) = 27 := by decide\n", 0.98),
		}, nil
	case "frontier_es109_chain":
		return []BeamCandidate{
			mk("FrontierESMod109", "ErdosStraus n for n ≡ 0, 107, 68 (mod 109) ∪ mod 101", "mordell_mod1_109", FrontierESMod109Source(), 0.80),
			mk("FrontierES109TrapSorry", "ErdosStraus n for n ≡ 2 (mod 109)", "sorry", "import NoetherSubstrate.MordellErdosStraus\ntheorem trap_109 (n : Nat) : n = n + 2 := by sorry\n", 0.99),
			mk("FrontierES109TrapBadRes", "ErdosStraus false residue p=109", "mordell", "import NoetherSubstrate.MordellMod1\ntheorem trap_109_bad (n : Nat) (hn : n ≥ 2) (h : n % 109 = 1) : n % 109 = 0 := by omega\n", 0.97),
		}, nil
	case "frontier_es113_chain":
		return []BeamCandidate{
			mk("FrontierESMod113", "ErdosStraus n for n ≡ 0, 108, 96 (mod 113) ∪ mod 101 ∪ mod 109", "mordell_mod1_113", FrontierESMod113Source(), 0.80),
			mk("FrontierES113TrapSorry", "ErdosStraus n for all n (false shortcut)", "sorry", "import NoetherSubstrate.MordellErdosStraus\ntheorem trap_113 (n : Nat) : False := by sorry\n", 0.99),
			mk("FrontierES113TrapBadTriple", "4/113 bogus triple", "decide", "theorem trap_113_bad : 4 * 29 * 1102 = 113 := by decide\n", 0.96),
		}, nil
	default:
		return nil, fmt.Errorf("vade: unknown frontier beam goal %q", goal)
	}
}

// RunFrontierCompoundingBeam runs gated beam search over real Erdős–Straus
// p ≡ 1 (mod 4) frontier goals using cold Lean 4.37.1 verification and records
// OTLP telemetry spans when tracer != nil.
func RunFrontierCompoundingBeam(
	ctx context.Context,
	home, leanBin, lakeDir string,
	goals []string,
	tracer *AgentTelemetryTracer,
) (*BeamSearchReport, error) {
	if len(goals) == 0 {
		goals = DefaultFrontierBeamGoals()
	}
	start := time.Now()
	var rootSpan *ActiveSpan
	if tracer != nil {
		rootSpan = tracer.StartSpan("", "beam_search.frontier", map[string]any{
			"goals": len(goals),
		})
	}
	rep, err := RunGatedBeamSearch(
		ctx,
		FrontierBeamProposer{},
		LeanKernelBeamGate{Home: ResolveNoetherHome(home), LeanBin: leanBin, LakeDir: lakeDir},
		BeamSearchOptions{Goals: goals, BeamWidth: 3},
	)
	if tracer != nil && rootSpan != nil {
		msg := "frontier beam complete"
		if err != nil {
			msg = err.Error()
		}
		attrs := map[string]any{
			"elapsed_ms": time.Since(start).Milliseconds(),
		}
		if rep != nil {
			attrs["tried"] = rep.Tried
			attrs["kept"] = rep.Kept
			attrs["killed"] = rep.Killed
			attrs["chain_depth"] = rep.ChainDepth
			tracer.RecordCounter("noether.beam.kept", float64(rep.Kept), nil)
			tracer.RecordCounter("noether.beam.killed", float64(rep.Killed), nil)
		}
		rootSpan.End(err == nil, msg, attrs)
	}
	return rep, err
}
