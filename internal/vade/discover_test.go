package vade

import (
	"os"
	"context"
	"os/exec"
	"strings"
	"testing"
)

type duplicateStubGenerator struct {
	calls int
}

func (g *duplicateStubGenerator) Generate(_ context.Context, _ string, _ int, _ []VerifiedLemma, _ []string, _ int) ([]LeanConjecture, error) {
	g.calls++
	return []LeanConjecture{
		// Exact duplicate of a prelude lemma under a different name:
		{Name: "renamed_even_sq", Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0", Domain: "number_theory"},
		// Invalid identifier (dotted):
		{Name: "Bad.Ident", Statement: "∀ n : Nat, n = n", Domain: "algebra"},
		// Forbidden token in statement:
		{Name: "bad_sorry_stmt", Statement: "∀ n : Nat, n = n -- sorry", Domain: "algebra"},
		// Genuinely novel true theorem:
		{Name: "novel_add_zero_comm", Statement: "∀ a b : Nat, a + b + 0 = b + a", Domain: "algebra"},
	}, nil
}

func TestParseGeneratedConjecturesFiltersUnsafe(t *testing.T) {
	raw := "```json\n" + `[
		{"name": "disc_r1_valid", "statement": "∀ n : Nat, (4 * n) % 4 = 0", "domain": "number_theory"},
		{"name": "Bad.Dotted", "statement": "∀ n : Nat, n = n", "domain": "algebra"},
		{"name": "disc_r1_evil", "statement": "∀ n : Nat, sorry", "domain": "algebra"},
		{"name": "disc_r1_ok2", "statement": "∀ a b : Nat, a + b = b + a"}
	]` + "\n```"

	got, err := parseGeneratedConjectures(raw, "mixed", 10)
	if err != nil {
		t.Fatalf("parseGeneratedConjectures failed: %v", err)
	}
	if len(got) != 2 {
		t.Fatalf("expected 2 valid conjectures, got %d: %+v", len(got), got)
	}
	if got[0].Name != "disc_r1_valid" || got[0].Domain != "number_theory" {
		t.Fatalf("unexpected first conjecture: %+v", got[0])
	}
	if got[1].Name != "disc_r1_ok2" || got[1].Domain != "mixed" {
		t.Fatalf("unexpected second conjecture: %+v", got[1])
	}
}

func TestRunDiscoveryLoopOfflineEndToEnd(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	before := len(lib.Names())

	rep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "mixed",
			Rounds:             2,
			CandidatesPerRound: 4,
			MaxAttempts:        3,
			Batch: BatchConfig{
				Workers:          2,
				LeanBin:          leanBin,
				OutDir:           t.TempDir(),
				Decompose:        true,
				DecomposeOpts:    DecomposeOptions{DirectAttempts: 2, MaxSubLemmas: 3, SubAttempts: 3},
				MaxContextLemmas: 16,
			},
		},
		lib,
		OfflineConjectureGenerator{},
		OfflineTacticProposer{},
		OfflinePatternDecomposer{},
	)
	if err != nil {
		t.Fatalf("RunDiscoveryLoop failed: %v", err)
	}
	if rep.RoundsCompleted != 2 {
		t.Fatalf("expected 2 rounds completed, got %d", rep.RoundsCompleted)
	}
	if rep.TotalProved < 5 {
		t.Fatalf("expected at least 5 newly proved theorems across 2 rounds, got %d (report=%+v)", rep.TotalProved, rep)
	}
	if rep.TotalRefuted < 2 {
		t.Fatalf("expected at least 2 refuted false traps, got %d", rep.TotalRefuted)
	}
	if rep.ZeroCallRefutations != rep.TotalRefuted {
		t.Fatalf("expected all refutations to be zero-call, got %d/%d", rep.ZeroCallRefutations, rep.TotalRefuted)
	}
	if rep.LibrarySizeAfter <= before {
		t.Fatalf("expected library to grow beyond %d, got %d", before, rep.LibrarySizeAfter)
	}
}

func TestRunDiscoveryLoopDeduplicatesRenamedStatements(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed on PATH")
	}

	lib := NewLemmaLibrary()
	LoadPreludeInto(lib)
	gen := &duplicateStubGenerator{}

	rep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "mixed",
			Rounds:             2,
			CandidatesPerRound: 4,
			MaxAttempts:        2,
			Batch: BatchConfig{
				Workers: 1,
				LeanBin: leanBin,
				OutDir:  t.TempDir(),
			},
		},
		lib,
		gen,
		OfflineTacticProposer{},
		nil,
	)
	if err != nil {
		t.Fatalf("RunDiscoveryLoop failed: %v", err)
	}
	// Round 1 should skip 3 invalid/duplicate candidates and prove 1 novel theorem.
	// Round 2 should skip all 4 because novel_add_zero_comm is already seen.
	if rep.TotalProved != 1 {
		t.Fatalf("expected exactly 1 novel proved theorem, got %d", rep.TotalProved)
	}
	if rep.TotalSkipped != 7 {
		t.Fatalf("expected 7 skipped duplicates/invalid across 2 rounds, got %d", rep.TotalSkipped)
	}
}

func TestDiscoverCrossDomainTemplatesIntegrityAndNovelty(t *testing.T) {
	// Ensure all 4 new cross-domain discovery template families have valid Lean
	// identifiers/statements, unique names/statements, and zero overlap with any
	// existing benchmark suite or NoetherPrelude.
	existingNames := make(map[string]string)
	existingStmts := make(map[string]string)
	addExisting := func(source, name, stmt string) {
		existingNames[name] = source
		existingStmts[normalizeStatementKey(stmt)] = source + ":" + name
	}
	for _, l := range NoetherPrelude() {
		addExisting("NoetherPrelude", l.Name, l.Statement)
	}
	for _, suiteSpec := range []struct {
		name  string
		cases []BenchmarkCase
	}{
		{"Frontier12", FrontierBenchmarkSuite()},
		{"Int10", IntBenchmarkSuite()},
		{"Olympiad30", Olympiad30BenchmarkSuite()},
		{"Master50", Master50BenchmarkSuite()},
		{"Frontier30", Frontier30Benchmark()},
		{"Apex40", Apex40Benchmark()},
		{"Compose30", Compose30Benchmark()},
	} {
		for _, c := range suiteSpec.cases {
			addExisting(suiteSpec.name, c.Conjecture.Name, c.Conjecture.Statement)
		}
	}
	for _, c := range offlineDiscoveryCatalog {
		addExisting("LegacyDiscoveryCatalog", c.Name, c.Statement)
	}

	domains := []string{"pell_diophantine", "prime_field", "extremal_graphs", "composed_theorems"}
	seenNames := make(map[string]bool)
	seenStmts := make(map[string]string)

	for _, dom := range domains {
		cands, err := OfflineConjectureGenerator{}.Generate(context.Background(), dom, 1, nil, nil, 50)
		if err != nil {
			t.Fatalf("Generate(%q) failed: %v", dom, err)
		}
		if len(cands) < 6 {
			t.Fatalf("expected at least 6 templates for domain %q, got %d", dom, len(cands))
		}
		for _, c := range cands {
			if c.Domain != dom {
				t.Fatalf("Generate(%q) emitted wrong domain %q for %q", dom, c.Domain, c.Name)
			}
			if err := ValidateLeanIdent(c.Name); err != nil {
				t.Fatalf("invalid Lean identifier %q in %q: %v", c.Name, dom, err)
			}
			if err := ValidateLeanStatement(c.Statement); err != nil {
				t.Fatalf("invalid Lean statement for %q in %q: %v", c.Name, dom, err)
			}
			if seenNames[c.Name] {
				t.Fatalf("duplicate discovery template name %q", c.Name)
			}
			seenNames[c.Name] = true
			if src, dup := existingNames[c.Name]; dup {
				t.Fatalf("discovery template %q collides with %s", c.Name, src)
			}
			norm := normalizeStatementKey(c.Statement)
			if prev, dup := seenStmts[norm]; dup {
				t.Fatalf("duplicate discovery statement between %q and %q", prev, c.Name)
			}
			seenStmts[norm] = c.Name
			if src, dup := existingStmts[norm]; dup {
				t.Fatalf("discovery template %q duplicates existing %s statement: %q", c.Name, src, c.Statement)
			}

			isTrap := strings.Contains(c.Name, "_trap_")
			if isTrap {
				if hit, ok := SynthesizeSymbolicProof(c.Statement); ok {
					t.Fatalf("symbolic engines must reject false trap %q, got engine=%q", c.Name, hit.Engine)
				}
				continue
			}
			if dom == "composed_theorems" {
				if atomHit, ok := SynthesizeAtomicSymbolicProof(c.Statement); ok {
					t.Fatalf("composed_theorems template %q must require Stage-2 composer, but atomic engine %q claimed it", c.Name, atomHit.Engine)
				}
				hit, ok := SynthesizeSymbolicProof(c.Statement)
				if !ok || hit.Engine != SymbolicEngineMultiStepComposer {
					t.Fatalf("composed_theorems template %q expected engine=%q, got (%q, %v)", c.Name, SymbolicEngineMultiStepComposer, hit.Engine, ok)
				}
			}
		}
	}

	// Verify "mixed" preserves the 16 legacy entries at the front and appends all 4 new domains.
	mixedAll, err := OfflineConjectureGenerator{}.Generate(context.Background(), "mixed", 1, nil, nil, 200)
	if err != nil {
		t.Fatalf("Generate(mixed) failed: %v", err)
	}
	if len(mixedAll) <= len(offlineDiscoveryCatalog) {
		t.Fatalf("expected mixed catalog to grow beyond legacy %d entries, got %d", len(offlineDiscoveryCatalog), len(mixedAll))
	}
	for i, legacy := range offlineDiscoveryCatalog {
		if mixedAll[i].Name != legacy.Name {
			t.Fatalf("mixed[%d]=%q, want legacy %q to preserve backwards compatibility", i, mixedAll[i].Name, legacy.Name)
		}
	}
	mixedDomains := make(map[string]int)
	for _, c := range mixedAll[len(offlineDiscoveryCatalog):] {
		mixedDomains[c.Domain]++
	}
	for _, dom := range domains {
		if mixedDomains[dom] < 6 {
			t.Fatalf("mixed stream missing sufficient %q templates: got %d", dom, mixedDomains[dom])
		}
	}
}

func TestDiscoverOfflineCrossDomainZeroAIAndMembrane(t *testing.T) {
	leanBin := findLeanBinary(t)

	neverAI := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatalf("AI proposer must never be invoked in offline zero-AI discovery for %q", conj.Name)
		return "", nil
	}}

	domainCases := []struct {
		domain          string
		rounds          int
		perRound        int
		minProved       int
		minRefuted      int
		wantEngineNames []string
		wantMinComposer int
	}{
		{
			domain:          "pell_diophantine",
			rounds:          3,
			perRound:        3,
			minProved:       8,
			minRefuted:      1,
			wantEngineNames: []string{SymbolicEngineOrderDivDescent, SymbolicEngineQuotientRing},
		},
		{
			domain:          "prime_field",
			rounds:          3,
			perRound:        3,
			minProved:       8,
			minRefuted:      1,
			wantEngineNames: []string{SymbolicEnginePrimeNTField},
		},
		{
			domain:          "extremal_graphs",
			rounds:          2,
			perRound:        3,
			minProved:       6,
			minRefuted:      0,
			wantEngineNames: []string{SymbolicEngineCombGraph, SymbolicEngineOrderDivDescent, SymbolicEngineMultiStepComposer},
			wantMinComposer: 2,
		},
		{
			domain:          "composed_theorems",
			rounds:          3,
			perRound:        4,
			minProved:       11,
			minRefuted:      1,
			wantEngineNames: []string{SymbolicEngineMultiStepComposer},
			wantMinComposer: 11,
		},
	}

	for _, dc := range domainCases {
		dc := dc
		t.Run(dc.domain, func(t *testing.T) {
			lib := NewLemmaLibrary()
			LoadPreludeInto(lib)
			before := len(lib.Names())

			ep := NewEscalatingProposer(NewStrategyMemory(), neverAI, neverAI, 2)
			membrane := NewProofMembrane()
			ctx := WithProofMembrane(context.Background(), membrane)

			rep, err := RunDiscoveryLoop(
				ctx,
				DiscoveryConfig{
					Domain:             dc.domain,
					Rounds:             dc.rounds,
					CandidatesPerRound: dc.perRound,
					MaxAttempts:        2,
					Batch: BatchConfig{
						Workers:          4,
						LeanBin:          leanBin,
						OutDir:           t.TempDir(),
						Decompose:        false,
						MaxContextLemmas: 16,
					},
				},
				lib,
				OfflineConjectureGenerator{},
				ep,
				nil,
			)
			if err != nil {
				t.Fatalf("RunDiscoveryLoop(%q) failed: %v", dc.domain, err)
			}
			if rep.TotalProved < dc.minProved {
				t.Fatalf("domain %q: expected >= %d proved, got %d (unknown=%d refuted=%d)", dc.domain, dc.minProved, rep.TotalProved, rep.TotalUnknown, rep.TotalRefuted)
			}
			if rep.TotalUnknown != 0 {
				for _, rr := range rep.Rounds {
					for _, o := range rr.Outcomes {
						if o.EpistemicStatus != "PROVED" && o.EpistemicStatus != "REFUTED" {
							t.Errorf("domain %q unproved outcome %s: status=%s err=%s", dc.domain, o.Name, o.EpistemicStatus, o.LastError)
						}
					}
				}
				t.Fatalf("domain %q: expected 0 UNKNOWN outcomes, got %d", dc.domain, rep.TotalUnknown)
			}
			if rep.TotalRefuted < dc.minRefuted {
				t.Fatalf("domain %q: expected >= %d refuted traps, got %d", dc.domain, dc.minRefuted, rep.TotalRefuted)
			}
			if rep.ZeroCallRefutations != rep.TotalRefuted {
				t.Fatalf("domain %q: expected all refutations zero-call, got %d/%d", dc.domain, rep.ZeroCallRefutations, rep.TotalRefuted)
			}
			if rep.LibrarySizeAfter != before+rep.TotalProved {
				t.Fatalf("domain %q: expected library %d -> %d, got %d", dc.domain, before, before+rep.TotalProved, rep.LibrarySizeAfter)
			}
			if rep.Escalation == nil {
				t.Fatalf("domain %q: expected Escalation telemetry populated", dc.domain)
			}
			if rep.Escalation.PrimaryCalls != 0 || rep.Escalation.EscalatedCalls != 0 {
				t.Fatalf("domain %q: expected 0 AI calls, got %+v", dc.domain, rep.Escalation)
			}
			for _, wantEng := range dc.wantEngineNames {
				if rep.Escalation.SymbolicEngineHits[wantEng] < 1 {
					t.Fatalf("domain %q: expected SymbolicEngineHits[%q] >= 1, got %+v", dc.domain, wantEng, rep.Escalation.SymbolicEngineHits)
				}
			}
			if dc.wantMinComposer > 0 && rep.Escalation.SymbolicEngineHits[SymbolicEngineMultiStepComposer] < dc.wantMinComposer {
				t.Fatalf("domain %q: expected multi_step_composer hits >= %d, got %+v", dc.domain, dc.wantMinComposer, rep.Escalation.SymbolicEngineHits)
			}

			for _, rr := range rep.Rounds {
				for _, o := range rr.Outcomes {
					if !o.VerifiedByLean {
						t.Fatalf("domain %q outcome %q not VerifiedByLean: %+v", dc.domain, o.Name, o)
					}
					if strings.Contains(o.Axioms, "sorryAx") {
						t.Fatalf("domain %q outcome %q used sorryAx: %s", dc.domain, o.Name, o.Axioms)
					}
					if strings.Contains(o.Axioms, "ofReduceBool") || strings.Contains(o.Axioms, "trustCompiler") {
						t.Fatalf("domain %q outcome %q used unsafe compiler axiom: %s", dc.domain, o.Name, o.Axioms)
					}
				}
			}
			t.Logf("domain=%s proved=%d refuted=%d(zero_call=%d) engines=%v elapsed=%dms",
				dc.domain, rep.TotalProved, rep.TotalRefuted, rep.ZeroCallRefutations,
				rep.Escalation.SymbolicEngineHits, rep.ElapsedMs)
		})
	}
}

type membraneDiscoveryStubGen struct{}

func (membraneDiscoveryStubGen) Generate(_ context.Context, _ string, round int, _ []VerifiedLemma, _ []string, _ int) ([]LeanConjecture, error) {
	if round > 1 {
		return nil, nil
	}
	return []LeanConjecture{
		// Solved on attempt 1 by Stage-2 multi_step_composer (0 AI calls):
		{
			Name:      "mem_disc_composed_ok",
			Statement: "∀ a b : Nat, a ^ 2 = 10 * b ^ 2 → a ^ 3 + 2 * a * b + b ^ 3 = 0",
			Domain:    "composed_theorems",
		},
		// Declined by symbolic engines so scripted repeating proposer exercises ProofMembrane anti-repetition gate:
		{
			Name:      "mem_disc_repeat_guarded",
			Statement: "∀ a b : Nat, a + b + 0 = b + a",
			Domain:    "algebra",
		},
	}, nil
}

func TestDiscoverOfflineWithMembraneAndComposer(t *testing.T) {
	leanBin := findLeanBinary(t)

	// 1. Pure OfflineTacticProposer + OfflineConjectureGenerator on composed_theorems.
	offLib := NewLemmaLibrary()
	offRep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "composed_theorems",
			Rounds:             1,
			CandidatesPerRound: 2,
			MaxAttempts:        1,
			Batch: BatchConfig{
				Workers: 2,
				LeanBin: leanBin,
				OutDir:  t.TempDir(),
			},
		},
		offLib,
		OfflineConjectureGenerator{},
		OfflineTacticProposer{},
		nil,
	)
	if err != nil {
		t.Fatalf("offline composed_theorems RunDiscoveryLoop failed: %v", err)
	}
	if offRep.TotalProved != 2 || offRep.TotalUnknown != 0 {
		t.Fatalf("expected 2/2 composed_theorems proved by OfflineTacticProposer on attempt 1, got %+v", offRep)
	}
	for _, o := range offRep.Rounds[0].Outcomes {
		if !o.VerifiedByLean || strings.Contains(o.Axioms, "sorryAx") || strings.Contains(o.Axioms, "ofReduceBool") {
			t.Fatalf("offline composed outcome %q failed verification/axiom check: %+v", o.Name, o)
		}
	}

	// 2. Primary repeats a broken tactic "rfl" so ProofMembrane blocks the duplicate
	// in 0ms and pivots to the escalated tactic "omega" on the algebra conjecture,
	// while the composed conjecture is proved at Tier 1.5 with 0 AI calls.
	lib := NewLemmaLibrary()
	primary := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return "rfl", nil
	}}
	escalated := scriptedProposer{fn: func(_ context.Context, _ LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		return "omega", nil
	}}
	ep := NewEscalatingProposer(NewStrategyMemory(), primary, escalated, 4)

	rep, err := RunDiscoveryLoop(
		context.Background(),
		DiscoveryConfig{
			Domain:             "composed_theorems",
			Rounds:             1,
			CandidatesPerRound: 2,
			MaxAttempts:        5,
			Batch: BatchConfig{
				Workers: 1,
				LeanBin: leanBin,
				OutDir:  t.TempDir(),
			},
		},
		lib,
		membraneDiscoveryStubGen{},
		ep,
		nil,
	)
	if err != nil {
		t.Fatalf("RunDiscoveryLoop failed: %v", err)
	}
	if rep.TotalProved != 2 {
		t.Fatalf("expected 2 proved theorems (1 composed + 1 membrane-pivoted), got %d (rep=%+v)", rep.TotalProved, rep)
	}
	if rep.TotalBlockedRepeats < 1 {
		t.Fatalf("expected ProofMembrane to block at least 1 repeated failing tactic, got TotalBlockedRepeats=%d", rep.TotalBlockedRepeats)
	}
	if rep.Escalation == nil || rep.Escalation.SymbolicEngineHits[SymbolicEngineMultiStepComposer] != 1 {
		t.Fatalf("expected 1 multi_step_composer hit in Escalation telemetry, got %+v", rep.Escalation)
	}
	for _, o := range rep.Rounds[0].Outcomes {
		if strings.Contains(o.Axioms, "sorryAx") || strings.Contains(o.Axioms, "ofReduceBool") {
			t.Fatalf("outcome %q used forbidden axiom: %s", o.Name, o.Axioms)
		}
	}
}
