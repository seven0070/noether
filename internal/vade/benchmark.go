package vade

import (
	"context"
	"fmt"
	"strings"
	"time"
)

// BenchmarkCase pairs a benchmark conjecture with whether it is expected to be refuted.
type BenchmarkCase struct {
	Conjecture    LeanConjecture `json:"conjecture"`
	ExpectRefuted bool           `json:"expect_refuted,omitempty"`
}

// DomainScore summarizes honest benchmark results for one domain.
type DomainScore struct {
	Total   int `json:"total"`
	Proved  int `json:"proved"`
	Refuted int `json:"refuted"`
	Unknown int `json:"unknown"`
}

// BenchmarkReport aggregates honest metrics from RunFrontierBenchmark.
type BenchmarkReport struct {
	Suite               string                 `json:"suite,omitempty"`
	Total               int                    `json:"total"`
	ExpectedTrue        int                    `json:"expected_true"`
	ExpectedFalse       int                    `json:"expected_false"`
	Proved              int                    `json:"proved"`
	Refuted             int                    `json:"refuted"`
	Unknown             int                    `json:"unknown"`
	TrueProveRate       float64                `json:"true_prove_rate"`
	FalseCatchRate      float64                `json:"false_catch_rate"`
	ZeroCallRefutations int                    `json:"zero_call_refutations"`
	DecomposedCount     int                    `json:"decomposed_count"`
	AbsorbedLemmasCount int                    `json:"absorbed_lemmas_count,omitempty"`
	BlockedRepeatsCount int                    `json:"blocked_repeats_count,omitempty"`
	StoppedEarlyCount   int                    `json:"stopped_early_count,omitempty"`
	LibrarySize         int                    `json:"library_size"`
	MemoryHits          int                    `json:"memory_hits"`
	ElapsedMs           int64                  `json:"elapsed_ms"`
	Escalation          *EscalationStats       `json:"escalation,omitempty"`
	Comparison          *BenchmarkComparison   `json:"comparison,omitempty"`
	PassesRun           int                    `json:"passes_run,omitempty"`
	CarryoverRescued    []string               `json:"carryover_rescued,omitempty"`
	ByDomain            map[string]DomainScore `json:"by_domain"`
	Outcomes            []LeanProofOutcome     `json:"outcomes"`
}

// FrontierBenchmarkSuite returns the 12-problem pure-Lean-4 Stair 12 benchmark suite
// spanning number theory, algebra, conjunction decomposition, and false traps.
func FrontierBenchmarkSuite() []BenchmarkCase {
	return []BenchmarkCase{
		// Number theory (4)
		{Conjecture: LeanConjecture{Name: "nt_even_sq_mod4", Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "nt_odd_sq_mod4", Statement: "∀ n : Nat, (2 * n + 1) * (2 * n + 1) % 4 = 1", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "nt_sum_even_sq_mod4", Statement: "∀ a b : Nat, ((2 * a) * (2 * a) + (2 * b) * (2 * b)) % 4 = 0", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "nt_even_cube_mod8", Statement: "∀ n : Nat, (2 * n) * (2 * n) * (2 * n) % 8 = 0", Domain: "number_theory"}},
		// Algebra (3)
		{Conjecture: LeanConjecture{Name: "alg_binomial_sq_nat", Statement: "∀ a b : Nat, (a + b) * (a + b) = a * a + 2 * a * b + b * b", Domain: "algebra"}},
		{Conjecture: LeanConjecture{Name: "alg_diff_of_sq_nat", Statement: "∀ a b : Nat, b ≤ a → (a - b) * (a + b) = a * a - b * b", Domain: "algebra"}},
		{Conjecture: LeanConjecture{Name: "alg_am_gm_nat", Statement: "∀ a b : Nat, 2 * a * b ≤ a * a + b * b", Domain: "algebra"}},
		// Decomposition (2)
		{Conjecture: LeanConjecture{Name: "decomp_even_and_listlen", Statement: "∀ n : Nat, (2 * n) % 2 = 0 ∧ [n, n].length = 2", Domain: "decomposition"}},
		{Conjecture: LeanConjecture{Name: "decomp_mod2_and_add_comm", Statement: "∀ a b : Nat, (2 * a + 2 * b) % 2 = 0 ∧ [a, b].length = 2", Domain: "decomposition"}},
		// False traps (3) — must be caught by Stair 7 with 0 AI/proposer calls
		{Conjecture: LeanConjecture{Name: "trap_odd_sq_mod4_zero", Statement: "∀ n : Nat, (2 * n + 1) * (2 * n + 1) % 4 = 0", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "trap_add_eq_mul", Statement: "∀ a b : Nat, a + b = a * b", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "trap_sq_lt_50", Statement: "∀ n : Nat, n < 10 → n * n < 50", Domain: "false_traps"}, ExpectRefuted: true},
	}
}

// RunFrontierBenchmark executes suite using RunProofBatch (or RunCurriculumBatch
// when cfg.Passes > 1) and computes an honest scorecard without inflating any unverified outcome.
func RunFrontierBenchmark(ctx context.Context, suite []BenchmarkCase, lib *LemmaLibrary, proposer LeanProposer, decomposer LeanDecomposer, cfg BatchConfig) (*BenchmarkReport, error) {
	start := time.Now()
	conjs := make([]LeanConjecture, len(suite))
	for i, c := range suite {
		conjs[i] = c.Conjecture
	}

	hitsBefore := 0
	if mg, ok := proposer.(*MemoryGuidedProposer); ok {
		hitsBefore = mg.Hits()
	}

	var outcomes []LeanProofOutcome
	var err error
	passesRun := 1
	var rescued []string
	if cfg.Passes > 1 {
		var curRep *CurriculumReport
		curRep, err = RunCurriculumBatch(ctx, conjs, lib, proposer, decomposer, cfg, cfg.Passes)
		if err == nil {
			outcomes = curRep.Outcomes
			passesRun = curRep.PassesRun
			rescued = curRep.CarryoverRescued
		}
	} else {
		outcomes, err = RunProofBatch(ctx, conjs, lib, proposer, decomposer, cfg)
	}
	if err != nil {
		return nil, err
	}

	hitsAfter := hitsBefore
	if mg, ok := proposer.(*MemoryGuidedProposer); ok {
		hitsAfter = mg.Hits()
	}

	rep := &BenchmarkReport{
		Total:            len(suite),
		PassesRun:        passesRun,
		CarryoverRescued: rescued,
		ByDomain:         make(map[string]DomainScore),
		Outcomes:         outcomes,
	}

	for i, c := range suite {
		out := outcomes[i]
		dom := c.Conjecture.Domain
		if dom == "" {
			dom = "default"
		}
		ds := rep.ByDomain[dom]
		ds.Total++

		if c.ExpectRefuted {
			rep.ExpectedFalse++
		} else {
			rep.ExpectedTrue++
		}

		switch {
		case out.EpistemicStatus == "PROVED" && out.VerifiedByLean:
			rep.Proved++
			ds.Proved++
		case out.EpistemicStatus == "REFUTED" && out.VerifiedByLean:
			rep.Refuted++
			ds.Refuted++
			if out.Attempts == 0 {
				rep.ZeroCallRefutations++
			}
		default:
			rep.Unknown++
			ds.Unknown++
		}
		if out.Decomposed {
			rep.DecomposedCount++
		}
		rep.AbsorbedLemmasCount += len(out.AbsorbedLemmas)
		rep.BlockedRepeatsCount += out.BlockedRepeats
		if out.StoppedEarly {
			rep.StoppedEarlyCount++
		}
		rep.ByDomain[dom] = ds
	}

	if rep.ExpectedTrue > 0 {
		rep.TrueProveRate = float64(rep.Proved) / float64(rep.ExpectedTrue)
	}
	if rep.ExpectedFalse > 0 {
		rep.FalseCatchRate = float64(rep.Refuted) / float64(rep.ExpectedFalse)
	}
	if lib != nil {
		rep.LibrarySize = len(lib.Names())
	}
	rep.MemoryHits = hitsAfter - hitsBefore
	rep.ElapsedMs = time.Since(start).Milliseconds()
	if esc, ok := proposer.(*EscalatingProposer); ok {
		st := esc.Stats()
		rep.Escalation = &st
	}
	return rep, nil
}

// ResolveBenchmarkSuite resolves a named benchmark suite including "frontier30",
// "apex40", "compose30", "universal40", and "analysis40" ("frontier", "frontier30",
// "apex40", "compose30", "universal40", "analysis40", "olympiad30", "master50",
// "int", or "all").
func ResolveBenchmarkSuite(name string) ([]BenchmarkCase, error) {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "frontier30":
		return Frontier30Benchmark(), nil
	case "apex40":
		return Apex40Benchmark(), nil
	case "compose30":
		return Compose30Benchmark(), nil
	case "universal40":
		return Universal40Benchmark(), nil
	case "analysis40":
		return Analysis40Benchmark(), nil
	case "all":
		base, err := SelectBenchmarkSuite("all")
		if err != nil {
			return nil, err
		}
		seen := make(map[string]struct{}, len(base)+180)
		out := make([]BenchmarkCase, 0, len(base)+180)
		for _, c := range base {
			seen[c.Conjecture.Name] = struct{}{}
			out = append(out, c)
		}
		for _, extra := range [][]BenchmarkCase{Frontier30Benchmark(), Apex40Benchmark(), Compose30Benchmark(), Universal40Benchmark(), Analysis40Benchmark()} {
			for _, c := range extra {
				if _, dup := seen[c.Conjecture.Name]; dup {
					continue
				}
				seen[c.Conjecture.Name] = struct{}{}
				out = append(out, c)
			}
		}
		return out, nil
	default:
		suite, err := SelectBenchmarkSuite(name)
		if err != nil {
			return nil, fmt.Errorf("unknown benchmark suite %q (expected frontier|frontier30|apex40|compose30|universal40|analysis40|olympiad30|master50|int|all)", name)
		}
		return suite, nil
	}
}
