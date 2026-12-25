package vade

import (
	"fmt"
	"sort"
	"strings"
)

// BenchmarkComparison quantifies exact improvements and regressions between a
// baseline BenchmarkReport and a new candidate BenchmarkReport.
type BenchmarkComparison struct {
	ProvedDelta        int      `json:"proved_delta"`
	RefutedDelta       int      `json:"refuted_delta"`
	TrueProveRateDelta float64  `json:"true_prove_rate_delta"`
	ElapsedDeltaMs     int64    `json:"elapsed_delta_ms"`
	NewlyProved        []string `json:"newly_proved,omitempty"`
	Regressions        []string `json:"regressions,omitempty"`
}

// Olympiad30BenchmarkSuite returns the 30-problem Stair 15 multi-domain
// Olympiad/Putnam-style benchmark suite in core Lean 4 (zero Mathlib):
//   - 10 Number Theory & Modular Arithmetic theorems
//   -  8 Signed Int & Divisibility/GCD theorems
//   -  7 Olympiad Inequalities & Induction theorems
//   -  5 Subtle Multi-Domain False Traps (Nat + signed Int, 0-call refutation)
func Olympiad30BenchmarkSuite() []BenchmarkCase {
	return []BenchmarkCase{
		// Number Theory & Modular Arithmetic (10)
		{Conjecture: LeanConjecture{Name: "oly_fermat_little_5", Statement: "∀ n : Nat, (n ^ 5) % 5 = n % 5", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_fermat_little_7", Statement: "∀ n : Nat, (n ^ 7) % 7 = n % 7", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_fifth_pow_mod30", Statement: "∀ n : Nat, (n ^ 5) % 30 = n % 30", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_sum_two_sq_mod4_ne3", Statement: "∀ a b : Nat, (a * a + b * b) % 4 ≠ 3", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_sum_three_sq_mod8_ne7", Statement: "∀ a b c : Nat, (a * a + b * b + c * c) % 8 ≠ 7", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_pell_mod3_no_sol", Statement: "∀ x y : Nat, x * x ≠ 3 * y * y + 2", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_odd_sq_mod8_eq1", Statement: "∀ n : Nat, ((2 * n + 1) * (2 * n + 1)) % 8 = 1", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_consec3_mod6", Statement: "∀ n : Nat, (n * (n + 1) * (n + 2)) % 6 = 0", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_sum_two_sq_div7_49", Statement: "∀ a b : Nat, (a * a + b * b) % 7 = 0 → (a * a + b * b) % 49 = 0", Domain: "number_theory"}},
		{Conjecture: LeanConjecture{Name: "oly_sq_mod5_ne2_ne3", Statement: "∀ n : Nat, (n * n) % 5 ≠ 2 ∧ (n * n) % 5 ≠ 3", Domain: "number_theory"}},

		// Signed Int & Divisibility / GCD (8)
		{Conjecture: LeanConjecture{Name: "oly_int_sq_nonneg", Statement: "∀ a : Int, 0 ≤ a * a", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_int_am_gm2", Statement: "∀ a b : Int, 2 * a * b ≤ a * a + b * b", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_int_3var_quad", Statement: "∀ a b c : Int, a * b + b * c + c * a ≤ a * a + b * b + c * c", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_int_cauchy_schwarz_2d", Statement: "∀ a b c d : Int, (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_int_pythagorean_dvd60", Statement: "∀ a b c : Int, a * a + b * b = c * c → (60 : Int) ∣ a * b * c", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_int_seven_dvd_three_cubes", Statement: "∀ a b c : Int, (7 : Int) ∣ a * a * a + b * b * b + c * c * c → (7 : Int) ∣ a * b * c", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_gcd_dvd_linear_comb", Statement: "∀ a b k m : Nat, Nat.gcd a b ∣ (k * a + m * b)", Domain: "int_divisibility"}},
		{Conjecture: LeanConjecture{Name: "oly_int_diff_sq", Statement: "∀ a b : Int, (a - b) * (a + b) = a * a - b * b", Domain: "int_divisibility"}},

		// Olympiad Inequalities & Induction (7)
		{Conjecture: LeanConjecture{Name: "oly_cubic_ineq_nat", Statement: "∀ a b : Nat, a * a * b + a * b * b ≤ a * a * a + b * b * b", Domain: "inequalities"}},
		{Conjecture: LeanConjecture{Name: "oly_3var_am_gm_nat", Statement: "∀ a b c : Nat, 3 * a * b * c ≤ a * a * a + b * b * b + c * c * c", Domain: "inequalities"}},
		{Conjecture: LeanConjecture{Name: "oly_schur_deg1_nat", Statement: "∀ a b c : Nat, a * a * (b + c) + b * b * (c + a) + c * c * (a + b) ≤ a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c", Domain: "inequalities"}},
		{Conjecture: LeanConjecture{Name: "oly_quartic_sym_nat", Statement: "∀ a b c : Nat, a * b * c * (a + b + c) ≤ a ^ 4 + b ^ 4 + c ^ 4", Domain: "inequalities"}},
		{Conjecture: LeanConjecture{Name: "oly_brahmagupta_nat", Statement: "∀ a b c d : Nat, (a * a + b * b) * (c * c + d * d) = (a * c + b * d) * (a * c + b * d) + (if a * d ≥ b * c then (a * d - b * c) * (a * d - b * c) else (b * c - a * d) * (b * c - a * d))", Domain: "inequalities"}},
		{Conjecture: LeanConjecture{Name: "oly_bernoulli_nat", Statement: "∀ n x : Nat, 1 + n * x ≤ (1 + x) ^ n", Domain: "inequalities"}},
		{Conjecture: LeanConjecture{Name: "oly_pow2_gt_sq", Statement: "∀ n : Nat, 5 ≤ n → n * n < 2 ^ n", Domain: "inequalities"}},

		// Subtle Multi-Domain False Traps (5) — Nat + signed Int, must refute with 0 AI calls
		{Conjecture: LeanConjecture{Name: "oly_trap_int_cube_nonneg", Statement: "∀ a : Int, 0 ≤ a * a * a", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "oly_trap_int_add_ge_left", Statement: "∀ a b : Int, a ≤ a + b", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "oly_trap_nat_pow2_gt_sq_all", Statement: "∀ n : Nat, n * n < 2 ^ n", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "oly_trap_fermat_mod4", Statement: "∀ n : Nat, (n ^ 4) % 4 = n % 4", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "oly_trap_int_sum_ge_prod", Statement: "∀ a b : Int, a + b ≥ a * b", Domain: "false_traps"}, ExpectRefuted: true},
	}
}

// IntBenchmarkSuite returns a focused 10-problem signed Int & divisibility suite.
func IntBenchmarkSuite() []BenchmarkCase {
	return []BenchmarkCase{
		{Conjecture: LeanConjecture{Name: "int_sq_nonneg", Statement: "∀ a : Int, 0 ≤ a * a", Domain: "int"}},
		{Conjecture: LeanConjecture{Name: "int_add_sq", Statement: "∀ a b : Int, (a + b) * (a + b) = a * a + 2 * a * b + b * b", Domain: "int"}},
		{Conjecture: LeanConjecture{Name: "int_diff_sq", Statement: "∀ a b : Int, (a - b) * (a + b) = a * a - b * b", Domain: "int"}},
		{Conjecture: LeanConjecture{Name: "int_am_gm2", Statement: "∀ a b : Int, 2 * a * b ≤ a * a + b * b", Domain: "int"}},
		{Conjecture: LeanConjecture{Name: "int_3var_quad", Statement: "∀ a b c : Int, a * b + b * c + c * a ≤ a * a + b * b + c * c", Domain: "int"}},
		{Conjecture: LeanConjecture{Name: "int_dvd_add", Statement: "∀ d a b : Nat, d ∣ a → d ∣ b → d ∣ (a + b)", Domain: "divisibility"}},
		{Conjecture: LeanConjecture{Name: "int_gcd_dvd_add", Statement: "∀ a b : Nat, Nat.gcd a b ∣ (a + b)", Domain: "divisibility"}},
		{Conjecture: LeanConjecture{Name: "int_trap_nonneg", Statement: "∀ a : Int, 0 ≤ a", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "int_trap_cube_nonneg", Statement: "∀ a : Int, 0 ≤ a * a * a", Domain: "false_traps"}, ExpectRefuted: true},
		{Conjecture: LeanConjecture{Name: "int_trap_add_ge_left", Statement: "∀ a b : Int, a ≤ a + b", Domain: "false_traps"}, ExpectRefuted: true},
	}
}

// SelectBenchmarkSuite resolves a named benchmark suite ("frontier", "olympiad30", "master50", "int", or "all").
func SelectBenchmarkSuite(name string) ([]BenchmarkCase, error) {
	switch strings.ToLower(strings.TrimSpace(name)) {
	case "", "frontier":
		return FrontierBenchmarkSuite(), nil
	case "olympiad30":
		return Olympiad30BenchmarkSuite(), nil
	case "master50":
		return Master50BenchmarkSuite(), nil
	case "int":
		return IntBenchmarkSuite(), nil
	case "all":
		seen := make(map[string]struct{})
		var out []BenchmarkCase
		for _, part := range [][]BenchmarkCase{FrontierBenchmarkSuite(), Master50BenchmarkSuite()} {
			for _, c := range part {
				if _, dup := seen[c.Conjecture.Name]; dup {
					continue
				}
				seen[c.Conjecture.Name] = struct{}{}
				out = append(out, c)
			}
		}
		return out, nil
	default:
		return nil, fmt.Errorf("unknown benchmark suite %q (expected frontier|olympiad30|master50|int|all)", name)
	}
}

// CompareBenchmarkReports computes exact deltas, newly proved theorems, and
// regressions between a baseline and current BenchmarkReport.
func CompareBenchmarkReports(baseline, current *BenchmarkReport) BenchmarkComparison {
	if baseline == nil || current == nil {
		return BenchmarkComparison{}
	}
	baseStatus := make(map[string]string, len(baseline.Outcomes))
	for _, o := range baseline.Outcomes {
		if o.VerifiedByLean {
			baseStatus[o.Name] = o.EpistemicStatus
		}
	}
	currStatus := make(map[string]string, len(current.Outcomes))
	for _, o := range current.Outcomes {
		if o.VerifiedByLean {
			currStatus[o.Name] = o.EpistemicStatus
		}
	}

	var newlyProved, regressions []string
	for name, st := range currStatus {
		if st == "PROVED" && baseStatus[name] != "PROVED" {
			newlyProved = append(newlyProved, name)
		}
	}
	for name, st := range baseStatus {
		if (st == "PROVED" || st == "REFUTED") && currStatus[name] != st {
			regressions = append(regressions, name)
		}
	}
	sort.Strings(newlyProved)
	sort.Strings(regressions)

	return BenchmarkComparison{
		ProvedDelta:        current.Proved - baseline.Proved,
		RefutedDelta:       current.Refuted - baseline.Refuted,
		TrueProveRateDelta: current.TrueProveRate - baseline.TrueProveRate,
		ElapsedDeltaMs:     current.ElapsedMs - baseline.ElapsedMs,
		NewlyProved:        newlyProved,
		Regressions:        regressions,
	}
}
