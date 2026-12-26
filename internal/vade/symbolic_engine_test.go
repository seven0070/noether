package vade

import (
	"context"
	"strings"
	"testing"
)

func TestSymbolicEngineNamesOrderAndImmutability(t *testing.T) {
	got := SymbolicEngineNames()
	want := []string{
		"quotient_ring",
		"gcd_descent",
		"algebraic_gap_cone_sos",
		"threshold_induction",
		"comb_graph",
		"order_div_descent",
		"prime_nt_field",
	}
	if len(got) != len(want) {
		t.Fatalf("SymbolicEngineNames() len=%d, want %d (%v)", len(got), len(want), got)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("SymbolicEngineNames()[%d]=%q, want %q", i, got[i], want[i])
		}
	}
	got[0] = "mutated"
	if SymbolicEngineNames()[0] != "quotient_ring" {
		t.Fatalf("SymbolicEngineNames() returned mutable shared slice")
	}
}

func TestSymbolicEngineDispatchesAndProvesAllSevenEnginesZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name       string
		stmt       string
		wantEngine string
		domain     string
	}{
		{
			name:       "sym_quot_fermat_7",
			stmt:       "∀ n : Nat, (n ^ 7) % 7 = n % 7",
			wantEngine: "quotient_ring",
			domain:     "number_theory",
		},
		{
			name:       "sym_quot_pyth_60",
			stmt:       "∀ a b c : Int, a * a + b * b = c * c → (60 : Int) ∣ a * b * c",
			wantEngine: "quotient_ring",
			domain:     "number_theory",
		},
		{
			name:       "sym_quot_prime_pow4_mod240",
			stmt:       "∀ p : Nat, NoetherPrime p → 7 ≤ p → (p ^ 4) % 240 = 1",
			wantEngine: "quotient_ring",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_gcd_imo1959_p1",
			stmt:       "∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1",
			wantEngine: "gcd_descent",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_gcd_sq_dvd_quad",
			stmt:       "∀ a b : Nat, Nat.gcd a b * Nat.gcd a b ∣ (a * a + 3 * a * b + b * b)",
			wantEngine: "gcd_descent",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_gcd_prime_cbrt_irrational",
			stmt:       "∀ p a b : Nat, NoetherPrime p → a ^ 3 = p * b ^ 3 → a = 0 ∧ b = 0",
			wantEngine: "gcd_descent",
			domain:     "hard_primes_gcd",
		},
		{
			name:       "sym_alg_cyclic_cubic",
			stmt:       "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a ^ 3 + b ^ 3 + c ^ 3",
			wantEngine: "algebraic_gap_cone_sos",
			domain:     "inequalities",
		},
		{
			name:       "sym_alg_4var_am_gm",
			stmt:       "∀ a b c d : Nat, 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4",
			wantEngine: "algebraic_gap_cone_sos",
			domain:     "inequalities",
		},
		{
			name:       "sym_alg_int_sos_cs",
			stmt:       "∀ a b c d : Int, (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d)",
			wantEngine: "algebraic_gap_cone_sos",
			domain:     "inequalities",
		},
		{
			name:       "sym_ind_cube_lt_pow2",
			stmt:       "∀ n : Nat, 10 ≤ n → n ^ 3 < 2 ^ n",
			wantEngine: "threshold_induction",
			domain:     "induction",
		},
		{
			name:       "sym_ind_pow3_lt_fact",
			stmt:       "∀ n : Nat, 7 ≤ n → 3 ^ n < noetherFact n",
			wantEngine: "threshold_induction",
			domain:     "induction",
		},
		{
			name:       "sym_ind_bernoulli_quad",
			stmt:       "∀ n x : Nat, 2 + 2 * n * x + n * (n - 1) * x * x ≤ 2 * (1 + x) ^ n",
			wantEngine: "threshold_induction",
			domain:     "induction",
		},
		{
			name:       "sym_comb_fib_div",
			stmt:       "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)",
			wantEngine: "comb_graph",
			domain:     "hard_combinatorics_graphs",
		},
		{
			name:       "sym_comb_vandermonde",
			stmt:       "∀ m n r : Nat, noetherSum (fun k => noetherChoose m k * noetherChoose n (r - k)) (r + 1) = noetherChoose (m + n) r",
			wantEngine: "comb_graph",
			domain:     "hard_combinatorics_graphs",
		},
		{
			name:       "sym_comb_graph_mantel",
			stmt:       "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 2 * noetherDegSum adj n ≤ n * n",
			wantEngine: "comb_graph",
			domain:     "hard_combinatorics_graphs",
		},
		{
			name:       "sym_od_pell_doubling",
			stmt:       "∀ d x y : Int, x ^ 2 - d * y ^ 2 = 1 → (x ^ 2 + d * y ^ 2) ^ 2 - d * (2 * x * y) ^ 2 = 1",
			wantEngine: "order_div_descent",
			domain:     "pell_diophantine",
		},
		{
			name:       "sym_od_int_diff_pow",
			stmt:       "∀ (a b : Int) (n : Nat), (a - b) ∣ (a ^ n - b ^ n)",
			wantEngine: "order_div_descent",
			domain:     "geometric_divisibility",
		},
		{
			name:       "sym_od_discrete_ivt",
			stmt:       "∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = true → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true",
			wantEngine: "order_div_descent",
			domain:     "order_pigeonhole",
		},
		{
			name:       "sym_od_ternary_quad_3",
			stmt:       "∀ a b c : Nat, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
			wantEngine: "order_div_descent",
			domain:     "deep_descent_primes",
		},
		{
			name:       "sym_pn_bezout_int",
			stmt:       "∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_pn_fermat_little_gen",
			stmt:       "∀ p a : Nat, NoetherPrime p → (a ^ p) % p = a % p",
			wantEngine: "prime_nt_field",
			domain:     "deep_descent_primes",
		},
		{
			name:       "sym_pn_wilson_gen",
			stmt:       "∀ p : Nat, NoetherPrime p → (noetherFact (p - 1) + 1) % p = 0",
			wantEngine: "prime_nt_field",
			domain:     "deep_descent_primes",
		},
		{
			name:       "sym_pn_sum_two_sq_prime3mod4",
			stmt:       "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_pn_inf_primes_mod4_eq3",
			stmt:       "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 3",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
		{
			name:       "sym_pn_prime_sq_diff_dvd24",
			stmt:       "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 5 ≤ p → 5 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
			wantEngine: "prime_nt_field",
			domain:     "deep_number_theory",
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			hit, ok := SynthesizeSymbolicProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeSymbolicProof declined %q", tc.stmt)
			}
			if hit.Engine != tc.wantEngine {
				t.Fatalf("SynthesizeSymbolicProof(%q) engine=%q, want %q", tc.stmt, hit.Engine, tc.wantEngine)
			}
			if err := VerifyCandidateProofBody(hit.Tactic); err != nil {
				t.Fatalf("anti-cheat guard rejected synthesized tactic: %v\n%s", err, hit.Tactic)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             tc.domain,
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), OfflineTacticProposer{}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("expected PROVED on attempt 1 via OfflineTacticProposer, got %+v", out)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("proof used sorryAx: %s", out.Axioms)
			}
			if strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("proof used native_decide/ofReduceBool: %s", out.Axioms)
			}
		})
	}
}

func TestSymbolicEngineRejectsFalseAndLinearClaims(t *testing.T) {
	rejects := []string{
		"∀ a b : Nat, a + b = b + a",
		"∀ a b : Nat, a + b + 0 = b + a",
		"∀ a b : Int, a = b → a + 1 = b + 1",
		"∀ n : Nat, 4 ≤ n → n * n < 2 ^ n",
		"∀ n : Nat, 9 ≤ n → n ^ 3 < 2 ^ n",
		"∀ n : Nat, 3 ≤ n → 2 ^ n < noetherFact n",
		"∀ a b : Nat, a * a + b * b ≤ 2 * a * b",
		"∀ n : Nat, (n ^ 4) % 4 = n % 4",
		"∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a * b * b + b * c * c + c * a * a",
		"∀ n : Nat, Nat.gcd (2 * n) (4 * n) = 1",
		"∀ a b : Nat, Nat.gcd a b ^ 2 ∣ a * a + a",
		"∀ p a b : Nat, NoetherPrime p → a ^ 3 = p ^ 3 * b ^ 3 → a = 0 ∧ b = 0",
		"∀ m n : Nat, noetherFib m ∣ noetherFib (m * n + 1)",
		"∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ u v w : Nat, u < n → v < n → w < n → adj u v = true → adj v w = true → adj u w = false) → 3 * noetherDegSum adj n ≤ n * n",
		"∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (x + y) ^ 2 - 2 * y ^ 2 = 1",
		"∀ (a b : Int) (n : Nat), (a + b) ∣ (a ^ (2 * n) + b ^ (2 * n))",
		"∀ (f : Nat → Bool) (n : Nat), f 0 = false → f n = false → ∃ k : Nat, k < n ∧ f k = false ∧ f (k + 1) = true",
		"∀ a b c : Nat, a ^ 2 + b ^ 2 = 5 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
		"∀ a b : Nat, ∃ x y : Nat, Nat.gcd a b = x * a + y * b",
		"∀ p a : Nat, NoetherPrime p → (a ^ (p - 1)) % p = a % p",
		"∀ p a b : Nat, NoetherPrime p → p % 4 = 1 → p ∣ a ^ 2 + b ^ 2 → p ∣ a ∧ p ∣ b",
		"∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 4 = 2",
		"∀ n : Nat, ∃ n : Nat, n < n ∧ NoetherPrime n ∧ n % 4 = 3",
		"∀ p q : Nat, NoetherPrime p → NoetherPrime q → 3 ≤ p → 3 ≤ q → (24 : Int) ∣ ((p : Int) ^ 2 - (q : Int) ^ 2)",
	}
	for _, stmt := range rejects {
		if hit, ok := SynthesizeSymbolicProof(stmt); ok {
			t.Fatalf("SynthesizeSymbolicProof must NOT claim %q, got engine=%q:\n%s", stmt, hit.Engine, hit.Tactic)
		}
	}
}

func TestSymbolicEngineTier15TelemetryInEscalatingProposer(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	neverCalled := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatalf("AI proposer should not be invoked for Tier 1.5 symbolic hit %q", conj.Name)
		return "", nil
	}}
	ep := NewEscalatingProposer(NewStrategyMemory(), neverCalled, neverCalled, 2)

	conjs := []LeanConjecture{
		{Name: "t15_quot", Statement: "∀ n : Nat, (n ^ 5) % 5 = n % 5", Domain: "number_theory", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_gcd", Statement: "∀ n : Nat, Nat.gcd (21 * n + 4) (14 * n + 3) = 1", Domain: "hard_primes_gcd", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_alg", Statement: "∀ a b c : Nat, a * a * b + b * b * c + c * c * a ≤ a ^ 3 + b ^ 3 + c ^ 3", Domain: "inequalities", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_ind", Statement: "∀ n : Nat, 5 ≤ n → n * n < 2 ^ n", Domain: "induction", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_comb", Statement: "∀ m n : Nat, noetherFib m ∣ noetherFib (m * n)", Domain: "hard_combinatorics_graphs", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_od", Statement: "∀ x y : Int, x ^ 2 - 2 * y ^ 2 = 1 → (3 * x + 4 * y) ^ 2 - 2 * (2 * x + 3 * y) ^ 2 = 1", Domain: "pell_diophantine", MaxAttempts: 1, SkipCounterexample: true},
		{Name: "t15_prime_nt", Statement: "∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)", Domain: "deep_number_theory", MaxAttempts: 1, SkipCounterexample: true},
	}
	for _, c := range conjs {
		out, err := ProveConjectureLoop(ctx, c, NewLemmaLibrary(), ep, leanBin, t.TempDir())
		if err != nil || out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
			t.Fatalf("Tier 1.5 failed for %q: out=%+v err=%v", c.Name, out, err)
		}
	}

	st := ep.Stats()
	if st.OfflineHits != 7 || st.PrimaryCalls != 0 || st.EscalatedCalls != 0 {
		t.Fatalf("expected OfflineHits=7 Primary=0 Escalated=0, got %+v", st)
	}
	for _, eng := range SymbolicEngineNames() {
		if st.SymbolicEngineHits[eng] != 1 {
			t.Fatalf("expected SymbolicEngineHits[%q]=1, got %+v", eng, st.SymbolicEngineHits)
		}
	}
}

func TestBenchmarkResolveSuiteIncludesFrontier30AndApex40(t *testing.T) {
	f30, err := ResolveBenchmarkSuite("frontier30")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(frontier30) failed: %v", err)
	}
	if len(f30) != 30 {
		t.Fatalf("expected 30 cases in frontier30, got %d", len(f30))
	}
	a40, err := ResolveBenchmarkSuite("apex40")
	if err != nil {
		t.Fatalf("ResolveBenchmarkSuite(apex40) failed: %v", err)
	}
	if len(a40) != 40 {
		t.Fatalf("expected 40 cases in apex40, got %d", len(a40))
	}
	m50, err := ResolveBenchmarkSuite("master50")
	if err != nil || len(m50) != 50 {
		t.Fatalf("ResolveBenchmarkSuite(master50) got len=%d err=%v", len(m50), err)
	}
	oly, err := ResolveBenchmarkSuite("olympiad30")
	if err != nil || len(oly) != 30 {
		t.Fatalf("ResolveBenchmarkSuite(olympiad30) got len=%d err=%v", len(oly), err)
	}
	all, err := ResolveBenchmarkSuite("all")
	if err != nil || len(all) < 120 {
		t.Fatalf("ResolveBenchmarkSuite(all) got len=%d err=%v", len(all), err)
	}
	if _, err := ResolveBenchmarkSuite("bogus_suite"); err == nil {
		t.Fatalf("expected error for unknown suite")
	}
}
