package vade

import (
	"context"
	"fmt"
	"strings"
	"testing"
)

type composeSynthTestProposer struct {
	t *testing.T
}

func (p composeSynthTestProposer) Propose(ctx context.Context, conj LeanConjecture, _ []VerifiedLemma, attempt int, prevErr string) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}
	if attempt != 1 {
		return "", fmt.Errorf("composeSynthTestProposer: expected single-shot proof on attempt 1, got attempt %d (prevErr: %s)", attempt, prevErr)
	}
	res, ok := SynthesizeComposedProof(conj.Statement)
	if !ok {
		return "", fmt.Errorf("SynthesizeComposedProof declined %q", conj.Statement)
	}
	return res.Tactic, nil
}

func TestCompose30All24TrueTheoremsZeroAILiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	suite := Compose30Benchmark()
	proved := 0
	for _, c := range suite {
		if c.ExpectRefuted {
			continue
		}
		proved++
		c := c
		t.Run(c.Conjecture.Name, func(t *testing.T) {
			res, ok := SynthesizeComposedProof(c.Conjecture.Statement)
			if !ok {
				t.Fatalf("SynthesizeComposedProof declined true Compose30 case %q: %s", c.Conjecture.Name, c.Conjecture.Statement)
			}
			if len(res.SubLemmas) < 1 {
				t.Fatalf("expected len(res.SubLemmas) >= 1 for %q, got %v", c.Conjecture.Name, res.SubLemmas)
			}
			if len(res.Engines) < 1 {
				t.Fatalf("expected len(res.Engines) >= 1 for %q, got %v", c.Conjecture.Name, res.Engines)
			}
			if err := VerifyCandidateProofBody(res.Tactic); err != nil {
				t.Fatalf("anti-cheat guard rejected composed tactic for %q: %v\n%s", c.Conjecture.Name, err, res.Tactic)
			}

			conj := c.Conjecture
			conj.MaxAttempts = 1
			conj.SkipCounterexample = true
			out, err := ProveConjectureLoop(ctx, conj, NewLemmaLibrary(), composeSynthTestProposer{t: t}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored on %q: %v", c.Conjecture.Name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("Lean 4 failed to verify composed proof for %q: out=%+v\ntactic:\n%s", c.Conjecture.Name, out, res.Tactic)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("composed proof for %q used sorryAx: %s", c.Conjecture.Name, out.Axioms)
			}
			if strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("composed proof for %q used native_decide/ofReduceBool: %s", c.Conjecture.Name, out.Axioms)
			}
			t.Logf("%s PROVED in %dms | engines=%v | sublemmas=%d | axioms=%s",
				c.Conjecture.Name, out.ElapsedMs, res.Engines, len(res.SubLemmas), out.Axioms)
		})
	}
	if proved != 24 {
		t.Fatalf("expected 24 true Compose30 theorems tested, got %d", proved)
	}
}

func TestComposeUnseenMultiStepGeneralizationLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	unseen := []struct {
		name       string
		stmt       string
		domain     string
		minEngines int
	}{
		{
			// Combinator 1: 3-way nested cross-engine conjunction with renamed variables & mixed Nat/Int binders.
			name:       "unseen_conj3_fermat_gcd_amgm",
			stmt:       "∀ (u : Nat) (z : Int) (r s t : Nat), Nat.gcd (14 * u + 3) (21 * u + 4) = 1 ∧ (30 : Int) ∣ z ^ 5 - z ∧ 3 * r * s * t ≤ r ^ 3 + s ^ 3 + t ^ 3",
			domain:     "cross_domain_conj",
			minEngines: 3,
		},
		{
			// Combinator 2: Zero-forcing descent with unseen variable names, non-ground variable `w` surviving in conclusion, and `noetherFact`.
			name:       "unseen_desc_prime_nonground_fact",
			stmt:       "∀ q u v w : Nat, NoetherPrime q → u ^ 2 = q * v ^ 2 → u * w + noetherFact v = 1",
			domain:     "descent_consequence",
			minEngines: 1,
		},
		{
			// Combinator 3D: Prime-divides-both cubic lifting (p ^ 3 ∣ homogeneous degree >= 3 polynomial, including p * u * v term).
			name:       "unseen_lift_two_sq_cubic_form",
			stmt:       "∀ r x y : Nat, NoetherPrime r → r % 4 = 3 → r ∣ x ^ 2 + y ^ 2 → r ^ 3 ∣ x ^ 3 + 2 * x ^ 2 * y + r * x * y + 9 * y ^ 3",
			domain:     "prime_div_lifting",
			minEngines: 1,
		},
		{
			// Combinator 3C + 3B recursive: 8th-power difference over Int factored across depth 2 (8 -> 4 -> 2).
			name:       "unseen_lift_prime_octics_dvd24",
			stmt:       "∀ u v : Nat, NoetherPrime u → NoetherPrime v → 5 ≤ u → 5 ≤ v → (24 : Int) ∣ ((u : Int) ^ 8 - (v : Int) ^ 8)",
			domain:     "prime_div_lifting",
			minEngines: 1,
		},
		{
			// Combinator 4a: Scaled binomial row sum + weighted sum with algebraic RHS expansion `(k + 3) * 2 ^ k`.
			name:       "unseen_sum_weighted_plus_triple_row",
			stmt:       "∀ k : Nat, 2 * noetherSum (fun j => j * noetherChoose k j) (k + 1) + 3 * noetherSum (fun j => noetherChoose k j) (k + 1) = (k + 3) * 2 ^ k",
			domain:     "comb_sum_chaining",
			minEngines: 1,
		},
		{
			// Combinator 5: Fibonacci-GCD-divisibility with nontrivial linear combination `2 * u + 3 * v`.
			name:       "unseen_bridge_fib_gcd_lincomb",
			stmt:       "∀ u v : Nat, Nat.gcd (noetherFib u) (noetherFib v) ∣ noetherFib (2 * u + 3 * v)",
			domain:     "fib_gcd_div_bridge",
			minEngines: 2,
		},
		{
			// Combinator 3A + Combinator 5 recursive: sum of two Fibonacci-GCD divisibilities.
			name:       "unseen_bridge_fib_gcd_sum_two",
			stmt:       "∀ u v : Nat, Nat.gcd (noetherFib u) (noetherFib v) ∣ noetherFib (u + v) + noetherFib (2 * u + v)",
			domain:     "fib_gcd_div_bridge",
			minEngines: 2,
		},
		{
			// Combinator 4b: 3-component cross-engine additive inequality (AM-GM3 + factorial + Bernoulli).
			name:       "unseen_trans_3comp_amgm_fact_bernoulli",
			stmt:       "∀ r s t m k y : Nat, 7 ≤ m → 3 * r * s * t + 3 ^ m + 1 + k * y < r ^ 3 + s ^ 3 + t ^ 3 + noetherFact m + (1 + y) ^ k",
			domain:     "ineq_transitivity_chain",
			minEngines: 2,
		},
		{
			// Combinator 5C: Mersenne divisibility bridge across linear combination `2 * u * v + u * w`.
			name:       "unseen_bridge_mersenne_lincomb",
			stmt:       "∀ u v w : Nat, (2 ^ u - 1) ∣ (2 ^ (2 * u * v + u * w) - 1)",
			domain:     "fib_gcd_div_bridge",
			minEngines: 1,
		},
		{
			// Combinator 3B: Product of two independent divisibilities `p * q ∣ (x ^ p - x) * (y ^ q - y)`.
			name:       "unseen_lift_prod_two_fermat",
			stmt:       "∀ p q x y : Nat, NoetherPrime p → NoetherPrime q → p * q ∣ (x ^ p - x) * (y ^ q - y)",
			domain:     "prime_div_lifting",
			minEngines: 1,
		},
		{
			// Combinator 3C cubic difference factoring: X^6 - Y^6 = (X^2 - Y^2) * (X^4 + X^2*Y^2 + Y^4).
			name:       "unseen_lift_prime_sextic_dvd24",
			stmt:       "∀ u v : Nat, NoetherPrime u → NoetherPrime v → 5 ≤ u → 5 ≤ v → (24 : Int) ∣ ((u : Int) ^ 6 - (v : Int) ^ 6)",
			domain:     "prime_div_lifting",
			minEngines: 1,
		},
		{
			// Combinator 4b over Int: additive composition of two disjoint Int SOS inequalities.
			name:       "unseen_trans_int_sos_sum",
			stmt:       "∀ a b c d u v : Int, (a * c + b * d) * (a * c + b * d) + 2 * u * v ≤ (a * a + b * b) * (c * c + d * d) + u * u + v * v",
			domain:     "ineq_transitivity_chain",
			minEngines: 1,
		},
	}

	for _, tc := range unseen {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			res, ok := SynthesizeComposedProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeComposedProof declined unseen theorem %q: %s", tc.name, tc.stmt)
			}
			if len(res.SubLemmas) < 1 {
				t.Fatalf("expected len(res.SubLemmas) >= 1 for %q, got %v", tc.name, res.SubLemmas)
			}
			if len(res.Engines) < tc.minEngines {
				t.Fatalf("expected >= %d engines for %q, got %v", tc.minEngines, tc.name, res.Engines)
			}
			if err := VerifyCandidateProofBody(res.Tactic); err != nil {
				t.Fatalf("anti-cheat guard rejected unseen tactic for %q: %v\n%s", tc.name, err, res.Tactic)
			}

			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             tc.domain,
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), composeSynthTestProposer{t: t}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored on %q: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("Lean 4 failed to verify unseen composed proof %q: out=%+v\ntactic:\n%s", tc.name, out, res.Tactic)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("unseen proof %q used sorryAx: %s", tc.name, out.Axioms)
			}
			if strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("unseen proof %q used native_decide/ofReduceBool: %s", tc.name, out.Axioms)
			}
			t.Logf("%s PROVED in %dms | engines=%v | sublemmas=%d | axioms=%s",
				tc.name, out.ElapsedMs, res.Engines, len(res.SubLemmas), out.Axioms)
		})
	}
}

func TestComposeRejectsAllFalseTrapsAndExtraFalseClaims(t *testing.T) {
	// 1. Reject ALL 6 Compose30 false traps.
	traps := 0
	for _, c := range Compose30Benchmark() {
		if !c.ExpectRefuted {
			continue
		}
		traps++
		if res, ok := SynthesizeComposedProof(c.Conjecture.Statement); ok {
			t.Errorf("SynthesizeComposedProof MUST reject Compose30 false trap %q, got engines=%v tactic:\n%s",
				c.Conjecture.Name, res.Engines, res.Tactic)
		}
	}
	if traps != 6 {
		t.Fatalf("expected 6 Compose30 false traps, got %d", traps)
	}

	// 2. Reject >= 12 additional subtle false / non-composed claims across every combinator.
	extraRejects := []struct {
		name string
		stmt string
	}{
		{
			name: "false_conj_second_branch_bad",
			stmt: "∀ (n : Nat) (m : Int), Nat.gcd (21 * n + 4) (14 * n + 3) = 1 ∧ (42 : Int) ∣ m ^ 5 - m",
		},
		{
			name: "false_desc_nonzero_const",
			stmt: "∀ a b c : Nat, a ^ 2 + b ^ 2 = 3 * c ^ 2 → a ^ 2 + b * c + c ^ 2 = 1",
		},
		{
			name: "false_desc_nonground_surviving_var",
			stmt: "∀ p a b : Nat, NoetherPrime p → a ^ 2 = p * b ^ 2 → p + a + b = 0",
		},
		{
			name: "false_desc_perfect_square_coeff",
			stmt: "∀ a b : Nat, a ^ 2 = 4 * b ^ 2 → a ^ 3 + b ^ 3 = 0",
		},
		{
			name: "false_lift_degree_too_low",
			stmt: "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ^ 2 ∣ a ^ 2 + 5 * a * b + b",
		},
		{
			name: "false_lift_quartic_prime_from3",
			stmt: "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 3 ≤ p → 3 ≤ q → (24 : Int) ∣ ((p : Int) ^ 4 - (q : Int) ^ 4)",
		},
		{
			name: "false_sum_wrong_rhs_coeff",
			stmt: "∀ n : Nat, 2 * noetherSum (fun k => k * noetherChoose n k) (n + 1) + noetherSum (fun k => noetherChoose n k) (n + 1) = (n + 2) * 2 ^ n",
		},
		{
			name: "false_fib_gcd_lincomb_plus1",
			stmt: "∀ u v : Nat, Nat.gcd (noetherFib u) (noetherFib v) ∣ noetherFib (2 * u + 3 * v + 1)",
		},
		{
			name: "false_trans_strict_both_weak",
			stmt: "∀ a b c n x : Nat, a * a * b + b * b * c + c * c * a + 1 + n * x < a ^ 3 + b ^ 3 + c ^ 3 + (1 + x) ^ n",
		},
		{
			name: "false_trans_amgm4_cube_from9",
			stmt: "∀ a b c d n : Nat, 9 ≤ n → 4 * a * b * c * d + n ^ 3 < a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + 2 ^ n",
		},
		{
			name: "false_mersenne_monotone_plus1",
			stmt: "∀ u v : Nat, 1 ≤ u → (2 ^ u - 1) ∣ (2 ^ (u * v + 1) - 1)",
		},
		{
			name: "non_composed_trivial_linear_eq",
			stmt: "∀ a b : Nat, a + b = b + a",
		},
	}

	for _, tc := range extraRejects {
		if res, ok := SynthesizeComposedProof(tc.stmt); ok {
			t.Errorf("SynthesizeComposedProof MUST reject %q (%s), got engines=%v tactic:\n%s",
				tc.name, tc.stmt, res.Engines, res.Tactic)
		}
	}

	// 3. Stage-2 regression guard: reject all 24 false & trivial linear claims from
	// TestSymbolicEngineRejectsFalseAndLinearClaims.
	stage2RegressionRejects := []string{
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
	for _, stmt := range stage2RegressionRejects {
		if res, ok := SynthesizeComposedProof(stmt); ok {
			t.Errorf("SynthesizeComposedProof MUST reject Stage-2 regression claim %q, got engines=%v tactic:\n%s",
				stmt, res.Engines, res.Tactic)
		}
	}
}

func TestComposeMixedNatIntSoundnessRegressions(t *testing.T) {
	// Concrete mixed Nat/Int false claims exercising 3-valued domain inference,
	// parenthesized arrow types, explicit core Nat/Int allowlists, cmCast guards,
	// and Nat-exponent evaluation for `^`.
	falseClaims := []struct {
		name string
		stmt string
	}{
		{
			// Finding 1: Int.natAbs arg must NOT be simplified with Nat truncating `0 - x -> 0`.
			name: "false_natabs_int_sub_zero_collapse",
			stmt: "∀ (a b : Nat) (x : Int), a ^ 2 = 6 * b ^ 2 → Int.natAbs ((a : Int) - x) = Int.natAbs 0",
		},
		{
			// Finding 1 (binder function taking Int): `f : Int → Nat` arg must keep Int subtraction semantics.
			name: "false_int_fn_arg_sub_zero_collapse",
			stmt: "∀ (f : Int → Nat) (a b : Nat) (x : Int), a ^ 2 = 6 * b ^ 2 → f ((a : Int) - x) = f 0",
		},
		{
			// Finding 1 (ground Int arg inside Int → Nat function): `0 - 1` is Int (-1), not Nat 0.
			name: "false_int_fn_ground_sub_collapse",
			stmt: "∀ (f : Int → Nat) (a b : Nat), a ^ 2 = 6 * b ^ 2 → f ((a : Int) - 1) = f 0",
		},
		{
			// Finding 1 (Round 2): parenthesized `(Int → Nat)` binder arg must NOT truncate `a - x -> 0`.
			name: "false_paren_int_to_nat_arg_sub",
			stmt: "∀ (f : (Int → Nat)) (a b x : Nat), a ^ 2 = 6 * b ^ 2 → f (a - x) = f a",
		},
		{
			// Finding 1 (Round 2): right-nested `Nat → (Int → Nat)` second arg must NOT truncate `a - x -> 0`.
			name: "false_nested_paren_int_arg_sub",
			stmt: "∀ (f : Nat → (Int → Nat)) (a b x : Nat), a ^ 2 = 6 * b ^ 2 → f a (a - x) = f a a",
		},
		{
			// Finding 1 (Round 2): parenthesized `(Int → Nat)` ground arg `0 - 1` is Int (-1), not Nat 0.
			name: "false_paren_int_to_nat_ground_sub",
			stmt: "∀ (f : (Int → Nat)) (a b : Nat), a ^ 2 = 6 * b ^ 2 → f (0 - 1) = f a",
		},
		{
			// Finding 2a: `↑(a - 1)` is coerced Nat subtraction (= 0 at a=0), NOT Int -1.
			name: "false_up_arrow_nat_sub_ground",
			stmt: "∀ a b : Nat, a ^ 2 = 6 * b ^ 2 → ↑(a - 1) = (-1 : Int)",
		},
		{
			// Finding 2b: `↑(x - 1) + (1 : Int) = ↑x + ↑a` fails at x=0 (`0 + 1 = 1 ≠ 0`).
			name: "false_up_arrow_nat_sub_poly",
			stmt: "∀ a b x : Nat, a ^ 2 = 6 * b ^ 2 → ↑(x - 1) + (1 : Int) = ↑x + ↑a",
		},
		{
			// Finding 2b (explicit Nat cast inside Int cast): `((x - 1 : Nat) : Int) + 1 ≠ (x : Int) + (a : Int)` at x=0.
			name: "false_nested_cast_nat_sub_poly",
			stmt: "∀ a b x : Nat, a ^ 2 = 6 * b ^ 2 → ((x - 1 : Nat) : Int) + (1 : Int) = (x : Int) + (a : Int)",
		},
		{
			// Finding 2b in Combinator 3D: must NOT expand Nat subtraction inside `↑(...)` as Int ring polynomial.
			name: "false_lift_up_arrow_nat_sub_poly",
			stmt: "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → (p : Int) ^ 2 ∣ ↑(a - 1) * ↑a + ↑(a ^ 2) + ↑(b ^ 2)",
		},
		{
			// Finding 3: `f : Nat → Int` returns Int, so `0 ≤ f x` is FALSE (e.g. f _ = -1).
			name: "false_fn_returning_int_nonneg_le",
			stmt: "∀ (f : Nat → Int) (a b x : Nat), a ^ 2 = 6 * b ^ 2 → 0 ≤ f x",
		},
		{
			// Finding 3 (reversed `≥`): `f x ≥ 0` for `f : Nat → Int` is FALSE.
			name: "false_fn_returning_int_nonneg_ge",
			stmt: "∀ (f : Nat → Int) (a b x : Nat), a ^ 2 = 6 * b ^ 2 → f x ≥ 0",
		},
		{
			// Finding 3 (curried `Nat → Nat → Int`): `0 ≤ f x y` is FALSE.
			name: "false_curried_fn_returning_int_nonneg",
			stmt: "∀ (f : Nat → Nat → Int) (a b x y : Nat), a ^ 2 = 6 * b ^ 2 → 0 ≤ f x y",
		},
		{
			// Finding 3 (Round 2): unknown call `Neg.neg (1 : Int)` + Nat var `y` must NOT infer Nat!
			name: "false_unknown_neg_plus_nat_nonneg",
			stmt: "∀ (a b y : Nat), a ^ 2 = 6 * b ^ 2 → 0 ≤ Neg.neg (1 : Int) + y",
		},
		{
			// Finding 3 (Round 2): parenthesized `(Nat → Int)` return type in `0 ≤ f x + y`.
			name: "false_paren_nat_to_int_sum_nonneg",
			stmt: "∀ (f : (Nat → Int)) (a b x y : Nat), a ^ 2 = 6 * b ^ 2 → 0 ≤ f x + y",
		},
		{
			// Finding 3 (Round 2): right-nested `Nat → (Nat → Int)` return type in `0 ≤ f x y + a`.
			name: "false_nested_paren_ret_int_nonneg",
			stmt: "∀ (f : Nat → (Nat → Int)) (a b x y : Nat), a ^ 2 = 6 * b ^ 2 → 0 ≤ f x y + a",
		},
		{
			// Finding 3 (Round 2): right-nested `Nat → (Nat → Int)` in `f x a + (0 - 1) = f x 0`.
			name: "false_nested_paren_ret_int_ground_sub",
			stmt: "∀ (f : Nat → (Nat → Int)) (a b x : Nat), a ^ 2 = 6 * b ^ 2 → f x a + (0 - 1) = f x 0",
		},
		{
			// Finding 3 (Round 2): right-nested `Nat → (Nat → Int)` in `f x a + (a - x) = f x 0`.
			name: "false_nested_paren_ret_int_sym_sub",
			stmt: "∀ (f : Nat → (Nat → Int)) (a b x : Nat), a ^ 2 = 6 * b ^ 2 → f x a + (a - x) = f x 0",
		},
		{
			// Finding 3 (Round 2): `Int.gcd : Int → Int → Nat` returns Nat, NOT Int.
			name: "false_int_gcd_ret_nat_sub",
			stmt: "∀ (a b : Nat) (x : Int), a ^ 2 = 6 * b ^ 2 → Int.gcd x (a : Int) + (a - 1 + 1) = Int.gcd x 0 + 0",
		},
		{
			// Round 2 allowlist: `Int.ofNat : Nat → Int` takes a Nat argument, NOT Int.
			name: "false_int_ofnat_nat_arg_sub",
			stmt: "∀ (a b : Nat) (x : Int), a ^ 2 = 6 * b ^ 2 → Int.ofNat (a - 1 + 1) + x = Int.ofNat 0 + x",
		},
		{
			// Round 2 allowlist: `Int.negSucc : Nat → Int` takes a Nat argument, NOT Int.
			name: "false_int_negsucc_nat_arg_sub",
			stmt: "∀ (a b : Nat) (x : Int), a ^ 2 = 6 * b ^ 2 → Int.negSucc (a - 1 + 1) + x = Int.negSucc 0 + x",
		},
		{
			// Round 2 allowlist: `Int.subNatNat : Nat → Nat → Int` takes Nat arguments, NOT Int.
			name: "false_int_subnatnat_nat_arg_sub",
			stmt: "∀ (a b : Nat) (x : Int), a ^ 2 = 6 * b ^ 2 → Int.subNatNat (a - 1 + 1) 0 + x = Int.subNatNat 0 0 + x",
		},
		{
			// Round 2 exponent domain: `Int ^ Nat` always evaluates exponent in Nat (`2 ^ (0 - 2 + 2) = 4 ≠ 1`).
			name: "false_int_pow_nat_exponent_sub",
			stmt: "∀ (a b : Nat), a ^ 2 = 6 * b ^ 2 → (2 : Int) ^ (a - 2 + 2) = (1 : Int)",
		},
	}

	for _, tc := range falseClaims {
		if res, ok := SynthesizeComposedProof(tc.stmt); ok {
			t.Errorf("SynthesizeComposedProof MUST reject mixed Nat/Int false claim %q (%s), got engines=%v tactic:\n%s",
				tc.name, tc.stmt, res.Engines, res.Tactic)
		}
	}

	// Direct unit verification of arrow-type unwrapping, explicit allowlists, and 3-valued domains.
	btypes := map[string]string{
		"f":  "Nat → Int",
		"fp": "(Nat → Int)",
		"g":  "Nat → (Nat → Int)",
		"h":  "(Int → Nat)",
		"h2": "Nat → (Int → Nat)",
		"x":  "Int",
		"n":  "Nat",
	}
	if got := cmInferExprType(cmCall{Fn: "f", Args: []cmExpr{cmVar{Name: "n"}}}, btypes); got != "Int" {
		t.Fatalf("cmInferExprType(f n) = %q, want Int", got)
	}
	if got := cmInferExprType(cmCall{Fn: "fp", Args: []cmExpr{cmVar{Name: "n"}}}, btypes); got != "Int" {
		t.Fatalf("cmInferExprType(fp n) = %q, want Int", got)
	}
	if got := cmInferExprType(cmCall{Fn: "g", Args: []cmExpr{cmVar{Name: "n"}, cmVar{Name: "n"}}}, btypes); got != "Int" {
		t.Fatalf("cmInferExprType(g n n) = %q, want Int", got)
	}
	if got := cmInferExprType(cmCall{Fn: "Int.natAbs", Args: []cmExpr{cmVar{Name: "x"}}}, btypes); got != "Nat" {
		t.Fatalf("cmInferExprType(Int.natAbs x) = %q, want Nat", got)
	}
	if got := cmInferExprType(cmCall{Fn: "Int.gcd", Args: []cmExpr{cmVar{Name: "x"}, cmVar{Name: "x"}}}, btypes); got != "Nat" {
		t.Fatalf("cmInferExprType(Int.gcd x x) = %q, want Nat", got)
	}
	if cmInferExprIsInt(cmCall{Fn: "Int.natAbs", Args: []cmExpr{cmVar{Name: "x"}}}, btypes) {
		t.Fatalf("cmInferExprIsInt(Int.natAbs x) must be false")
	}
	if got := cmCallArgDomain("Int.natAbs", 0, btypes); got != "Int" {
		t.Fatalf("cmCallArgDomain(Int.natAbs, 0) = %q, want Int", got)
	}
	if got := cmCallArgDomain("Int.ofNat", 0, btypes); got != "Nat" {
		t.Fatalf("cmCallArgDomain(Int.ofNat, 0) = %q, want Nat", got)
	}
	if got := cmCallArgDomain("Int.negSucc", 0, btypes); got != "Nat" {
		t.Fatalf("cmCallArgDomain(Int.negSucc, 0) = %q, want Nat", got)
	}
	if got := cmCallArgDomain("Int.subNatNat", 0, btypes); got != "Nat" {
		t.Fatalf("cmCallArgDomain(Int.subNatNat, 0) = %q, want Nat", got)
	}
	if got := cmCallArgDomain("Int.pow", 1, btypes); got != "Nat" {
		t.Fatalf("cmCallArgDomain(Int.pow, 1) = %q, want Nat", got)
	}
	if got := cmCallArgDomain("h", 0, btypes); got != "Int" {
		t.Fatalf("cmCallArgDomain(h : (Int → Nat), 0) = %q, want Int", got)
	}
	if got := cmCallArgDomain("h2", 1, btypes); got != "Int" {
		t.Fatalf("cmCallArgDomain(h2 : Nat → (Int → Nat), 1) = %q, want Int", got)
	}
	if got := cmCallArgDomain("UnknownFn", 0, btypes); got != "" {
		t.Fatalf("cmCallArgDomain(UnknownFn, 0) = %q, want empty", got)
	}
}

func TestComposeStair35CrossDomainCombinatorsLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		// 6A: Mod-obstruction -> squared distance
		{"s35_mod8_three_sq_dist", "∀ (x y z k : Int), (x * x + y * y + z * z - (8 * k + 7)) ^ 2 ≥ 1"},
		{"s35_mod4_two_sq_gap", "∀ (x y z : Int), (x * x + y * y - 4 * z - 3) ^ 2 ≥ 1"},
		{"s35_unseen_mod9_three_cubes_dist", "∀ (x y z k : Int), (x ^ 3 + y ^ 3 + z ^ 3 - (9 * k + 4)) ^ 2 ≥ 1"},

		// 6B: Congruent / divisible / parity-forced squared & cubic gaps
		{"s35_mod5_congruent_distinct_sos", "∀ (a b : Int), a % 5 = b % 5 → a ≠ b → a * a + b * b ≥ 2 * a * b + 25"},
		{"s35_unseen_mod7_congruent_distinct_sos", "∀ (a b : Int), a % 7 = b % 7 → a ≠ b → a * a + b * b ≥ 2 * a * b + 49"},
		{"s35_odd_sum_sharpened_amgm", "∀ (a b : Int), (a + b) % 2 = 1 → a * a + b * b ≥ 2 * a * b + 1"},
		{"s35_unseen_odd_sum_double_amgm", "∀ (a b : Int), 2 ∣ (a + b + 1) → 2 * (a * a + b * b) ≥ (a + b) * (a + b) + 1"},
		{"s35_even_gap_cubic_diff_min26", "∀ (a b : Int), a > b → b ≥ 1 → 2 ∣ (a - b) → a ^ 3 - b ^ 3 ≥ 26"},
		{"s35_unseen_mod3_gap_cubic_diff_min63", "∀ (a b : Int), a > b → b ≥ 1 → 3 ∣ (a - b) → a ^ 3 - b ^ 3 ≥ 63"},

		// 6C: Divisibility-forcing substitution -> gap
		{"s35_mod3_sum_sq_gap9", "∀ (x y : Int), 3 ∣ (x * x + y * y) → (x ≠ 0 ∨ y ≠ 0) → x * x + y * y ≥ 9"},
		{"s35_unseen_mod7_sum_sq_gap49", "∀ (x y : Int), 7 ∣ (x * x + y * y) → (x ≠ 0 ∨ y ≠ 0) → x * x + y * y ≥ 49"},

		// 7A, 7B, 7C: Parity & multiplicative cancellation & monotone bounds
		{"s35_odd_regular_edge_cap", "∀ (n k e : Nat), n ≥ 3 → n % 2 = 1 → 2 * e = n * k → k < n - 1 → 2 * e ≤ n * (n - 3)"},
		{"s35_unseen_odd_regular_cap_n5", "∀ (n k e : Nat), n ≥ 5 → n % 2 = 1 → 2 * e = n * k → k < n - 3 → 2 * e ≤ n * (n - 5)"},
		{"s35_triangle_free_odd_deg_prod", "∀ (n du dv : Nat), n % 2 = 1 → du + dv ≤ n → 4 * du * dv ≤ n * n - 1"},
		{"s35_bipartite_unbalanced_reg", "∀ (a b k e : Nat), a > b → b ≥ 1 → e = a * k → e ≤ a * b → (k ≤ b ∧ 4 * a * k ≤ (a + b) * (a + b) - 1)"},
		{"s35_graph_bipartite_edge_cap", "∀ (n a b e : Nat), n = a + b → e ≤ a * b → 4 * e ≤ n * n"},

		// 8: Euclidean div-mod substitution
		{"s35_euclid_div_rem_amgm", "∀ (n d : Nat), d > 0 → (n + 1) * (n + 1) ≥ 4 * d * (n / d) * (n % d + 1)"},
		{"s35_unseen_euclid_div_rem_pure", "∀ (n d : Nat), d > 0 → n * n ≥ 4 * d * (n / d) * (n % d)"},

		// 9: Power-of-b even-product division & floor
		{"s35_pow2_choose2_div_floor", "∀ (k : Nat), (2 ^ k ∣ ((2 ^ (k + 1)) * (2 ^ (k + 1) - 1) / 2)) ∧ ((2 ^ (k + 1)) * (2 ^ (k + 1) - 1) / 2 ≥ 2 ^ (2 * k))"},
		{"s35_unseen_pow3_div_floor", "∀ (k : Nat), (3 ^ k ∣ ((3 ^ (k + 1)) * (3 ^ (k + 1) - 1) / 3)) ∧ ((3 ^ (k + 1)) * (3 ^ (k + 1) - 1) / 3 ≥ 2 * 3 ^ (2 * k))"},

		// 10 & 11 & Conjunctions: Fermat threshold, Coprime AM-GM, Consecutive odd cubes, Pell step+parity+min17, Safe linear leaf
		{"s35_fermat_p5_unit_threshold", "∀ (a : Int), ¬ (5 ∣ a) → a ≥ 2 → (5 ∣ (a ^ 4 - 1) ∧ a ^ 4 - 1 ≥ 15)"},
		{"s35_coprime_sum_prod_strict_amgm", "∀ (a b : Nat), Nat.gcd a b = 1 → a > 0 → b > 0 → a ≠ b → (Nat.gcd (a + b) (a * b) = 1 ∧ (a + b) * (a + b) ≥ 4 * a * b + 1)"},
		{"s35_consec_odd_cubes_div_bound", "∀ (k : Int), k ≥ 1 → (4 * k ∣ ((2 * k - 1) ^ 3 + (2 * k + 1) ^ 3) ∧ (2 * k - 1) ^ 3 + (2 * k + 1) ^ 3 ≥ 28 * k)"},
		{"s35_pell_step_parity_min17", "∀ (x y x1 y1 : Int), x ≥ 1 → y ≥ 1 → x * x - 2 * y * y = 1 → x1 = 3 * x + 4 * y → y1 = 2 * x + 3 * y → (x1 * x1 - 2 * y1 * y1 = 1 ∧ x1 % 2 = 1 ∧ x1 ≥ 17)"},
		{"s35_unseen_pell5_min161", "∀ (x y x1 y1 : Int), x ≥ 1 → y ≥ 1 → x * x - 5 * y * y = 1 → x1 = 9 * x + 20 * y → y1 = 4 * x + 9 * y → (x1 * x1 - 5 * y1 * y1 = 1 ∧ x1 ≥ 161)"},
		{"s35_unseen_mixed_conj_linear_leaf", "∀ (a : Int), ¬ (5 ∣ a) → a ≥ 2 → (5 ∣ (a ^ 4 - 1) ∧ 2 * a + 1 ≥ 5)"},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			res, ok := SynthesizeComposedProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeComposedProof declined %q: %s", tc.name, tc.stmt)
			}
			if err := VerifyCandidateProofBody(res.Tactic); err != nil {
				t.Fatalf("anti-cheat guard rejected tactic for %q: %v\n%s", tc.name, err, res.Tactic)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "cross_domain_compose",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), composeSynthTestProposer{t: t}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored on %q: %v", tc.name, err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("Lean 4 failed to verify %q: out=%+v\ntactic:\n%s", tc.name, out, res.Tactic)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms for %q: %s", tc.name, out.Axioms)
			}
			t.Logf("%s PROVED in %dms | engines=%v | axioms=%s", tc.name, out.ElapsedMs, res.Engines, out.Axioms)
		})
	}

	// Verify multi-line statement tolerance (`\n` whitespace).
	multiline := "∀ (a b : Int),\n  a % 5 = b % 5 →\n  a ≠ b →\n  a * a + b * b ≥ 2 * a * b + 25"
	if res, ok := SynthesizeComposedProof(multiline); !ok || VerifyCandidateProofBody(res.Tactic) != nil {
		t.Fatalf("expected SynthesizeComposedProof to tolerate multiline statement, got ok=%v", ok)
	}
}

func TestComposeStair35RejectsFalseTraps(t *testing.T) {
	traps := []struct {
		name string
		stmt string
	}{
		{"false_mod4_gap_off_by_one", "∀ (x y z : Int), (x * x + y * y - 4 * z - 2) ^ 2 ≥ 1"},
		{"false_mod5_gap26", "∀ (a b : Int), a % 5 = b % 5 → a ≠ b → a * a + b * b ≥ 2 * a * b + 26"},
		{"false_distinct_int_sq_gap2", "∀ (a b : Int), a ≠ b → a * a + b * b ≥ 2 * a * b + 2"},
		{"false_mod3_sum_sq_gap10", "∀ (x y : Int), 3 ∣ (x * x + y * y) → (x ≠ 0 ∨ y ≠ 0) → x * x + y * y ≥ 10"},
		{"false_mod5_sum_sq_gap25", "∀ (x y : Int), 5 ∣ (x * x + y * y) → (x ≠ 0 ∨ y ≠ 0) → x * x + y * y ≥ 25"},
		{"false_even_gap_cubic_27", "∀ (a b : Int), a > b → b ≥ 1 → 2 ∣ (a - b) → a ^ 3 - b ^ 3 ≥ 27"},
		{"false_odd_deg_prod_sub2", "∀ (n du dv : Nat), n % 2 = 1 → du + dv ≤ n → 4 * du * dv ≤ n * n - 2"},
		{"false_odd_deg_prod_no_parity", "∀ (n du dv : Nat), du + dv ≤ n → 4 * du * dv ≤ n * n - 1"},
		{"false_odd_reg_cap_n4", "∀ (n k e : Nat), n ≥ 5 → n % 2 = 1 → 2 * e = n * k → k < n - 1 → 2 * e ≤ n * (n - 4)"},
		{"false_pow2_sub2_at0", "∀ (k : Nat), (2 ^ k ∣ ((2 ^ (k + 1)) * (2 ^ (k + 1) - 2) / 2)) ∧ ((2 ^ (k + 1)) * (2 ^ (k + 1) - 2) / 2 ≥ 2 ^ (2 * k))"},
		{"false_pell_min18", "∀ (x y x1 y1 : Int), x ≥ 1 → y ≥ 1 → x * x - 2 * y * y = 1 → x1 = 3 * x + 4 * y → y1 = 2 * x + 3 * y → (x1 * x1 - 2 * y1 * y1 = 1 ∧ x1 % 2 = 1 ∧ x1 ≥ 18)"},
		{"false_fermat_p5_thresh16", "∀ (a : Int), ¬ (5 ∣ a) → a ≥ 2 → (5 ∣ (a ^ 4 - 1) ∧ a ^ 4 - 1 ≥ 16)"},
		{"false_consec_cubes_bound29", "∀ (k : Int), k ≥ 1 → (4 * k ∣ ((2 * k - 1) ^ 3 + (2 * k + 1) ^ 3) ∧ (2 * k - 1) ^ 3 + (2 * k + 1) ^ 3 ≥ 29 * k)"},
		{"false_mixed_conj_bad_linear_leaf", "∀ (a : Int), ¬ (5 ∣ a) → a ≥ 2 → (5 ∣ (a ^ 4 - 1) ∧ 2 * a + 1 ≥ 6)"},
		{"false_trivial_linear_conj", "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"},
	}
	for _, tc := range traps {
		if res, ok := SynthesizeComposedProof(tc.stmt); ok {
			t.Errorf("SynthesizeComposedProof MUST reject %q (%s), got engines=%v tactic:\n%s",
				tc.name, tc.stmt, res.Engines, res.Tactic)
		}
	}
}

func TestComposeStair37GeneralZeroAI(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	cases := []struct {
		name string
		stmt string
	}{
		{"s37_graph_regular_mod4_deficit", "∀ (n k e : Nat), n % 4 = 3 → 2 * e = n * k → 4 * e ≤ n * n → 4 * e ≤ n * (n - 3)"},
		{"s37_unseen_graph_regular_mod6_deficit", "∀ (n k e : Nat), n % 6 = 5 → 2 * e = n * k → 6 * e ≤ n * n → 6 * e ≤ n * (n - 5)"},
		{"s37_pythagorean_div12_min25", "∀ (a b c : Int), a * a + b * b = c * c → a ≠ 0 → b ≠ 0 → (12 ∣ (a * b) ∧ c * c ≥ 25)"},
		{"s37_unseen_pythagorean_div60_min25", "∀ (a b c : Int), a * a + b * b = c * c → a ≠ 0 → b ≠ 0 → (60 ∣ (a * b * c) ∧ c * c ≥ 25)"},
		{"s37_coprime_opp_parity_quartic", "∀ (u v : Nat), Nat.gcd u v = 1 → u % 2 ≠ v % 2 → (Nat.gcd (u * u + v * v) (u * v) = 1 ∧ u ^ 4 + v ^ 4 ≥ 2 * u ^ 2 * v ^ 2 + 1)"},
		{"s37_unseen_distinct_mod3_quad_gap", "∀ (u v : Nat), u % 3 ≠ v % 3 → u ^ 2 + v ^ 2 ≥ 2 * u * v + 1"},
		{"s37_euclid_divrem_cubic_gap", "∀ (n d : Nat), d ≥ 2 → n % d = d - 1 → (n + 1) ^ 3 ≥ d ^ 3 * (n / d + 1) ^ 3"},
		{"s37_unseen_euclid_divrem_quartic_gap", "∀ (n d : Nat), d ≥ 3 → n % d = d - 2 → (n + 2) ^ 4 ≥ d ^ 4 * (n / d + 1) ^ 4"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			res, ok := SynthesizeComposedProof(tc.stmt)
			if !ok {
				t.Fatalf("SynthesizeComposedProof declined %q: %s", tc.name, tc.stmt)
			}
			if err := VerifyCandidateProofBody(res.Tactic); err != nil {
				t.Fatalf("anti-cheat failed for %s: %v\n%s", tc.name, err, res.Tactic)
			}
			out, err := ProveConjectureLoop(ctx, LeanConjecture{
				Name:               tc.name,
				Statement:          tc.stmt,
				Domain:             "cross_domain_compose",
				MaxAttempts:        1,
				SkipCounterexample: true,
			}, NewLemmaLibrary(), composeSynthTestProposer{t: t}, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored: %v", err)
			}
			if out.EpistemicStatus != "PROVED" || !out.VerifiedByLean || out.Attempts != 1 {
				t.Fatalf("Lean failed %s: out=%+v\ntactic:\n%s", tc.name, out, res.Tactic)
			}
			if strings.Contains(out.Axioms, "sorryAx") || strings.Contains(out.Axioms, "ofReduceBool") || strings.Contains(out.Axioms, "trustCompiler") {
				t.Fatalf("forbidden axioms: %s", out.Axioms)
			}
		})
	}

	traps := []string{
		"∀ (n k e : Nat), n ≥ 3 → n % 2 = 1 → 2 * e = n * k → 4 * e ≤ n * n → 4 * e ≤ n * (n - 3)",
		"∀ (a b c : Int), a * a + b * b = c * c → a ≠ 0 → b ≠ 0 → (12 ∣ (a * b) ∧ c * c ≥ 26)",
		"∀ (n d : Nat), d ≥ 2 → n % d = d - 2 → (n + 1) ^ 3 ≥ d ^ 3 * (n / d + 1) ^ 3",
	}
	for _, stmt := range traps {
		if res, ok := SynthesizeComposedProof(stmt); ok {
			t.Errorf("must reject false claim %q, got:\n%s", stmt, res.Tactic)
		}
	}
}
