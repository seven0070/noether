package vade

import (
	"fmt"
	"math/big"
	"strings"
)

// of3ExtraOpenProblems returns the Stair 43 genuine unsolved open problems
// (Sophie Germain Primes, Infinitely Many Mersenne Primes, Composite Fermat
// Numbers for n >= 5) formalized in pure core Lean 4.37.1 with zero Mathlib
// and zero sorry.
func of3ExtraOpenProblems() []OpenProblem {
	return []OpenProblem{
		{
			ID:          "sophie_germain",
			Name:        "open_sophie_germain_primes",
			Title:       "Sophie Germain Primes Conjecture",
			Domain:      "number_theory_primes",
			Statement:   ofIsPrimePrefix + "∀ N : Nat, ∃ p : Nat, N ≤ p ∧ isPrime p ∧ isPrime (2 * p + 1)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since ~1823 (Sophie Germain). Safe primes 2p + 1 and Sophie Germain primes p are conjectured to be infinite in number (a special case of Dickson's conjecture and Schinzel's Hypothesis H), but no proof is known.",
		},
		{
			ID:          "mersenne_primes",
			Name:        "open_infinitely_many_mersenne_primes",
			Title:       "Infinitely Many Mersenne Primes",
			Domain:      "number_theory_primes",
			Statement:   ofIsPrimePrefix + "∀ N : Nat, ∃ p : Nat, N ≤ p ∧ isPrime p ∧ isPrime (2 ^ p - 1)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1644 (Marin Mersenne). Only finitely many Mersenne primes 2^p - 1 are currently known; whether infinitely many exist remains unsolved.",
		},
		{
			ID:          "fermat_composites",
			Name:        "open_fermat_numbers_composite_ge5",
			Title:       "Are All Fermat Numbers F_n = 2^(2^n) + 1 Composite for n >= 5?",
			Domain:      "number_theory_primes",
			Statement:   ofIsPrimePrefix + "∀ n : Nat, 5 ≤ n → ¬ isPrime (2 ^ (2 ^ n) + 1)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1640 (Pierre de Fermat) and 1732 (Leonhard Euler, who factored F_5 = 641 * 6700417). Only F_0..F_4 (3, 5, 17, 257, 65537) are known prime; whether any F_n with n >= 5 is prime remains unsolved.",
		},
	}
}

// -----------------------------------------------------------------------------
// Pure-Core Chunked Primality & Modular-Squaring Helpers (of3-prefixed)
// -----------------------------------------------------------------------------

// of3PrimeProofLines proves `isPrime p` in pure core Lean 4.37.1 using only
// omega, Nat.lt_or_ge, and bounded decide chunks of width <= 100 so larger
// concrete primes (e.g. 8191, 65537, 131071) elaborate quickly without hitting
// Lean's default recursion depth limit or using native_decide/ofReduceBool.
func of3PrimeProofLines(p uint64, indent string) string {
	bound := ofPrimeSqrtBound(p)
	if bound <= 100 {
		return ofPrimeProofLines(p, indent)
	}

	const chunk = uint64(100)
	lines := []string{
		indent + "refine ⟨by omega, fun d hd1 hd2 => ?_⟩",
		fmt.Sprintf("%shave hlt : d < %d := by", indent, bound),
		fmt.Sprintf("%s  cases Nat.lt_or_ge d %d with", indent, bound),
		indent + "  | inl h => exact h",
		indent + "  | inr h => have := Nat.mul_le_mul h h; omega",
	}

	// Recursively emit `cases Nat.lt_or_ge d hi` branches for [0, chunk),
	// [chunk, 2*chunk), ..., [lo, bound).
	var emit func(lo uint64, ind string)
	emit = func(lo uint64, ind string) {
		hi := lo + chunk
		if hi >= bound {
			width := bound - lo
			if lo == 0 {
				lines = append(lines, fmt.Sprintf("%sexact (by decide : ∀ x, x < %d → 2 ≤ x → %d %% x ≠ 0) d hlt hd1", ind, bound, p))
				return
			}
			lines = append(lines,
				fmt.Sprintf("%shave hchk := (by decide : ∀ k : Nat, k < %d → %d %% (k + %d) ≠ 0) (d - %d) (by omega)", ind, width, p, lo, lo),
				fmt.Sprintf("%shave heq : d - %d + %d = d := by omega", ind, lo, lo),
				ind+"rwa [heq] at hchk",
			)
			return
		}
		lines = append(lines, fmt.Sprintf("%scases Nat.lt_or_ge d %d with", ind, hi))
		if lo == 0 {
			lines = append(lines,
				fmt.Sprintf("%s| inl hlo => exact (by decide : ∀ x, x < %d → 2 ≤ x → %d %% x ≠ 0) d hlo hd1", ind, hi, p),
			)
		} else {
			lines = append(lines,
				fmt.Sprintf("%s| inl hlo =>", ind),
				fmt.Sprintf("%s  have hchk := (by decide : ∀ k : Nat, k < %d → %d %% (k + %d) ≠ 0) (d - %d) (by omega)", ind, chunk, p, lo, lo),
				fmt.Sprintf("%s  have heq : d - %d + %d = d := by omega", ind, lo, lo),
				ind+"  rwa [heq] at hchk",
			)
		}
		lines = append(lines, fmt.Sprintf("%s| inr hge =>", ind))
		emit(hi, ind+"  ")
	}

	emit(0, indent)
	return strings.Join(lines, "\n")
}

func of3NextSophieGermainAtLeast(start uint64) uint64 {
	p := start
	if p < 2 {
		p = 2
	}
	for {
		if ofIsPrimeNat(p) && ofIsPrimeNat(2*p+1) {
			return p
		}
		p++
	}
}

func of3SophieGermainTargetForRound(round int) uint64 {
	switch round {
	case 1:
		return 53
	case 2:
		return 131
	case 3:
		return 251
	default:
		return uint64(100*round - 47)
	}
}

// of3FermatSquaringSeq returns [2 mod q, 2^2 mod q, ..., 2^(2^n) mod q] using
// arbitrary-precision arithmetic so large 64-bit prime factors never overflow.
func of3FermatSquaringSeq(n uint64, q uint64) []*big.Int {
	mod := new(big.Int).SetUint64(q)
	cur := new(big.Int).Mod(big.NewInt(2), mod)
	seq := make([]*big.Int, 0, n+1)
	seq = append(seq, new(big.Int).Set(cur))
	for i := uint64(0); i < n; i++ {
		cur = new(big.Int).Mul(cur, cur)
		cur.Mod(cur, mod)
		seq = append(seq, new(big.Int).Set(cur))
	}
	return seq
}

// of3FermatModZeroProofLines proves `(2 ^ (2 ^ n) + 1) % q = 0` via n repeated
// modular squarings in pure core Lean 4.37.1.
func of3FermatModZeroProofLines(n uint64, q uint64, indent string) string {
	seq := of3FermatSquaringSeq(n, q)
	lines := []string{
		fmt.Sprintf("%shave hstep : ∀ k m r : Nat, (2 ^ (2 ^ k)) %% m = r → (2 ^ (2 ^ (k + 1))) %% m = (r * r) %% m := by", indent),
		indent + "  intro k m r hk",
		indent + "  have heq : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by",
		indent + "    rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]",
		indent + "  rw [heq, Nat.mul_mod, hk]",
		fmt.Sprintf("%shave h0 : (2 ^ (2 ^ 0)) %% %d = %s := by decide", indent, q, seq[0].String()),
	}
	for i := uint64(1); i <= n; i++ {
		lines = append(lines,
			fmt.Sprintf("%shave h%d : (2 ^ (2 ^ %d)) %% %d = %s := hstep %d _ %s h%d",
				indent, i, i, q, seq[i].String(), i-1, seq[i-1].String(), i-1),
		)
	}
	lines = append(lines,
		fmt.Sprintf("%shave hdiv : (2 ^ (2 ^ %d) + 1) %% %d = 0 := by rw [Nat.add_mod, h%d]", indent, n, q, n),
	)
	return strings.Join(lines, "\n")
}

// of3FermatCompositeProofLines proves `¬ isPrime (2 ^ (2 ^ n) + 1)` given a
// known factor q with 2 <= q <= 2^(2^(n-1)) and q | F_n.
func of3FermatCompositeProofLines(n uint64, q uint64, indent string) string {
	halfExp := uint64(1) << (n - 1)
	lines := []string{
		indent + "intro hp",
		of3FermatModZeroProofLines(n, q, indent),
		fmt.Sprintf("%shave hqle : %d ≤ 2 ^ %d := by decide", indent, q, halfExp),
		fmt.Sprintf("%shave hsq : %d * %d ≤ 2 ^ (2 ^ %d) + 1 := by", indent, q, q, n),
		fmt.Sprintf("%s  have hmul : %d * %d ≤ 2 ^ %d * 2 ^ %d := Nat.mul_le_mul hqle hqle", indent, q, q, halfExp, halfExp),
		fmt.Sprintf("%s  have hpow : 2 ^ %d * 2 ^ %d = 2 ^ (2 ^ %d) := by rw [← Nat.pow_add]", indent, halfExp, halfExp, n),
		indent + "  omega",
		fmt.Sprintf("%sexact hp.2 %d (by omega) hsq hdiv", indent, q),
	}
	return strings.Join(lines, "\n")
}

// -----------------------------------------------------------------------------
// 1. Sophie Germain Primes Conjecture
// -----------------------------------------------------------------------------

func of3BuildSophieGermainBoundedSubGoal(round int, p uint64) FrontierSubGoal {
	safe := 2*p + 1
	name := fmt.Sprintf("sophie_germain_bounded_le_%d", p)
	stmt := fmt.Sprintf("%s∀ N : Nat, N ≤ %d → ∃ q : Nat, N ≤ q ∧ isPrime q ∧ isPrime (2 * q + 1)",
		ofIsPrimePrefix, p)
	pb := strings.Join([]string{
		"dsimp only",
		"intro N hN",
		fmt.Sprintf("refine ⟨%d, hN, ?_, ?_⟩", p),
		"· " + strings.TrimPrefix(of3PrimeProofLines(p, "  "), "  "),
		"· " + strings.TrimPrefix(of3PrimeProofLines(safe, "  "), "  "),
	}, "\n")
	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: fmt.Sprintf("Certified Sophie Germain prime p = %d with safe prime 2p + 1 = %d, covering all N <= %d", p, safe, p),
	}
}

func of3GenerateSophieGermainRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "sg_base_2_3_5",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "isPrime 2 ∧ isPrime 5 ∧ isPrime 3 ∧ isPrime 7 ∧ isPrime 5 ∧ isPrime 11",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩",
				"· " + strings.TrimPrefix(of3PrimeProofLines(2, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(5, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(3, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(7, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(5, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(11, "  "), "  "),
			}, "\n"),
			Description: "Base Sophie Germain pairs: (2, 5), (3, 7), and (5, 11) are all prime",
		},
		{
			Name:      "sg_mod3_eq2",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 5 ≤ p → isPrime p → isPrime (2 * p + 1) → p % 3 = 2",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp5 hp hsg",
				"have hc : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega",
				"rcases hc with h0 | h1 | h2",
				"· exfalso",
				"  cases Nat.lt_or_ge p 9 with",
				"  | inl hlt => exact hp.2 2 (by omega) (by omega) (by omega)",
				"  | inr hge => exact hp.2 3 (by omega) (by omega) h0",
				"· exfalso",
				"  exact hsg.2 3 (by omega) (by omega) (by omega)",
				"· exact h2",
			}, "\n"),
			Description: "Every Sophie Germain prime p >= 5 satisfies p ≡ 2 (mod 3)",
		},
		{
			Name:      "sg_mod6_eq5",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 5 ≤ p → isPrime p → isPrime (2 * p + 1) → p % 6 = 5",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp5 hp hsg",
				"have hodd : p % 2 = 1 := by",
				"  by_cases h : p % 2 = 0",
				"  · exfalso; exact hp.2 2 (by omega) (by omega) h",
				"  · omega",
				"have hm3 : p % 3 = 2 := by",
				"  have hc : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega",
				"  rcases hc with h0 | h1 | h2",
				"  · exfalso",
				"    cases Nat.lt_or_ge p 9 with",
				"    | inl hlt => exact hp.2 2 (by omega) (by omega) (by omega)",
				"    | inr hge => exact hp.2 3 (by omega) (by omega) h0",
				"  · exfalso; exact hsg.2 3 (by omega) (by omega) (by omega)",
				"  · exact h2",
				"omega",
			}, "\n"),
			Description: "Every Sophie Germain prime p >= 5 satisfies p ≡ 5 (mod 6)",
		},
		{
			Name:      "sg_safe_prime_mod12_eq11",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 5 ≤ p → isPrime p → isPrime (2 * p + 1) → (2 * p + 1) % 12 = 11",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp5 hp hsg",
				"have hodd : p % 2 = 1 := by",
				"  by_cases h : p % 2 = 0",
				"  · exfalso; exact hp.2 2 (by omega) (by omega) h",
				"  · omega",
				"have hm3 : p % 3 = 2 := by",
				"  have hc : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega",
				"  rcases hc with h0 | h1 | h2",
				"  · exfalso",
				"    cases Nat.lt_or_ge p 9 with",
				"    | inl hlt => exact hp.2 2 (by omega) (by omega) (by omega)",
				"    | inr hge => exact hp.2 3 (by omega) (by omega) h0",
				"  · exfalso; exact hsg.2 3 (by omega) (by omega) (by omega)",
				"  · exact h2",
				"omega",
			}, "\n"),
			Description: "Every safe prime 2p + 1 with p >= 5 satisfies 2p + 1 ≡ 11 (mod 12)",
		},
		{
			Name:      "sg_not_mod5_eq2",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 5 ≤ p → isPrime p → isPrime (2 * p + 1) → p % 5 ≠ 2",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp5 hp hsg hm5",
				"cases Nat.lt_or_ge p 12 with",
				"| inl hlt =>",
				"  have hp7 : p = 7 := by omega",
				"  subst hp7",
				"  exact hsg.2 3 (by omega) (by omega) (by decide)",
				"| inr hge =>",
				"  exact hsg.2 5 (by omega) (by omega) (by omega)",
			}, "\n"),
			Description: "No Sophie Germain prime p >= 5 satisfies p ≡ 2 (mod 5) since 5 divides 2p + 1",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	var maxCertifiedN uint64
	for r := 1; r <= round; r++ {
		target := of3SophieGermainTargetForRound(r)
		if target <= maxCertifiedN {
			target = maxCertifiedN + 1
		}
		p := of3NextSophieGermainAtLeast(target)
		maxCertifiedN = p
		sg := of3BuildSophieGermainBoundedSubGoal(round, p)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "sg_false_every_odd_prime",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 3 ≤ p → isPrime p → isPrime (2 * p + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h7 : 2 ≤ 7 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 7 → 7 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(of3PrimeProofLines(7, "  "), "  "),
				"have h15 := h 7 (by omega) h7",
				"exact h15.2 3 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every odd prime p is a Sophie Germain prime (refuted at p = 7, 2*7+1 = 15 = 3*5)",
		},
		{
			Name:      "sg_false_all_mod6_eq5",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∀ k : Nat, 1 ≤ k → isPrime (6 * k - 1) → isPrime (2 * (6 * k - 1) + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h17 : 2 ≤ 17 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 17 → 17 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(of3PrimeProofLines(17, "  "), "  "),
				"have h35 := h 3 (by omega) h17",
				"exact h35.2 5 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every prime of the form 6k - 1 is a Sophie Germain prime (refuted at k = 3, p = 17, 2*17+1 = 35 = 5*7)",
		},
		{
			Name:      "sg_false_none_above_5",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 6 ≤ p → ¬ (isPrime p ∧ isPrime (2 * p + 1))",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"apply h 11 (by omega)",
				"refine ⟨?_, ?_⟩",
				"· " + strings.TrimPrefix(of3PrimeProofLines(11, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(23, "  "), "  "),
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: no Sophie Germain prime exists above 5 (refuted at p = 11, 2*11+1 = 23 prime)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	obstructions := []FrontierObstruction{
		{
			Modulus:     6,
			Residue:     5,
			MaxSteps:    int(maxCertifiedN),
			Description: fmt.Sprintf("Unbounded thresholds N > %d remain open in residue class 5 mod 6 (largest certified Sophie Germain prime p = %d, safe prime %d)", maxCertifiedN, maxCertifiedN, 2*maxCertifiedN+1),
		},
	}
	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// 2. Infinitely Many Mersenne Primes
// -----------------------------------------------------------------------------

func of3BuildMersenneBoundedSubGoal(round int, p uint64) FrontierSubGoal {
	mp := (uint64(1) << p) - 1
	name := fmt.Sprintf("mersenne_bounded_le_%d", p)
	stmt := fmt.Sprintf("%s∀ N : Nat, N ≤ %d → ∃ q : Nat, N ≤ q ∧ isPrime q ∧ isPrime (2 ^ q - 1)",
		ofIsPrimePrefix, p)
	pb := strings.Join([]string{
		"dsimp only",
		"intro N hN",
		fmt.Sprintf("refine ⟨%d, hN, ?_, ?_⟩", p),
		"· " + strings.TrimPrefix(of3PrimeProofLines(p, "  "), "  "),
		"· " + strings.TrimPrefix(of3PrimeProofLines(mp, "  "), "  "),
	}, "\n")
	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: fmt.Sprintf("Certified Mersenne prime M_%d = 2^%d - 1 = %d, covering all N <= %d", p, p, mp, p),
	}
}

func of3GenerateMersenneRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "mersenne_base_2_3_5_7",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "isPrime (2 ^ 2 - 1) ∧ isPrime (2 ^ 3 - 1) ∧ isPrime (2 ^ 5 - 1) ∧ isPrime (2 ^ 7 - 1)",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"refine ⟨?_, ?_, ?_, ?_⟩",
				"· " + strings.TrimPrefix(of3PrimeProofLines(3, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(7, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(31, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(127, "  "), "  "),
			}, "\n"),
			Description: "Base Mersenne primes: M_2 = 3, M_3 = 7, M_5 = 31, and M_7 = 127 are all prime",
		},
		{
			Name:      "mersenne_exp_composite_dvd",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ a b : Nat, 1 ≤ a → 1 ≤ b → (2 ^ a - 1) ∣ (2 ^ (a * b) - 1)",
			ProofBody: strings.Join([]string{
				"intro a b ha hb",
				"induction b with",
				"| zero => omega",
				"| succ k ih =>",
				"  cases k with",
				"  | zero => simp",
				"  | succ k' =>",
				"    have hih := ih (by omega)",
				"    have hpow : 2 ^ (a * (k' + 1 + 1)) = 2 ^ a * 2 ^ (a * (k' + 1)) := by",
				"      rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]",
				"    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow",
				"    have h2 : 1 ≤ 2 ^ (a * (k' + 1)) := Nat.one_le_two_pow",
				"    have hmul_sub : 2 ^ a * (2 ^ (a * (k' + 1)) - 1) = 2 ^ a * 2 ^ (a * (k' + 1)) - 2 ^ a := by",
				"      rw [Nat.mul_sub_left_distrib, Nat.mul_one]",
				"    have hge : 2 ^ a ≤ 2 ^ a * 2 ^ (a * (k' + 1)) := Nat.le_mul_of_pos_right _ h2",
				"    have hdecomp : 2 ^ (a * (k' + 1 + 1)) - 1 = 2 ^ a * (2 ^ (a * (k' + 1)) - 1) + (2 ^ a - 1) := by",
				"      rw [hpow, hmul_sub]; omega",
				"    rw [hdecomp]",
				"    rcases hih with ⟨c, hc⟩",
				"    rw [hc]",
				"    exact ⟨2 ^ a * c + 1, by rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]⟩",
			}, "\n"),
			Description: "Infinite divisibility family: (2^a - 1) | (2^(ab) - 1) for all a, b >= 1 (so Mersenne primes require prime exponents)",
		},
		{
			Name:      "mersenne_exp_ge3_odd",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 3 ≤ p → isPrime p → p % 2 = 1",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp3 hp",
				"by_cases h : p % 2 = 0",
				"· exfalso; exact hp.2 2 (by omega) (by omega) h",
				"· omega",
			}, "\n"),
			Description: "Every prime exponent p >= 3 is odd",
		},
		{
			Name:      "mersenne_even_ge4_div3",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ k : Nat, 2 ≤ k → 3 ∣ (2 ^ (2 * k) - 1)",
			ProofBody: strings.Join([]string{
				"intro k hk",
				"have hmod : ∀ m : Nat, (2 ^ (2 * m)) % 3 = 1 := by",
				"  intro m; induction m with",
				"  | zero => decide",
				"  | succ m' ih =>",
				"    have heq : 2 ^ (2 * (m' + 1)) = 2 ^ (2 * m') * 4 := by",
				"      rw [Nat.mul_succ, Nat.pow_add]",
				"    rw [heq, Nat.mul_mod, ih]",
				"have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow",
				"have h := hmod k",
				"exact Nat.dvd_of_mod_eq_zero (by omega)",
			}, "\n"),
			Description: "Every even-exponent Mersenne number 2^(2k) - 1 (k >= 2) is divisible by 3",
		},
		{
			Name:      "mersenne_mod8_eq7",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ p : Nat, 3 ≤ p → (2 ^ p - 1) % 8 = 7",
			ProofBody: strings.Join([]string{
				"intro p hp3",
				"have hdiv8 : ∀ n : Nat, 3 ≤ n → (2 ^ n) % 8 = 0 := by",
				"  intro n hn",
				"  induction n with",
				"  | zero => omega",
				"  | succ k ih =>",
				"    cases Nat.lt_or_ge k 3 with",
				"    | inl hlt =>",
				"      have hk2 : k = 2 := by omega",
				"      subst hk2; decide",
				"    | inr hge =>",
				"      rw [Nat.pow_succ, Nat.mul_mod, ih hge]",
				"have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow",
				"have h := hdiv8 p hp3",
				"omega",
			}, "\n"),
			Description: "Every Mersenne number 2^p - 1 with p >= 3 satisfies 2^p - 1 ≡ 7 (mod 8)",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	knownExps := []uint64{7, 13, 17}
	limit := round
	if limit > len(knownExps) {
		limit = len(knownExps)
	}
	var maxCertifiedP uint64
	for i := 0; i < limit; i++ {
		p := knownExps[i]
		maxCertifiedP = p
		sg := of3BuildMersenneBoundedSubGoal(round, p)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "mersenne_false_every_prime_exp",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ p : Nat, isPrime p → isPrime (2 ^ p - 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h11 : 2 ≤ 11 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 11 → 11 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(of3PrimeProofLines(11, "  "), "  "),
				"have h2047 := h 11 h11",
				"exact h2047.2 23 (by omega) (by decide) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every prime exponent gives a Mersenne prime (refuted at p = 11, 2^11 - 1 = 2047 = 23 * 89)",
		},
		{
			Name:      "mersenne_false_every_odd_exp",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 3 ≤ n → n % 2 = 1 → isPrime (2 ^ n - 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h511 := h 9 (by omega) (by decide)",
				"exact h511.2 7 (by omega) (by decide) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every odd exponent n >= 3 gives a Mersenne prime (refuted at n = 9, 2^9 - 1 = 511 = 7 * 73)",
		},
		{
			Name:      "mersenne_false_never_div7",
			Kind:      "false_probe",
			Round:     3,
			Statement: "∀ n : Nat, 1 ≤ n → (2 ^ n - 1) % 7 ≠ 0",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"exact h 3 (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: 2^n - 1 is never divisible by 7 for n >= 1 (refuted at n = 3, 2^3 - 1 = 7)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	obstructions := []FrontierObstruction{
		{
			Modulus:     2,
			Residue:     1,
			MaxSteps:    int(maxCertifiedP),
			Description: fmt.Sprintf("Unbounded prime exponents p > %d remain open (largest certified Mersenne prime M_%d = 2^%d - 1)", maxCertifiedP, maxCertifiedP, maxCertifiedP),
		},
	}
	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// 3. Fermat Numbers Composite for n >= 5
// -----------------------------------------------------------------------------

type of3FermatCert struct {
	N      uint64
	Factor uint64
	Source string
}

var of3KnownFermatCerts = []of3FermatCert{
	{N: 5, Factor: 641, Source: "Euler 1732"},
	{N: 6, Factor: 274177, Source: "Clausen 1855"},
	{N: 7, Factor: 59649589127497217, Source: "Morrison-Brillhart 1970"},
	{N: 8, Factor: 1238926361552897, Source: "Brent-Pollard 1980"},
}

func of3BuildFermatBoundedSubGoal(round int, cert of3FermatCert) FrontierSubGoal {
	name := fmt.Sprintf("fermat_f%d_composite", cert.N)
	stmt := fmt.Sprintf("%s¬ isPrime (2 ^ (2 ^ %d) + 1)", ofIsPrimePrefix, cert.N)
	pb := "dsimp only\n" + of3FermatCompositeProofLines(cert.N, cert.Factor, "")
	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: fmt.Sprintf("Certified compositeness of F_%d = 2^(2^%d) + 1 via factor %d (%s) and %d modular squarings", cert.N, cert.N, cert.Factor, cert.Source, cert.N),
	}
}

func of3GenerateFermatRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "fermat_base_primes_0_to_3",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "isPrime (2 ^ (2 ^ 0) + 1) ∧ isPrime (2 ^ (2 ^ 1) + 1) ∧ isPrime (2 ^ (2 ^ 2) + 1) ∧ isPrime (2 ^ (2 ^ 3) + 1)",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"refine ⟨?_, ?_, ?_, ?_⟩",
				"· " + strings.TrimPrefix(of3PrimeProofLines(3, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(5, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(17, "  "), "  "),
				"· " + strings.TrimPrefix(of3PrimeProofLines(257, "  "), "  "),
			}, "\n"),
			Description: "Base Fermat primes: F_0 = 3, F_1 = 5, F_2 = 17, and F_3 = 257 are all prime",
		},
		{
			Name:      "fermat_mod3_eq2_ge1",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, 1 ≤ n → (2 ^ (2 ^ n) + 1) % 3 = 2",
			ProofBody: strings.Join([]string{
				"intro n hn",
				"have hpow : ∀ m : Nat, 1 ≤ m → (2 ^ (2 ^ m)) % 3 = 1 := by",
				"  intro m hm",
				"  induction m with",
				"  | zero => omega",
				"  | succ k ih =>",
				"    cases k with",
				"    | zero => decide",
				"    | succ k' =>",
				"      have heq : 2 ^ (2 ^ (k' + 1 + 1)) = 2 ^ (2 ^ (k' + 1)) * 2 ^ (2 ^ (k' + 1)) := by",
				"        rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]",
				"      rw [heq, Nat.mul_mod, ih (by omega)]",
				"rw [Nat.add_mod, hpow n hn]",
			}, "\n"),
			Description: "Every Fermat number F_n for n >= 1 satisfies F_n ≡ 2 (mod 3) (note F_0 = 3 ≡ 0 mod 3)",
		},
		{
			Name:      "fermat_mod10_eq7_ge2",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, 2 ≤ n → (2 ^ (2 ^ n) + 1) % 10 = 7",
			ProofBody: strings.Join([]string{
				"intro n hn",
				"have hpow : ∀ m : Nat, 2 ≤ m → (2 ^ (2 ^ m)) % 10 = 6 := by",
				"  intro m hm",
				"  induction m with",
				"  | zero => omega",
				"  | succ k ih =>",
				"    cases Nat.lt_or_ge k 2 with",
				"    | inl hlt =>",
				"      have hk1 : k = 1 := by omega",
				"      subst hk1; decide",
				"    | inr hge =>",
				"      have heq : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by",
				"        rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]",
				"      rw [heq, Nat.mul_mod, ih hge]",
				"rw [Nat.add_mod, hpow n hn]",
			}, "\n"),
			Description: "Every Fermat number F_n for n >= 2 ends in 7 in base 10 (F_n ≡ 7 mod 10)",
		},
		{
			Name:      "fermat_dvd_next_minus_2",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, (2 ^ (2 ^ n) + 1) ∣ (2 ^ (2 ^ (n + 1)) - 1)",
			ProofBody: strings.Join([]string{
				"intro n",
				"have hpos : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow",
				"refine ⟨2 ^ (2 ^ n) - 1, ?_⟩",
				"have heq : 2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by",
				"  rw [← Nat.pow_add, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm]",
				"rw [heq, Nat.add_mul, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.one_mul]",
				"have hge : 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := Nat.le_mul_of_pos_right _ hpos",
				"omega",
			}, "\n"),
			Description: "Goldbach recurrence step: F_n | (F_{n+1} - 2) = 2^(2^(n+1)) - 1 for all n >= 0",
		},
		{
			Name:      "fermat_f5_div_641",
			Kind:      "invariant",
			Round:     round,
			Statement: "641 ∣ (2 ^ (2 ^ 5) + 1)",
			ProofBody: strings.Join([]string{
				of3FermatModZeroProofLines(5, 641, ""),
				"exact Nat.dvd_of_mod_eq_zero hdiv",
			}, "\n"),
			Description: "Euler's 1732 theorem: 641 | F_5 = 2^32 + 1 proved via 5 repeated modular squarings",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	limit := round
	if limit > len(of3KnownFermatCerts) {
		limit = len(of3KnownFermatCerts)
	}
	var maxCertifiedN uint64
	for i := 0; i < limit; i++ {
		cert := of3KnownFermatCerts[i]
		maxCertifiedN = cert.N
		sg := of3BuildFermatBoundedSubGoal(round, cert)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "fermat_false_all_prime",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ n : Nat, isPrime (2 ^ (2 ^ n) + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have hp : 2 ≤ 2 ^ (2 ^ 5) + 1 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 2 ^ (2 ^ 5) + 1 → (2 ^ (2 ^ 5) + 1) % d ≠ 0 := h 5",
				of3FermatModZeroProofLines(5, 641, ""),
				"exact hp.2 641 (by omega) (by decide) hdiv",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "Fermat's original 1640 claim that all F_n are prime (refuted at n = 5 by Euler's factor 641)",
		},
		{
			Name:      "fermat_false_composite_ge4",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 4 ≤ n → ¬ isPrime (2 ^ (2 ^ n) + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"apply h 4 (by omega)",
				of3PrimeProofLines(65537, ""),
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every F_n for n >= 4 is composite (refuted at n = 4, F_4 = 65537 is prime)",
		},
		{
			Name:      "fermat_false_none_gt100",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 100 < 2 ^ (2 ^ n) + 1 → ¬ isPrime (2 ^ (2 ^ n) + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"apply h 3 (by decide)",
				of3PrimeProofLines(257, ""),
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: no Fermat prime exceeds 100 (refuted at n = 3, F_3 = 257 is prime)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	obstructions := []FrontierObstruction{
		{
			Modulus:     1,
			Residue:     0,
			MaxSteps:    int(maxCertifiedN),
			Description: fmt.Sprintf("Unbounded Fermat indices n >= %d remain open (compositeness certified for F_5..F_%d via repeated modular squaring)", maxCertifiedN+1, maxCertifiedN),
		},
	}
	return subGoals, obstructions
}
