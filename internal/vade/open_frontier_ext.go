package vade

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	ofxSigmaAuxPrefix = "let rec sigmaAux : Nat → Nat → Nat\n  | 0, _ => 0\n  | k + 1, n => (if n % (k + 1) = 0 then k + 1 else 0) + sigmaAux k n\n"
	ofxFactPrefix     = "let rec fact : Nat → Nat\n  | 0 => 1\n  | n + 1 => (n + 1) * fact n\n"
)

// ofxExtraOpenProblems returns the Stair 41 genuine unsolved open problems
// (Twin Primes, Odd Perfect Numbers, Brocard's Problem) formalized in pure
// core Lean 4.37.1 with zero Mathlib and zero sorry.
func ofxExtraOpenProblems() []OpenProblem {
	return []OpenProblem{
		{
			ID:          "twin_primes",
			Name:        "open_twin_prime_conjecture",
			Title:       "Twin Prime Conjecture",
			Domain:      "number_theory_primes",
			Statement:   ofIsPrimePrefix + "∀ N : Nat, ∃ p : Nat, N ≤ p ∧ isPrime p ∧ isPrime (p + 2)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since antiquity (de Polignac 1849). Bounded prime gaps (Zhang 2013, Maynard-Tao) are proved, currently <= 246, but gap 2 remains unsolved.",
		},
		{
			ID:          "odd_perfect",
			Name:        "open_no_odd_perfect_number",
			Title:       "Existence of an Odd Perfect Number",
			Domain:      "number_theory_divisors",
			Statement:   ofxSigmaAuxPrefix + "∀ n : Nat, 1 ≤ n → n % 2 = 1 → sigmaAux n n ≠ 2 * n",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Oldest unsolved problem in mathematics (~2,300+ years, Euclid/Euler). Any odd perfect number must exceed 10^1500 and have at least 10 distinct prime factors, yet nonexistence remains open.",
		},
		{
			ID:          "brocard",
			Name:        "open_brocard_brown_numbers",
			Title:       "Brocard's Problem (Brown Numbers)",
			Domain:      "number_theory_diophantine",
			Statement:   ofxFactPrefix + "∀ n m : Nat, 8 ≤ n → fact n + 1 ≠ m * m",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1876 (Henri Brocard / Srinivasa Ramanujan 1913). Only known solutions to n! + 1 = m^2 are (4, 5), (5, 11), and (7, 71).",
		},
	}
}

// -----------------------------------------------------------------------------
// Twin Prime Conjecture Stepping-Stone & False-Probe Generator
// -----------------------------------------------------------------------------

func ofxNextTwinPrimeAtLeast(start uint64) uint64 {
	if start <= 3 {
		return 3
	}
	p := start
	if p%2 == 0 {
		p++
	}
	for {
		if ofIsPrimeNat(p) && ofIsPrimeNat(p+2) {
			return p
		}
		p += 2
	}
}

func ofxTwinPrimeTargetForRound(round int) uint64 {
	switch round {
	case 1:
		return 59
	case 2:
		return 149
	case 3:
		return 281
	default:
		return uint64(100*round - 40)
	}
}

func ofxBuildTwinBoundedSubGoal(round int, p uint64) FrontierSubGoal {
	name := fmt.Sprintf("twin_primes_bounded_le_%d", p)
	stmt := fmt.Sprintf("%s∀ N : Nat, N ≤ %d → ∃ p : Nat, N ≤ p ∧ isPrime p ∧ isPrime (p + 2)",
		ofIsPrimePrefix, p)
	pb := strings.Join([]string{
		"dsimp only",
		"intro N hN",
		fmt.Sprintf("refine ⟨%d, hN, ?_, ?_⟩", p),
		"· " + strings.TrimPrefix(ofPrimeProofLines(p, "  "), "  "),
		"· " + strings.TrimPrefix(ofPrimeProofLines(p+2, "  "), "  "),
	}, "\n")
	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb,
		Description: fmt.Sprintf("Certified twin prime pair (%d, %d) covering all thresholds N <= %d", p, p+2, p),
	}
}

func ofxGenerateTwinPrimesRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "twin_primes_base_3_5",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "isPrime 3 ∧ isPrime 5",
			ProofBody: "dsimp only\nrefine ⟨?_, ?_⟩\n· " +
				strings.TrimPrefix(ofPrimeProofLines(3, "  "), "  ") + "\n· " +
				strings.TrimPrefix(ofPrimeProofLines(5, "  "), "  "),
			Description: "Base twin prime pair: (3, 5) are both prime",
		},
		{
			Name:      "twin_primes_mod6_structure",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 5 ≤ p → isPrime p → isPrime (p + 2) → p % 6 = 5",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hge hp hp2",
				"have hnot2 : p % 2 ≠ 0 := hp.2 2 (by omega) (by omega)",
				"by_cases hlt : p < 9",
				"· have hcases : p = 5 ∨ p = 7 := by omega",
				"  rcases hcases with rfl | rfl",
				"  · omega",
				"  · exfalso; exact hp2.2 3 (by omega) (by omega) (by decide)",
				"· have hnot3p : p % 3 ≠ 0 := hp.2 3 (by omega) (by omega)",
				"  have hnot3p2 : (p + 2) % 3 ≠ 0 := hp2.2 3 (by omega) (by omega)",
				"  have h2 : (p % 6) % 2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; omega",
				"  have h3 : (p % 6) % 3 = 2 := by rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]; omega",
				"  omega",
			}, "\n"),
			Description: "Every twin prime pair (p, p + 2) with p >= 5 satisfies p = 5 (mod 6)",
		},
		{
			Name:      "twin_primes_middle_div_6",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 5 ≤ p → isPrime p → isPrime (p + 2) → (p + 1) % 6 = 0",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hge hp hp2",
				"have hnot2 : p % 2 ≠ 0 := hp.2 2 (by omega) (by omega)",
				"by_cases hlt : p < 9",
				"· have hcases : p = 5 ∨ p = 7 := by omega",
				"  rcases hcases with rfl | rfl",
				"  · omega",
				"  · exfalso; exact hp2.2 3 (by omega) (by omega) (by decide)",
				"· have hnot3p : p % 3 ≠ 0 := hp.2 3 (by omega) (by omega)",
				"  have hnot3p2 : (p + 2) % 3 ≠ 0 := hp2.2 3 (by omega) (by omega)",
				"  have h2 : (p % 6) % 2 = 1 := by rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]; omega",
				"  have h3 : (p % 6) % 3 = 2 := by rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]; omega",
				"  have h5 : p % 6 = 5 := by omega",
				"  omega",
			}, "\n"),
			Description: "For every twin prime pair (p, p + 2) with p >= 5, the midpoint p + 1 is divisible by 6",
		},
		{
			Name:      "twin_primes_unique_triplet_3_5_7",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, isPrime p → isPrime (p + 2) → isPrime (p + 4) → p = 3",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp hp2 hp4",
				"have hge2 : 2 ≤ p := hp.1",
				"by_cases hlt : p < 9",
				"· have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega",
				"  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl",
				"  · exfalso; exact hp2.2 2 (by omega) (by omega) (by decide)",
				"  · rfl",
				"  · exfalso; exact hp.2 2 (by omega) (by omega) (by decide)",
				"  · exfalso; exact hp4.2 3 (by omega) (by omega) (by decide)",
				"  · exfalso; exact hp.2 2 (by omega) (by omega) (by decide)",
				"  · exfalso; exact hp2.2 3 (by omega) (by omega) (by decide)",
				"  · exfalso; exact hp.2 2 (by omega) (by omega) (by decide)",
				"· have hmod : p % 3 = 0 ∨ (p + 2) % 3 = 0 ∨ (p + 4) % 3 = 0 := by omega",
				"  rcases hmod with hm | hm | hm",
				"  · exfalso; exact hp.2 3 (by omega) (by omega) hm",
				"  · exfalso; exact hp2.2 3 (by omega) (by omega) hm",
				"  · exfalso; exact hp4.2 3 (by omega) (by omega) hm",
			}, "\n"),
			Description: "(3, 5, 7) is the unique prime triplet of the form (p, p + 2, p + 4)",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	var maxCertifiedN uint64
	for r := 1; r <= round; r++ {
		target := ofxTwinPrimeTargetForRound(r)
		if target <= maxCertifiedN {
			target = maxCertifiedN + 1
		}
		p := ofxNextTwinPrimeAtLeast(target)
		maxCertifiedN = p
		sg := ofxBuildTwinBoundedSubGoal(round, p)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "twin_false_all_6k_pm1_prime",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ k : Nat, 1 ≤ k → isPrime (6 * k - 1) ∧ isPrime (6 * k + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h4 := (h 4 (by omega)).2",
				"exact h4.2 5 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: (6k - 1, 6k + 1) is always a twin prime pair (refuted at k = 4, 25 = 5 * 5)",
		},
		{
			Name:      "twin_false_prime_triplet_ge5",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∃ p : Nat, 5 ≤ p ∧ isPrime p ∧ isPrime (p + 2) ∧ isPrime (p + 4)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"rcases h with ⟨p, hge, hp, hp2, hp4⟩",
				"by_cases hlt : p < 9",
				"· have hcases : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega",
				"  rcases hcases with rfl | rfl | rfl | rfl",
				"  · exact hp4.2 3 (by omega) (by omega) (by decide)",
				"  · exact hp.2 2 (by omega) (by omega) (by decide)",
				"  · exact hp2.2 3 (by omega) (by omega) (by decide)",
				"  · exact hp.2 2 (by omega) (by omega) (by decide)",
				"· have hmod : p % 3 = 0 ∨ (p + 2) % 3 = 0 ∨ (p + 4) % 3 = 0 := by omega",
				"  rcases hmod with hm | hm | hm",
				"  · exact hp.2 3 (by omega) (by omega) hm",
				"  · exact hp2.2 3 (by omega) (by omega) hm",
				"  · exact hp4.2 3 (by omega) (by omega) hm",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: there exists a prime triplet (p, p + 2, p + 4) with p >= 5 (refuted by mod-3 pigeonhole)",
		},
		{
			Name:      "twin_false_every_odd_prime_has_twin",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofIsPrimePrefix + "∀ p : Nat, 3 ≤ p → isPrime p → isPrime (p + 2)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h7 : 2 ≤ 7 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 7 → 7 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(7, "  "), "  "),
				"have h9 := h 7 (by omega) h7",
				"exact h9.2 3 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every odd prime p >= 3 has p + 2 prime (refuted at p = 7, 9 = 3 * 3)",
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
			Description: fmt.Sprintf("Unbounded twin prime pairs (p, p + 2) with p > %d remain open (all p >= 5 satisfy p = 5 mod 6)", maxCertifiedN),
		},
	}
	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// Odd Perfect Number Stepping-Stone & False-Probe Generator
// -----------------------------------------------------------------------------

func ofxOddPerfectRangeForRound(round int) (lo, hi uint64) {
	switch round {
	case 1:
		return 1, 21
	case 2:
		return 23, 45
	case 3:
		return 47, 75
	default:
		lo = uint64(77 + 24*(round-4))
		return lo, lo + 22
	}
}

func ofxSigma(n uint64) uint64 {
	var sum uint64
	for d := uint64(1); d <= n; d++ {
		if n%d == 0 {
			sum += d
		}
	}
	return sum
}

func ofxBuildOddPerfectBoundedSubGoal(round int, lo, hi uint64) FrontierSubGoal {
	name := fmt.Sprintf("odd_perfect_bounded_%d_to_%d", lo, hi)
	stmt := fmt.Sprintf("%s∀ n : Nat, %d ≤ n → n ≤ %d → n %% 2 = 1 → sigmaAux n n ≠ 2 * n",
		ofxSigmaAuxPrefix, lo, hi)

	var pb strings.Builder
	pb.WriteString("intro n hlo hhi hodd\n")
	var disj, rfls []string
	var odds []uint64
	for n := lo; n <= hi; n++ {
		if n%2 == 1 {
			odds = append(odds, n)
			disj = append(disj, fmt.Sprintf("n = %d", n))
			rfls = append(rfls, "rfl")
		}
	}
	fmt.Fprintf(&pb, "have hcases : %s := by omega\n", strings.Join(disj, " ∨ "))
	fmt.Fprintf(&pb, "rcases hcases with %s\n", strings.Join(rfls, " | "))
	for _, n := range odds {
		sig := ofxSigma(n)
		fmt.Fprintf(&pb, "· have hval : %s__stmt.sigmaAux %d %d = %d := by rfl\n", name, n, n, sig)
		pb.WriteString("  omega\n")
	}

	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb.String(),
		Description: fmt.Sprintf("Certified non-existence of odd perfect numbers in [%d, %d] via exact divisor sums", lo, hi),
	}
}

func ofxGenerateOddPerfectRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:        "odd_perfect_not_1",
			Kind:        "invariant",
			Round:       round,
			Statement:   ofxSigmaAuxPrefix + "sigmaAux 1 1 ≠ 2 * 1",
			ProofBody:   "decide",
			Description: "Base case: 1 is not perfect (sigma(1) = 1 != 2)",
		},
		{
			Name:      "odd_perfect_sigma_self_ge_n",
			Kind:      "invariant",
			Round:     round,
			Statement: ofxSigmaAuxPrefix + "∀ n : Nat, 1 ≤ n → n ≤ sigmaAux n n",
			ProofBody: strings.Join([]string{
				"intro n hn",
				"cases n with",
				"| zero => omega",
				"| succ k =>",
				"  rw [odd_perfect_sigma_self_ge_n__stmt.sigmaAux.eq_2]",
				"  have hmod : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)",
				"  simp [hmod]",
			}, "\n"),
			Description: "Every positive integer divides itself, so n <= sigma(n)",
		},
		{
			Name:      "odd_perfect_sigma_ge_succ_for_ge2",
			Kind:      "invariant",
			Round:     round,
			Statement: ofxSigmaAuxPrefix + "∀ n : Nat, 2 ≤ n → n + 1 ≤ sigmaAux n n",
			ProofBody: strings.Join([]string{
				"intro n hn",
				"have h1 : ∀ k : Nat, 1 ≤ k → 1 ≤ odd_perfect_sigma_ge_succ_for_ge2__stmt.sigmaAux k n := by",
				"  intro k hk",
				"  induction k with",
				"  | zero => omega",
				"  | succ j ih =>",
				"    cases j with",
				"    | zero =>",
				"      rw [odd_perfect_sigma_ge_succ_for_ge2__stmt.sigmaAux.eq_2]",
				"      simp [Nat.mod_one]",
				"    | succ j' =>",
				"      rw [odd_perfect_sigma_ge_succ_for_ge2__stmt.sigmaAux.eq_2]",
				"      have hj := ih (by omega)",
				"      omega",
				"cases n with",
				"| zero => omega",
				"| succ k =>",
				"  rw [odd_perfect_sigma_ge_succ_for_ge2__stmt.sigmaAux.eq_2]",
				"  have hmod : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)",
				"  simp only [hmod, ↓reduceIte]",
				"  have hk := h1 k (by omega)",
				"  omega",
			}, "\n"),
			Description: "Every integer n >= 2 has distinct divisors 1 and n, so n + 1 <= sigma(n)",
		},
		{
			Name:      "odd_perfect_no_prime_is_perfect",
			Kind:      "invariant",
			Round:     round,
			Statement: ofxSigmaAuxPrefix + ofIsPrimePrefix + "∀ p : Nat, isPrime p → sigmaAux p p ≠ 2 * p",
			ProofBody: strings.Join([]string{
				"intro p hp",
				"have hinner : ∀ k : Nat, 1 ≤ k → k < p → odd_perfect_no_prime_is_perfect__stmt.sigmaAux k p = 1 := by",
				"  intro k hk hkp",
				"  induction k with",
				"  | zero => omega",
				"  | succ j ih =>",
				"    cases j with",
				"    | zero =>",
				"      rw [odd_perfect_no_prime_is_perfect__stmt.sigmaAux.eq_2, odd_perfect_no_prime_is_perfect__stmt.sigmaAux.eq_1]",
				"      simp [Nat.mod_one]",
				"    | succ j' =>",
				"      rw [odd_perfect_no_prime_is_perfect__stmt.sigmaAux.eq_2]",
				"      have hndvd : p % (j' + 2) ≠ 0 := by",
				"        intro hzero",
				"        have hmul : (j' + 2) * (p / (j' + 2)) = p := by",
				"          have hd := Nat.div_add_mod p (j' + 2)",
				"          omega",
				"        have hqge2 : 2 ≤ p / (j' + 2) := by",
				"          cases hq : p / (j' + 2) with",
				"          | zero => rw [hq] at hmul; omega",
				"          | succ q' =>",
				"            cases q' with",
				"            | zero => rw [hq] at hmul; omega",
				"            | succ _ => omega",
				"        by_cases hle : (j' + 2) * (j' + 2) ≤ p",
				"        · exact hp.2 (j' + 2) (by omega) hle hzero",
				"        · have hqlt : p / (j' + 2) ≤ j' + 2 := by",
				"            cases Nat.lt_or_ge (j' + 2) (p / (j' + 2)) with",
				"            | inl hlt2 =>",
				"              have : (j' + 2) * (j' + 2) ≤ (j' + 2) * (p / (j' + 2)) := Nat.mul_le_mul_left _ (by omega)",
				"              omega",
				"            | inr hge2 => exact hge2",
				"          have hqsq : (p / (j' + 2)) * (p / (j' + 2)) ≤ p := by",
				"            have := Nat.mul_le_mul_right (p / (j' + 2)) hqlt",
				"            omega",
				"          have hqzero : p % (p / (j' + 2)) = 0 := by",
				"            have hdvdq : (p / (j' + 2)) ∣ p := ⟨j' + 2, by rw [Nat.mul_comm]; exact hmul.symm⟩",
				"            exact Nat.mod_eq_zero_of_dvd hdvdq",
				"          exact hp.2 (p / (j' + 2)) hqge2 hqsq hqzero",
				"      have hih := ih (by omega) (by omega)",
				"      simp [hndvd, hih]",
				"have hp2 : 2 ≤ p := hp.1",
				"cases p with",
				"| zero => omega",
				"| succ k =>",
				"  rw [odd_perfect_no_prime_is_perfect__stmt.sigmaAux.eq_2]",
				"  have hmod : (k + 1) % (k + 1) = 0 := Nat.mod_self (k + 1)",
				"  have hk := hinner k (by omega) (by omega)",
				"  simp only [hmod, ↓reduceIte, hk]",
				"  omega",
			}, "\n"),
			Description: "Infinite family theorem: no prime p is perfect (sigma(p) = p + 1 != 2p)",
		},
		{
			Name:      "odd_perfect_semiprime_sigma_formula_lt",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ p q : Nat, 3 ≤ p → p < q → (p + 1) * (q + 1) < 2 * (p * q)",
			ProofBody: strings.Join([]string{
				"intro p q hp hlt",
				"have hpa : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩",
				"rcases hpa with ⟨a, rfl⟩",
				"have hqb : ∃ b, q = a + b + 4 := ⟨q - a - 4, by omega⟩",
				"rcases hqb with ⟨b, rfl⟩",
				"have h1 : (a + 3 + 1) * (a + b + 4 + 1) = a * a + a * b + 9 * a + 4 * b + 20 := by",
				"  simp [Nat.add_mul, Nat.mul_add]; omega",
				"have h2 : 2 * ((a + 3) * (a + b + 4)) = 2 * (a * a) + 2 * (a * b) + 14 * a + 6 * b + 24 := by",
				"  simp [Nat.add_mul, Nat.mul_add]; omega",
				"omega",
			}, "\n"),
			Description: "Algebraic obstruction: for distinct odd primes 3 <= p < q, sigma(pq) = (p + 1)(q + 1) < 2pq, ruling out all odd distinct-prime semiprimes",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	var maxCertifiedOdd uint64
	for r := 1; r <= round; r++ {
		lo, hi := ofxOddPerfectRangeForRound(r)
		maxCertifiedOdd = hi
		sg := ofxBuildOddPerfectBoundedSubGoal(round, lo, hi)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:             "odd_perfect_false_no_even_perfect",
			Kind:             "false_probe",
			Round:            1,
			Statement:        ofxSigmaAuxPrefix + "∀ n : Nat, 2 ≤ n → n % 2 = 0 → sigmaAux n n ≠ 2 * n",
			RefutationTactic: "intro h\nexact h 6 (by omega) (by omega) (by decide)",
			ExpectRefuted:    true,
			Description:      "False conjecture: no even perfect numbers exist (refuted at n = 6 where sigma(6) = 12)",
		},
		{
			Name:      "odd_perfect_false_prime_sigma_2p",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofxSigmaAuxPrefix + ofIsPrimePrefix + "∀ p : Nat, isPrime p → sigmaAux p p = 2 * p",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h3 : 2 ≤ 3 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 3 → 3 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(3, "  "), "  "),
				"have heq := h 3 h3",
				"revert heq",
				"decide",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: primes satisfy sigma(p) = 2p (refuted at p = 3 where sigma(3) = 4)",
		},
		{
			Name:      "odd_perfect_false_odd_sigma_le_n_plus_3",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofxSigmaAuxPrefix + "∀ n : Nat, 1 ≤ n → n % 2 = 1 → sigmaAux n n ≤ n + 3",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h15 := h 15 (by omega) (by omega)",
				"revert h15",
				"decide",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: sigma(n) <= n + 3 for all odd n (refuted at n = 15 where sigma(15) = 24)",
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
			MaxSteps:    int(maxCertifiedOdd),
			Description: fmt.Sprintf("Unbounded odd integers n > %d (and odd integers with >= 3 distinct prime factors) remain open", maxCertifiedOdd),
		},
	}
	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// Brocard's Problem (Brown Numbers) Stepping-Stone & False-Probe Generator
// -----------------------------------------------------------------------------

func ofxFactBig(n uint64) *big.Int {
	res := big.NewInt(1)
	for i := uint64(2); i <= n; i++ {
		res.Mul(res, new(big.Int).SetUint64(i))
	}
	return res
}

func ofxBrocardRangeForRound(round int) (lo, hi uint64) {
	lo = uint64(8 + 3*(round-1))
	return lo, lo + 2
}

func ofxBuildBrocardBoundedSubGoal(round int, lo, hi uint64) FrontierSubGoal {
	name := fmt.Sprintf("brocard_bounded_%d_to_%d", lo, hi)
	stmt := fmt.Sprintf("%s∀ n m : Nat, %d ≤ n → n ≤ %d → fact n + 1 ≠ m * m",
		ofxFactPrefix, lo, hi)

	var pb strings.Builder
	pb.WriteString("intro n m hlo hhi\n")
	var disj, rfls []string
	for n := lo; n <= hi; n++ {
		disj = append(disj, fmt.Sprintf("n = %d", n))
		rfls = append(rfls, "rfl")
	}
	fmt.Fprintf(&pb, "have hcases : %s := by omega\n", strings.Join(disj, " ∨ "))
	fmt.Fprintf(&pb, "rcases hcases with %s\n", strings.Join(rfls, " | "))
	one := big.NewInt(1)
	for n := lo; n <= hi; n++ {
		val := new(big.Int).Add(ofxFactBig(n), one)
		k := new(big.Int).Sqrt(val)
		kPlus1 := new(big.Int).Add(k, one)
		kSq := new(big.Int).Mul(k, k)
		kPlus1Sq := new(big.Int).Mul(kPlus1, kPlus1)

		fmt.Fprintf(&pb, "· have hval : %s__stmt.fact %d + 1 = %s := by rfl\n", name, n, val.String())
		fmt.Fprintf(&pb, "  have hloSq : %s * %s = %s := by rfl\n", k.String(), k.String(), kSq.String())
		fmt.Fprintf(&pb, "  have hhiSq : %s * %s = %s := by rfl\n", kPlus1.String(), kPlus1.String(), kPlus1Sq.String())
		fmt.Fprintf(&pb, "  by_cases hm : m ≤ %s\n", k.String())
		fmt.Fprintf(&pb, "  · have hle : m * m ≤ %s * %s := Nat.mul_le_mul hm hm\n", k.String(), k.String())
		pb.WriteString("    omega\n")
		fmt.Fprintf(&pb, "  · have hge : %s ≤ m := by omega\n", kPlus1.String())
		fmt.Fprintf(&pb, "    have hle : %s * %s ≤ m * m := Nat.mul_le_mul hge hge\n", kPlus1.String(), kPlus1.String())
		pb.WriteString("    omega\n")
	}

	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb.String(),
		Description: fmt.Sprintf("Certified non-existence of Brown numbers n! + 1 = m^2 for n in [%d, %d] via exact isqrt bracketing", lo, hi),
	}
}

func ofxGenerateBrocardRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:        "brocard_brown_4_5",
			Kind:        "invariant",
			Round:       round,
			Statement:   ofxFactPrefix + "fact 4 + 1 = 5 * 5",
			ProofBody:   "decide",
			Description: "Known Brown number solution: 4! + 1 = 25 = 5^2",
		},
		{
			Name:        "brocard_brown_5_11",
			Kind:        "invariant",
			Round:       round,
			Statement:   ofxFactPrefix + "fact 5 + 1 = 11 * 11",
			ProofBody:   "decide",
			Description: "Known Brown number solution: 5! + 1 = 121 = 11^2",
		},
		{
			Name:        "brocard_brown_7_71",
			Kind:        "invariant",
			Round:       round,
			Statement:   ofxFactPrefix + "fact 7 + 1 = 71 * 71",
			ProofBody:   "decide",
			Description: "Known Brown number solution: 7! + 1 = 5041 = 71^2",
		},
		{
			Name:      "brocard_mod4_fact_zero",
			Kind:      "invariant",
			Round:     round,
			Statement: ofxFactPrefix + "∀ n : Nat, 4 ≤ n → fact n % 4 = 0",
			ProofBody: strings.Join([]string{
				"intro n hn",
				"induction n with",
				"| zero => omega",
				"| succ k ih =>",
				"  by_cases h4 : 4 ≤ k",
				"  · rw [brocard_mod4_fact_zero__stmt.fact.eq_2, Nat.mul_mod, ih h4]",
				"    simp",
				"  · have hk : k = 3 := by omega",
				"    subst hk",
				"    decide",
			}, "\n"),
			Description: "For all n >= 4, n! is divisible by 4",
		},
		{
			Name:      "brocard_mod8_forces_m_sq_1",
			Kind:      "invariant",
			Round:     round,
			Statement: ofxFactPrefix + "∀ n m : Nat, 4 ≤ n → fact n + 1 = m * m → (m * m) % 8 = 1",
			ProofBody: strings.Join([]string{
				"intro n m hn heq",
				"have hmod8All : ∀ j : Nat, 4 ≤ j → brocard_mod8_forces_m_sq_1__stmt.fact j % 8 = 0 := by",
				"  intro j hj",
				"  induction j with",
				"  | zero => omega",
				"  | succ k ih =>",
				"    by_cases h4 : 4 ≤ k",
				"    · rw [brocard_mod8_forces_m_sq_1__stmt.fact.eq_2, Nat.mul_mod, ih h4]",
				"      simp",
				"    · have hk : k = 3 := by omega",
				"      subst hk",
				"      decide",
				"have hmod8 := hmod8All n hn",
				"omega",
			}, "\n"),
			Description: "For all n >= 4, any solution n! + 1 = m^2 satisfies m^2 = 1 (mod 8), eliminating all even m",
		},
		{
			Name:      "brocard_mod10_last_digit",
			Kind:      "invariant",
			Round:     round,
			Statement: ofxFactPrefix + "∀ n m : Nat, 5 ≤ n → fact n + 1 = m * m → m % 10 = 1 ∨ m % 10 = 9",
			ProofBody: strings.Join([]string{
				"intro n m hn heq",
				"have hmod10All : ∀ j : Nat, 5 ≤ j → brocard_mod10_last_digit__stmt.fact j % 10 = 0 := by",
				"  intro j hj",
				"  induction j with",
				"  | zero => omega",
				"  | succ k ih =>",
				"    by_cases h5 : 5 ≤ k",
				"    · rw [brocard_mod10_last_digit__stmt.fact.eq_2, Nat.mul_mod, ih h5]",
				"      simp",
				"    · have hk : k = 4 := by omega",
				"      subst hk",
				"      decide",
				"have hmod10 := hmod10All n hn",
				"have hsq : (m * m) % 10 = 1 := by omega",
				"rw [Nat.mul_mod] at hsq",
				"have hcases : m % 10 = 0 ∨ m % 10 = 1 ∨ m % 10 = 2 ∨ m % 10 = 3 ∨ m % 10 = 4 ∨ m % 10 = 5 ∨ m % 10 = 6 ∨ m % 10 = 7 ∨ m % 10 = 8 ∨ m % 10 = 9 := by omega",
				"rcases hcases with h | h | h | h | h | h | h | h | h | h",
				"· rw [h] at hsq; omega",
				"· exact Or.inl h",
				"· rw [h] at hsq; omega",
				"· rw [h] at hsq; omega",
				"· rw [h] at hsq; omega",
				"· rw [h] at hsq; omega",
				"· rw [h] at hsq; omega",
				"· rw [h] at hsq; omega",
				"· rw [h] at hsq; omega",
				"· exact Or.inr h",
			}, "\n"),
			Description: "For all n >= 5, any solution n! + 1 = m^2 forces m = 1 or 9 (mod 10), ruling out 8 of 10 last digits",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	var maxCertifiedN uint64
	for r := 1; r <= round; r++ {
		lo, hi := ofxBrocardRangeForRound(r)
		maxCertifiedN = hi
		sg := ofxBuildBrocardBoundedSubGoal(round, lo, hi)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:             "brocard_false_no_solutions_at_all",
			Kind:             "false_probe",
			Round:            1,
			Statement:        ofxFactPrefix + "∀ n m : Nat, 1 ≤ n → fact n + 1 ≠ m * m",
			RefutationTactic: "intro h\nexact h 4 5 (by omega) (by decide)",
			ExpectRefuted:    true,
			Description:      "False conjecture: n! + 1 = m^2 has no positive solutions (refuted at (4, 5))",
		},
		{
			Name:             "brocard_false_no_solutions_ge5",
			Kind:             "false_probe",
			Round:            2,
			Statement:        ofxFactPrefix + "∀ n m : Nat, 5 ≤ n → fact n + 1 ≠ m * m",
			RefutationTactic: "intro h\nexact h 5 11 (by omega) (by decide)",
			ExpectRefuted:    true,
			Description:      "False conjecture: n! + 1 = m^2 has no solutions with n >= 5 (refuted at (5, 11))",
		},
		{
			Name:             "brocard_false_no_solutions_ge6",
			Kind:             "false_probe",
			Round:            3,
			Statement:        ofxFactPrefix + "∀ n m : Nat, 6 ≤ n → fact n + 1 ≠ m * m",
			RefutationTactic: "intro h\nexact h 7 71 (by omega) (by decide)",
			ExpectRefuted:    true,
			Description:      "False conjecture: n! + 1 = m^2 has no solutions with n >= 6 (refuted at (7, 71))",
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
			Modulus:     10,
			Residue:     1,
			MaxSteps:    int(maxCertifiedN),
			Description: fmt.Sprintf("Unbounded factorial equations n! + 1 = m^2 for n > %d remain open (for n >= 5, only m = 1 or 9 mod 10 are admissible)", maxCertifiedN),
		},
	}
	return subGoals, obstructions
}
