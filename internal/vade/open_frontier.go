package vade

import (
	"fmt"
	"math"
	"strings"
)

// OpenProblem describes a genuine, unsolved open mathematical problem formalized
// in pure core Lean 4.37.1 (zero Mathlib, zero sorry, strictly standard axioms).
type OpenProblem struct {
	ID          string `json:"id"`   // e.g. "collatz", "goldbach", "legendre"
	Name        string `json:"name"` // valid Lean theorem ident, e.g. "open_collatz_3n_plus_1"
	Title       string `json:"title"`
	Domain      string `json:"domain"`
	Statement   string `json:"statement"`    // pure core Lean 4.37.1 Prop passing ValidateLeanStatement
	KnownStatus string `json:"known_status"` // always "OPEN_UNSOLVED"
	Notes       string `json:"notes"`
}

// FrontierSubGoal is a kernel-verifiable stepping-stone theorem or false-probe
// sub-conjecture generated dynamically around an open problem.
type FrontierSubGoal struct {
	Name             string `json:"name"`
	Kind             string `json:"kind"` // "invariant", "congruence_descent", "bounded_check", "false_probe"
	Round            int    `json:"round"`
	Statement        string `json:"statement"`
	ProofBody        string `json:"proof_body,omitempty"`        // optional pure-core Lean 4 tactic body for symbolic stepping-stone proofs
	RefutationTactic string `json:"refutation_tactic,omitempty"` // optional pure-core Lean 4 tactic body for false_probe refutations
	ExpectRefuted    bool   `json:"expect_refuted,omitempty"`
	Modulus          uint64 `json:"modulus,omitempty"` // e.g. 2, 4, 16, 32 for congruence_descent
	Residue          uint64 `json:"residue,omitempty"` // residue r mod Modulus
	Steps            int    `json:"steps,omitempty"`   // stopping-time steps k where T^k(M*k+r) < M*k+r
	Description      string `json:"description"`
}

// FrontierObstruction records a residue class or unbounded regime that remains
// genuinely open after the current learning round.
type FrontierObstruction struct {
	Modulus     uint64 `json:"modulus"`
	Residue     uint64 `json:"residue"`
	MaxSteps    int    `json:"max_steps"`
	Description string `json:"description"`
}

const (
	ofCollatzIterPrefix = "let rec collatzIter : Nat → Nat → Nat\n  | 0, x => x\n  | k + 1, x => collatzIter k (if x % 2 = 0 then x / 2 else 3 * x + 1)\n"
	ofIsPrimePrefix     = "let isPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0\n"
)

// OpenFrontierRegistry returns all registered genuine unsolved open problems
// (Collatz, Goldbach, Legendre, Twin Primes, Odd Perfect Numbers, Brocard,
// Erdos-Straus, Beal, Bunyakovsky n^2+1, Sophie Germain Primes, Mersenne
// Primes, and Fermat Composites).
// Every problem carries KnownStatus == "OPEN_UNSOLVED".
func OpenFrontierRegistry() []OpenProblem {
	base := []OpenProblem{
		{
			ID:          "collatz",
			Name:        "open_collatz_3n_plus_1",
			Title:       "Collatz 3n+1 Conjecture",
			Domain:      "number_theory_dynamics",
			Statement:   ofCollatzIterPrefix + "∀ n : Nat, 1 ≤ n → ∃ k : Nat, collatzIter k n = 1",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1937 (Lothar Collatz). Terras (1976) proved almost all positive integers have finite stopping time via mod-2^m affine descent, but total termination remains unsolved.",
		},
		{
			ID:          "goldbach",
			Name:        "open_goldbach_even_ge4",
			Title:       "Strong Goldbach Conjecture",
			Domain:      "additive_number_theory",
			Statement:   ofIsPrimePrefix + "∀ n : Nat, 2 ≤ n → ∃ p q : Nat, isPrime p ∧ isPrime q ∧ p + q = 2 * n",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1742 (Christian Goldbach / Leonhard Euler). Verified computationally past 4*10^18, but no general proof is known.",
		},
		{
			ID:          "legendre",
			Name:        "open_legendre_prime_between_squares",
			Title:       "Legendre's Conjecture",
			Domain:      "analytic_number_theory",
			Statement:   ofIsPrimePrefix + "∀ n : Nat, 1 ≤ n → ∃ p : Nat, isPrime p ∧ n * n < p ∧ p < (n + 1) * (n + 1)",
			KnownStatus: "OPEN_UNSOLVED",
			Notes:       "Open since 1798 (Adrien-Marie Legendre); one of Landau's four problems on primes. Implied by strong prime-gap bounds but remains unsolved.",
		},
	}
	base = append(base, ofxExtraOpenProblems()...)
	base = append(base, of2ExtraOpenProblems()...)
	return append(base, of3ExtraOpenProblems()...)
}

// ResolveOpenProblem looks up an open problem by ID ("collatz", "goldbach",
// "legendre", "twin_primes", "odd_perfect", "brocard", "erdos_straus", "beal",
// "bunyakovsky_sq1", "sophie_germain", "mersenne_primes", "fermat_composites")
// or Lean Name.
func ResolveOpenProblem(id string) (OpenProblem, error) {
	needle := strings.TrimSpace(strings.ToLower(id))
	if needle == "" {
		return OpenProblem{}, fmt.Errorf("open problem id is empty")
	}
	for _, prob := range OpenFrontierRegistry() {
		if strings.ToLower(prob.ID) == needle || strings.ToLower(prob.Name) == needle {
			return prob, nil
		}
	}
	return OpenProblem{}, fmt.Errorf("unknown open problem %q (valid: collatz, goldbach, legendre, twin_primes, odd_perfect, brocard, erdos_straus, beal, bunyakovsky_sq1, sophie_germain, mersenne_primes, fermat_composites)", id)
}

// GenerateFrontierRoundSubGoals dynamically generates kernel-verifiable
// stepping-stone sub-goals and remaining open obstructions for a given open
// problem at learning round `round` (1-indexed) with modulus bit cap `maxModBits`.
// `alreadyLearned` and `alreadyRefuted` are sets of sub-goal Names already
// persisted in memory so later rounds deepen mathematically instead of repeating.
func GenerateFrontierRoundSubGoals(
	prob OpenProblem,
	round int,
	maxModBits int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	if round < 1 {
		round = 1
	}
	if maxModBits < 1 {
		maxModBits = 8
	}
	if maxModBits > 12 {
		maxModBits = 12
	}

	switch strings.ToLower(strings.TrimSpace(prob.ID)) {
	case "collatz":
		return ofGenerateCollatzRound(round, maxModBits, alreadyLearned, alreadyRefuted)
	case "goldbach":
		return ofGenerateGoldbachRound(round, alreadyLearned, alreadyRefuted)
	case "legendre":
		return ofGenerateLegendreRound(round, alreadyLearned, alreadyRefuted)
	case "twin_primes":
		return ofxGenerateTwinPrimesRound(round, alreadyLearned, alreadyRefuted)
	case "odd_perfect":
		return ofxGenerateOddPerfectRound(round, alreadyLearned, alreadyRefuted)
	case "brocard":
		return ofxGenerateBrocardRound(round, alreadyLearned, alreadyRefuted)
	case "erdos_straus":
		return of2GenerateErdosStrausRound(round, alreadyLearned, alreadyRefuted)
	case "beal":
		return of2GenerateBealRound(round, alreadyLearned, alreadyRefuted)
	case "bunyakovsky_sq1":
		return of2GenerateBunyakovskySq1Round(round, alreadyLearned, alreadyRefuted)
	case "sophie_germain":
		return of3GenerateSophieGermainRound(round, alreadyLearned, alreadyRefuted)
	case "mersenne_primes":
		return of3GenerateMersenneRound(round, alreadyLearned, alreadyRefuted)
	case "fermat_composites":
		return of3GenerateFermatRound(round, alreadyLearned, alreadyRefuted)
	default:
		return nil, nil
	}
}

// -----------------------------------------------------------------------------
// Collatz Symbolic Mod-2^m Terras Descent Engine
// -----------------------------------------------------------------------------

type ofAffineStep struct {
	CurA  uint64
	CurB  uint64
	NextA uint64
	NextB uint64
}

type ofTerrasDescentResult struct {
	Descends    bool
	RequireKGe1 bool
	Steps       int
	StepsToOdd  int
	Trace       []ofAffineStep
}

func ofFormatAffine(a, b uint64) string {
	if a == 0 {
		return fmt.Sprintf("%d", b)
	}
	if b == 0 {
		if a == 1 {
			return "k"
		}
		return fmt.Sprintf("%d * k", a)
	}
	if a == 1 {
		return fmt.Sprintf("k + %d", b)
	}
	return fmt.Sprintf("%d * k + %d", a, b)
}

// ofSimulateTerrasDescent symbolically simulates exact affine trajectories
// a*k + b starting from (2^m, r) under the Collatz map while a remains even.
func ofSimulateTerrasDescent(modulus, residue uint64) ofTerrasDescentResult {
	a := modulus
	b := residue
	var trace []ofAffineStep
	steps := 0

	for a%2 == 0 {
		var nextA, nextB uint64
		if b%2 == 0 {
			nextA = a / 2
			nextB = b / 2
		} else {
			nextA = 3 * a
			nextB = 3*b + 1
		}
		trace = append(trace, ofAffineStep{
			CurA:  a,
			CurB:  b,
			NextA: nextA,
			NextB: nextB,
		})
		a = nextA
		b = nextB
		steps++

		if a < modulus {
			if b < residue {
				return ofTerrasDescentResult{
					Descends:    true,
					RequireKGe1: false,
					Steps:       steps,
					StepsToOdd:  steps,
					Trace:       trace,
				}
			}
			if a+b < modulus+residue {
				return ofTerrasDescentResult{
					Descends:    true,
					RequireKGe1: true,
					Steps:       steps,
					StepsToOdd:  steps,
					Trace:       trace,
				}
			}
		}
	}

	return ofTerrasDescentResult{
		Descends:   false,
		StepsToOdd: steps,
		Trace:      trace,
	}
}

func ofBuildCollatzDescentSubGoal(name string, round int, modulus, residue uint64, res ofTerrasDescentResult) FrontierSubGoal {
	startExpr := ofFormatAffine(modulus, residue)
	var stmt string
	if res.RequireKGe1 {
		stmt = fmt.Sprintf("%s∀ k : Nat, 1 ≤ k → collatzIter %d (%s) < %s",
			ofCollatzIterPrefix, res.Steps, startExpr, startExpr)
	} else {
		stmt = fmt.Sprintf("%s∀ k : Nat, collatzIter %d (%s) < %s",
			ofCollatzIterPrefix, res.Steps, startExpr, startExpr)
	}

	var pb strings.Builder
	if res.RequireKGe1 {
		pb.WriteString("intro k hk\n")
	} else {
		pb.WriteString("intro k\n")
	}
	eq2 := fmt.Sprintf("%s__stmt.collatzIter.eq_2", name)
	eq1 := fmt.Sprintf("%s__stmt.collatzIter.eq_1", name)
	for _, st := range res.Trace {
		cur := ofFormatAffine(st.CurA, st.CurB)
		nxt := ofFormatAffine(st.NextA, st.NextB)
		fmt.Fprintf(&pb, "rw [%s, show (if (%s) %% 2 = 0 then (%s) / 2 else 3 * (%s) + 1) = %s by split <;> omega]\n",
			eq2, cur, cur, cur, nxt)
	}
	fmt.Fprintf(&pb, "rw [%s]\nomega", eq1)

	descScope := "all k >= 0"
	if res.RequireKGe1 {
		descScope = "all k >= 1"
	}
	return FrontierSubGoal{
		Name:        name,
		Kind:        "congruence_descent",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb.String(),
		Modulus:     modulus,
		Residue:     residue,
		Steps:       res.Steps,
		Description: fmt.Sprintf("Terras mod-%d descent: residue %d mod %d strictly drops after %d steps for %s", modulus, residue, modulus, res.Steps, descScope),
	}
}

func ofGenerateCollatzRound(
	round int,
	maxModBits int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	// 1. Structural invariants (introduced in Round 1, skipped once learned).
	invariants := []FrontierSubGoal{
		{
			Name:        "collatz_positivity",
			Kind:        "invariant",
			Round:       round,
			Statement:   "∀ n : Nat, 1 ≤ n → 1 ≤ (if n % 2 = 0 then n / 2 else 3 * n + 1)",
			ProofBody:   "intro n hn\nsplit <;> omega",
			Description: "Single Collatz step preserves positivity (n >= 1 implies T(n) >= 1)",
		},
		{
			Name:        "collatz_cycle_1_4_2",
			Kind:        "invariant",
			Round:       round,
			Statement:   ofCollatzIterPrefix + "collatzIter 3 1 = 1",
			ProofBody:   "decide",
			Description: "The 1 -> 4 -> 2 -> 1 cycle closes in 3 Collatz steps",
		},
		{
			Name:      "collatz_pow2_reaches_one",
			Kind:      "invariant",
			Round:     round,
			Statement: ofCollatzIterPrefix + "∀ e : Nat, collatzIter e (2 ^ e) = 1",
			ProofBody: strings.Join([]string{
				"intro e",
				"induction e with",
				"| zero => decide",
				"| succ k ih =>",
				"  rw [collatz_pow2_reaches_one__stmt.collatzIter.eq_2]",
				"  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k",
				"  have hstep : (if (2 ^ (k + 1)) % 2 = 0 then (2 ^ (k + 1)) / 2 else 3 * (2 ^ (k + 1)) + 1) = 2 ^ k := by",
				"    rw [hpow]; split <;> omega",
				"  rw [hstep]",
				"  exact ih",
			}, "\n"),
			Description: "Every power of two 2^e reaches 1 in exactly e Collatz steps",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	// 2. Terras mod-2^m symbolic affine descent discovery.
	// Round 1: m = 1..min(4, maxModBits)
	// Round 2: m = 1..min(6, maxModBits) (skipping alreadyLearned)
	// Round 3: m = 1..min(8, maxModBits) (skipping alreadyLearned)
	// Round r: m = 1..min(2*r+2, maxModBits)
	hiM := 2*round + 2
	if hiM > maxModBits {
		hiM = maxModBits
	}

	// Track covered residues at each modulus level m' < m so we only emit
	// primitive (non-redundant) congruence descent theorems.
	coveredAt := make(map[int]map[uint64]bool, hiM)
	for m := 1; m <= hiM; m++ {
		coveredAt[m] = make(map[uint64]bool)
		mod := uint64(1) << uint(m)
		for r := uint64(0); r < mod; r++ {
			alreadyCoveredBySmaller := false
			for pm := 1; pm < m; pm++ {
				pmod := uint64(1) << uint(pm)
				if coveredAt[pm][r%pmod] {
					alreadyCoveredBySmaller = true
					break
				}
			}
			if alreadyCoveredBySmaller {
				continue
			}

			res := ofSimulateTerrasDescent(mod, r)
			if res.Descends {
				coveredAt[m][r] = true
				name := fmt.Sprintf("collatz_terras_mod%d_r%d", mod, r)
				if !alreadyLearned[name] {
					subGoals = append(subGoals, ofBuildCollatzDescentSubGoal(name, round, mod, r, res))
				}
			}
		}
	}

	// 3. Record genuine remaining obstructions at M = 2^hiM.
	var obstructions []FrontierObstruction
	topMod := uint64(1) << uint(hiM)
	for r := uint64(0); r < topMod; r++ {
		covered := false
		for pm := 1; pm <= hiM; pm++ {
			pmod := uint64(1) << uint(pm)
			if coveredAt[pm][r%pmod] {
				covered = true
				break
			}
		}
		if covered {
			continue
		}
		res := ofSimulateTerrasDescent(topMod, r)
		obstructions = append(obstructions, FrontierObstruction{
			Modulus:     topMod,
			Residue:     r,
			MaxSteps:    res.StepsToOdd,
			Description: fmt.Sprintf("Residue %d (mod %d) has no strict Terras descent within %d deterministic steps before parity splits", r, topMod, res.StepsToOdd),
		})
	}

	// 4. False sub-conjecture probes to verify epistemic refutation learning.
	falseProbes := []FrontierSubGoal{
		{
			Name:             "collatz_false_drop_in_3_steps",
			Kind:             "false_probe",
			Round:            1,
			Statement:        ofCollatzIterPrefix + "∀ n : Nat, 2 ≤ n → collatzIter 3 n < n",
			RefutationTactic: "intro h\nhave h3 := h 3 (by decide)\ncontradiction",
			ExpectRefuted:    true,
			Description:      "False conjecture: every n >= 2 drops within 3 Collatz steps (refuted at n = 3 where T^3(3) = 5)",
		},
		{
			Name:             "collatz_false_odd_always_drops_in_5",
			Kind:             "false_probe",
			Round:            2,
			Statement:        ofCollatzIterPrefix + "∀ n : Nat, 1 ≤ n → n % 2 = 1 → collatzIter 5 n < n",
			RefutationTactic: "intro h\nhave h3 := h 3 (by decide) (by decide)\ncontradiction",
			ExpectRefuted:    true,
			Description:      "False conjecture: every odd n >= 1 drops within 5 Collatz steps (refuted at n = 3 where T^5(3) = 8)",
		},
		{
			Name:             "collatz_false_32k_plus_27_drops_in_8",
			Kind:             "false_probe",
			Round:            3,
			Statement:        ofCollatzIterPrefix + "∀ k : Nat, collatzIter 8 (32 * k + 27) < 32 * k + 27",
			RefutationTactic: "intro h\nhave h0 := h 0\ncontradiction",
			ExpectRefuted:    true,
			Description:      "False conjecture: obstruction class 27 mod 32 drops in 8 steps (refuted at k = 0, n = 27)",
		},
	}
	for _, fp := range falseProbes {
		if fp.Round <= round && !alreadyRefuted[fp.Name] {
			fp.Round = round
			subGoals = append(subGoals, fp)
		}
	}

	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// Prime Helpers (Pure Go Witness Computation + Pure-Core Lean 4 Certificates)
// -----------------------------------------------------------------------------

func ofIsPrimeNat(n uint64) bool {
	if n < 2 {
		return false
	}
	if n == 2 || n == 3 {
		return true
	}
	if n%2 == 0 || n%3 == 0 {
		return false
	}
	for d := uint64(5); d*d <= n; d += 6 {
		if n%d == 0 || n%(d+2) == 0 {
			return false
		}
	}
	return true
}

func ofPrimeSqrtBound(p uint64) uint64 {
	return uint64(math.Sqrt(float64(p))) + 1
}

// ofPrimeProofLines returns Lean 4 tactic lines that prove `isPrime p`
// (i.e. `2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0`) for a concrete
// prime p using only pure-core Lean 4 tactics (omega + bounded decide).
func ofPrimeProofLines(p uint64, indent string) string {
	bound := ofPrimeSqrtBound(p)
	return strings.Join([]string{
		indent + "refine ⟨by omega, fun d hd1 hd2 => ?_⟩",
		fmt.Sprintf("%shave hlt : d < %d := by", indent, bound),
		fmt.Sprintf("%s  cases Nat.lt_or_ge d %d with", indent, bound),
		indent + "  | inl h => exact h",
		indent + "  | inr h => have := Nat.mul_le_mul h h; omega",
		fmt.Sprintf("%shave hdec : ∀ x, x < %d → 2 ≤ x → %d %% x ≠ 0 := by decide", indent, bound, p),
		indent + "exact hdec d hlt hd1",
	}, "\n")
}

func ofGoldbachWitness(even uint64) (uint64, uint64, bool) {
	for p := uint64(2); p <= even/2; p++ {
		if ofIsPrimeNat(p) && ofIsPrimeNat(even-p) {
			return p, even - p, true
		}
	}
	return 0, 0, false
}

func ofLegendreWitness(n uint64) (uint64, bool) {
	lo := n*n + 1
	hi := (n+1)*(n+1) - 1
	for p := lo; p <= hi; p++ {
		if ofIsPrimeNat(p) {
			return p, true
		}
	}
	return 0, false
}

// -----------------------------------------------------------------------------
// Goldbach Stepping-Stone & False-Probe Generator
// -----------------------------------------------------------------------------

func ofBuildGoldbachBoundedSubGoal(round int, loN, hiN uint64) FrontierSubGoal {
	name := fmt.Sprintf("goldbach_bounded_%d_to_%d", 2*loN, 2*hiN)
	stmt := fmt.Sprintf("%s∀ n : Nat, %d ≤ n → n ≤ %d → ∃ p q : Nat, isPrime p ∧ isPrime q ∧ p + q = 2 * n",
		ofIsPrimePrefix, loN, hiN)

	var pb strings.Builder
	pb.WriteString("dsimp only\n")
	pb.WriteString("intro n hlo hhi\n")
	var disj, rfls []string
	for n := loN; n <= hiN; n++ {
		disj = append(disj, fmt.Sprintf("n = %d", n))
		rfls = append(rfls, "rfl")
	}
	fmt.Fprintf(&pb, "have hcases : %s := by omega\n", strings.Join(disj, " ∨ "))
	fmt.Fprintf(&pb, "rcases hcases with %s\n", strings.Join(rfls, " | "))
	for n := loN; n <= hiN; n++ {
		p, q, ok := ofGoldbachWitness(2 * n)
		if !ok {
			continue
		}
		fmt.Fprintf(&pb, "· refine ⟨%d, %d, ?_, ?_, by omega⟩\n", p, q)
		pb.WriteString("  · " + strings.TrimPrefix(ofPrimeProofLines(p, "    "), "    ") + "\n")
		pb.WriteString("  · " + strings.TrimPrefix(ofPrimeProofLines(q, "    "), "    ") + "\n")
	}

	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb.String(),
		Description: fmt.Sprintf("Certified Goldbach prime-pair decomposition for all even integers in [%d, %d]", 2*loN, 2*hiN),
	}
}

func ofGenerateGoldbachRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "goldbach_base_4",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∃ p q : Nat, isPrime p ∧ isPrime q ∧ p + q = 4",
			ProofBody: "refine ⟨2, 2, ?_, ?_, by omega⟩\n· " +
				strings.TrimPrefix(ofPrimeProofLines(2, "  "), "  ") + "\n· " +
				strings.TrimPrefix(ofPrimeProofLines(2, "  "), "  "),
			Description: "Base Goldbach witness: 4 = 2 + 2 with 2 prime",
		},
		{
			Name:      "goldbach_odd_prime_gt2",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p : Nat, isPrime p → 2 < p → p % 2 = 1",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p hp hgt",
				"by_cases h : p % 2 = 0",
				"· exfalso; exact hp.2 2 (by omega) (by omega) h",
				"· omega",
			}, "\n"),
			Description: "Every prime p > 2 is odd",
		},
		{
			Name:      "goldbach_odd_sum_needs_two",
			Kind:      "invariant",
			Round:     round,
			Statement: ofIsPrimePrefix + "∀ p q : Nat, isPrime p → isPrime q → (p + q) % 2 = 1 → p = 2 ∨ q = 2",
			ProofBody: strings.Join([]string{
				"dsimp only",
				"intro p q hp hq hodd",
				"by_cases hp2 : p = 2",
				"· exact Or.inl hp2",
				"· by_cases hq2 : q = 2",
				"  · exact Or.inr hq2",
				"  · exfalso",
				"    have hp_odd : p % 2 = 1 := by",
				"      by_cases h : p % 2 = 0",
				"      · exfalso; exact hp.2 2 (by omega) (by have := hp.1; omega) h",
				"      · omega",
				"    have hq_odd : q % 2 = 1 := by",
				"      by_cases h : q % 2 = 0",
				"      · exfalso; exact hq.2 2 (by omega) (by have := hq.1; omega) h",
				"      · omega",
				"    omega",
			}, "\n"),
			Description: "If the sum of two primes is odd, one of the primes must be 2",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	// Expanding bounded certified ranges: Round 1 => 4..20 (n=2..10), Round 2 => 22..40 (n=11..20), Round 3 => 42..60 (n=21..30).
	var maxCertifiedEven uint64
	for r := 1; r <= round; r++ {
		var loN, hiN uint64
		if r == 1 {
			loN, hiN = 2, 10
		} else {
			loN = uint64(10*(r-1) + 1)
			hiN = uint64(10 * r)
		}
		maxCertifiedEven = 2 * hiN
		sg := ofBuildGoldbachBoundedSubGoal(round, loN, hiN)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "goldbach_false_always_p_plus_3",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 3 ≤ n → ∃ p : Nat, isPrime p ∧ p + 3 = 2 * n",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"rcases h 6 (by omega) with ⟨p, hp, hsum⟩",
				"have hp9 : p = 9 := by omega",
				"subst hp9",
				"exact hp.2 3 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every even 2n >= 6 is p + 3 for prime p (refuted at n = 6, 12 = 9 + 3)",
		},
		{
			Name:      "goldbach_false_always_p_plus_5",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 4 ≤ n → ∃ p : Nat, isPrime p ∧ p + 5 = 2 * n",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"rcases h 7 (by omega) with ⟨p, hp, hsum⟩",
				"have hp9 : p = 9 := by omega",
				"subst hp9",
				"exact hp.2 3 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: every even 2n >= 8 is p + 5 for prime p (refuted at n = 7, 14 = 9 + 5)",
		},
		{
			Name:      "goldbach_false_unique_decomposition",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofIsPrimePrefix + "∀ n p1 q1 p2 q2 : Nat, 2 ≤ n → isPrime p1 → isPrime q1 → isPrime p2 → isPrime q2 → p1 + q1 = 2 * n → p2 + q2 = 2 * n → p1 ≤ q1 → p2 ≤ q2 → p1 = p2",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h3 : 2 ≤ 3 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 3 → 3 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(3, "  "), "  "),
				"have h5 : 2 ≤ 5 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 5 → 5 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(5, "  "), "  "),
				"have h7 : 2 ≤ 7 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 7 → 7 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(7, "  "), "  "),
				"have heq := h 5 3 7 5 5 (by omega) h3 h7 h5 h5 (by omega) (by omega) (by omega) (by omega)",
				"omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: Goldbach decomposition is unique up to order (refuted at 10 = 3 + 7 = 5 + 5)",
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
			Residue:     0,
			MaxSteps:    int(maxCertifiedEven),
			Description: fmt.Sprintf("Unbounded even integers 2n > %d remain open (finite Goldbach witnesses certified up to %d)", maxCertifiedEven, maxCertifiedEven),
		},
	}
	return subGoals, obstructions
}

// -----------------------------------------------------------------------------
// Legendre Stepping-Stone & False-Probe Generator
// -----------------------------------------------------------------------------

func ofBuildLegendreBoundedSubGoal(round int, loN, hiN uint64) FrontierSubGoal {
	name := fmt.Sprintf("legendre_bounded_%d_to_%d", loN, hiN)
	stmt := fmt.Sprintf("%s∀ n : Nat, %d ≤ n → n ≤ %d → ∃ p : Nat, isPrime p ∧ n * n < p ∧ p < (n + 1) * (n + 1)",
		ofIsPrimePrefix, loN, hiN)

	var pb strings.Builder
	pb.WriteString("dsimp only\n")
	pb.WriteString("intro n hlo hhi\n")
	var disj, rfls []string
	for n := loN; n <= hiN; n++ {
		disj = append(disj, fmt.Sprintf("n = %d", n))
		rfls = append(rfls, "rfl")
	}
	fmt.Fprintf(&pb, "have hcases : %s := by omega\n", strings.Join(disj, " ∨ "))
	fmt.Fprintf(&pb, "rcases hcases with %s\n", strings.Join(rfls, " | "))
	for n := loN; n <= hiN; n++ {
		p, ok := ofLegendreWitness(n)
		if !ok {
			continue
		}
		fmt.Fprintf(&pb, "· refine ⟨%d, ?_, by omega, by omega⟩\n", p)
		pb.WriteString(ofPrimeProofLines(p, "  ") + "\n")
	}

	return FrontierSubGoal{
		Name:        name,
		Kind:        "bounded_check",
		Round:       round,
		Statement:   stmt,
		ProofBody:   pb.String(),
		Description: fmt.Sprintf("Certified Legendre prime witnesses in (n^2, (n+1)^2) for all n in [%d, %d]", loN, hiN),
	}
}

func ofGenerateLegendreRound(
	round int,
	alreadyLearned map[string]bool,
	alreadyRefuted map[string]bool,
) ([]FrontierSubGoal, []FrontierObstruction) {
	var subGoals []FrontierSubGoal

	invariants := []FrontierSubGoal{
		{
			Name:      "legendre_square_gap_width",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, (n + 1) * (n + 1) - n * n = 2 * n + 1",
			ProofBody: strings.Join([]string{
				"intro n",
				"have h : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega",
				"omega",
			}, "\n"),
			Description: "Consecutive square gap identity: (n+1)^2 - n^2 = 2n + 1",
		},
		{
			Name:      "legendre_gap_contains_odd",
			Kind:      "invariant",
			Round:     round,
			Statement: "∀ n : Nat, 1 ≤ n → ∃ m : Nat, n * n < m ∧ m < (n + 1) * (n + 1) ∧ m % 2 = 1",
			ProofBody: strings.Join([]string{
				"intro n hn",
				"have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by simp [Nat.add_mul, Nat.mul_add]; omega",
				"by_cases h : (n * n) % 2 = 0",
				"· exact ⟨n * n + 1, by omega, by omega, by omega⟩",
				"· exact ⟨n * n + 2, by omega, by omega, by omega⟩",
			}, "\n"),
			Description: "Every square interval (n^2, (n+1)^2) for n >= 1 contains an odd integer",
		},
		{
			Name:        "legendre_base_n1",
			Kind:        "invariant",
			Round:       round,
			Statement:   ofIsPrimePrefix + "∃ p : Nat, isPrime p ∧ 1 * 1 < p ∧ p < (1 + 1) * (1 + 1)",
			ProofBody:   "refine ⟨2, ?_, by omega, by omega⟩\n" + ofPrimeProofLines(2, ""),
			Description: "Base Legendre witness at n = 1: prime 2 lies strictly between 1^2 and 2^2",
		},
	}
	for _, inv := range invariants {
		if !alreadyLearned[inv.Name] {
			subGoals = append(subGoals, inv)
		}
	}

	// Expanding bounded certified ranges: Round 1 => 1..8, Round 2 => 9..16, Round 3 => 17..24.
	var maxCertifiedN uint64
	for r := 1; r <= round; r++ {
		loN := uint64(8*(r-1) + 1)
		hiN := uint64(8 * r)
		maxCertifiedN = hiN
		sg := ofBuildLegendreBoundedSubGoal(round, loN, hiN)
		if !alreadyLearned[sg.Name] {
			subGoals = append(subGoals, sg)
		}
	}

	falseProbes := []FrontierSubGoal{
		{
			Name:      "legendre_false_n_sq_plus_1_prime",
			Kind:      "false_probe",
			Round:     1,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 1 ≤ n → isPrime (n * n + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h3 := h 3 (by omega)",
				"exact h3.2 2 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: n^2 + 1 is always prime (refuted at n = 3, 3^2 + 1 = 10)",
		},
		{
			Name:      "legendre_false_n_sq_plus_n_plus_1_prime",
			Kind:      "false_probe",
			Round:     2,
			Statement: ofIsPrimePrefix + "∀ n : Nat, 1 ≤ n → isPrime (n * n + n + 1)",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h4 := h 4 (by omega)",
				"exact h4.2 3 (by omega) (by omega) (by decide)",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: n^2 + n + 1 is always prime (refuted at n = 4, 21 = 3 * 7)",
		},
		{
			Name:      "legendre_false_unique_prime_in_gap",
			Kind:      "false_probe",
			Round:     3,
			Statement: ofIsPrimePrefix + "∀ n p q : Nat, 1 ≤ n → isPrime p → isPrime q → n * n < p → p < (n + 1) * (n + 1) → n * n < q → q < (n + 1) * (n + 1) → p = q",
			RefutationTactic: strings.Join([]string{
				"intro h",
				"have h2 : 2 ≤ 2 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 2 → 2 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(2, "  "), "  "),
				"have h3 : 2 ≤ 3 ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ 3 → 3 % d ≠ 0 := by",
				"  " + strings.TrimPrefix(ofPrimeProofLines(3, "  "), "  "),
				"have heq := h 1 2 3 (by omega) h2 h3 (by omega) (by omega) (by omega) (by omega)",
				"omega",
			}, "\n"),
			ExpectRefuted: true,
			Description:   "False conjecture: at most one prime lies in (n^2, (n+1)^2) (refuted at n = 1 with primes 2 and 3)",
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
			Description: fmt.Sprintf("Unbounded square intervals (n^2, (n+1)^2) for n > %d remain open (certified up to n = %d)", maxCertifiedN, maxCertifiedN),
		},
	}
	return subGoals, obstructions
}
