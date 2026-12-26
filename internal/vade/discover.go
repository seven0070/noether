package vade

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"strings"
	"time"
)

// LeanConjectureGenerator proposes novel candidate Lean 4 conjectures for a
// discovery round, conditioned on the currently verified lemma library and
// previously refuted statements so it builds upward without repeating dead ends.
type LeanConjectureGenerator interface {
	Generate(ctx context.Context, domain string, round int, existing []VerifiedLemma, refuted []string, count int) ([]LeanConjecture, error)
}

// DiscoveryConfig controls an autonomous Conjecture -> Refute -> Prove campaign.
type DiscoveryConfig struct {
	Domain             string      // "mixed" (default), "number_theory", "algebra", "int", "divisibility", "pell_diophantine", "prime_field", "extremal_graphs", "composed_theorems", etc.
	Rounds             int         // number of discovery rounds (default 3, max 20)
	CandidatesPerRound int         // target candidate conjectures per round (default 4, max 20)
	MaxAttempts        int         // max proof attempts per conjecture (default 4)
	StopOnNoProgress   bool        // stop early if a round yields 0 new proved theorems
	Batch              BatchConfig // underlying parallel verifier/prover config
}

// DiscoveryRoundReport summarizes one autonomous Conjecture -> Refute -> Prove round.
type DiscoveryRoundReport struct {
	Round               int                `json:"round"`
	Generated           int                `json:"generated"`
	SkippedDuplicates   int                `json:"skipped_duplicates"`
	Attempted           int                `json:"attempted"`
	Proved              int                `json:"proved"`
	Refuted             int                `json:"refuted"`
	Unknown             int                `json:"unknown"`
	ZeroCallRefutations int                `json:"zero_call_refutations"`
	LibrarySizeAfter    int                `json:"library_size_after"`
	NewLemmas           []string           `json:"new_lemmas,omitempty"`
	ElapsedMs           int64              `json:"elapsed_ms"`
	Outcomes            []LeanProofOutcome `json:"outcomes"`
}

// DiscoveryReport summarizes a complete Stair 13 autonomous discovery campaign.
type DiscoveryReport struct {
	Domain              string                 `json:"domain"`
	RoundsRequested     int                    `json:"rounds_requested"`
	RoundsCompleted     int                    `json:"rounds_completed"`
	TotalGenerated      int                    `json:"total_generated"`
	TotalSkipped        int                    `json:"total_skipped"`
	TotalProved         int                    `json:"total_proved"`
	TotalRefuted        int                    `json:"total_refuted"`
	TotalUnknown        int                    `json:"total_unknown"`
	ZeroCallRefutations int                    `json:"zero_call_refutations"`
	TotalAbsorbedLemmas int                    `json:"total_absorbed_lemmas,omitempty"`
	TotalBlockedRepeats int                    `json:"total_blocked_repeats,omitempty"`
	StoppedEarly        bool                   `json:"stopped_early,omitempty"`
	StopReason          string                 `json:"stop_reason,omitempty"`
	LibrarySizeBefore   int                    `json:"library_size_before"`
	LibrarySizeAfter    int                    `json:"library_size_after"`
	NewTheorems         []string               `json:"new_theorems"`
	ElapsedMs           int64                  `json:"elapsed_ms"`
	Escalation          *EscalationStats       `json:"escalation,omitempty"`
	Rounds              []DiscoveryRoundReport `json:"rounds"`
}

// normalizeStatementKey canonicalizes whitespace in a Lean proposition so
// identical statements with cosmetic spacing differences are deduplicated.
func normalizeStatementKey(stmt string) string {
	return strings.Join(strings.Fields(strings.TrimSpace(stmt)), " ")
}

// OfflineConjectureGenerator is a deterministic zero-API-key generator that
// emits a multi-round stream of pure core Lean 4 conjectures across classic
// and cross-domain research templates (including intentional false traps to
// exercise Counterexample-First refutation) filtered by domain and novelty
// against existing/refuted statements.
type OfflineConjectureGenerator struct{}

var offlineDiscoveryCatalog = []LeanConjecture{
	// Round 1 candidates: basic modular arithmetic + 1 false trap
	{Name: "disc_mul2_add_mul2_even", Statement: "∀ a b : Nat, (2 * a + 2 * b) % 2 = 0", Domain: "number_theory"},
	{Name: "disc_succ_add_comm", Statement: "∀ a b : Nat, (a + 1) + b = (b + 1) + a", Domain: "algebra"},
	{Name: "disc_trap_sq_eq_double", Statement: "∀ n : Nat, n * n = 2 * n", Domain: "number_theory"},
	{Name: "disc_triple_mod3", Statement: "∀ n : Nat, (3 * n) % 3 = 0", Domain: "number_theory"},
	// Round 2 candidates: deeper identities, conjunction decomposition + 1 false trap
	{Name: "disc_double_add_bound", Statement: "∀ a b : Nat, a + b ≤ 2 * a + 2 * b", Domain: "algebra"},
	{Name: "disc_even_and_triple_mod", Statement: "∀ n : Nat, (2 * n) % 2 = 0 ∧ (3 * n) % 3 = 0", Domain: "number_theory"},
	{Name: "disc_trap_sum_lt_prod", Statement: "∀ a b : Nat, a + b < a * b", Domain: "algebra"},
	{Name: "disc_sub_add_cancel_ge", Statement: "∀ a b : Nat, b ≤ a → (a - b) + b = a", Domain: "algebra"},
	// Round 3 candidates: multi-variable bounds + prelude-assisted + 1 false trap
	{Name: "disc_quad_ge_cross", Statement: "∀ a b : Nat, 2 * a * b ≤ a * a + b * b", Domain: "algebra"},
	{Name: "disc_mod4_even_sq", Statement: "∀ n : Nat, (2 * n) * (2 * n) % 4 = 0", Domain: "number_theory"},
	{Name: "disc_trap_odd_div2", Statement: "∀ n : Nat, (2 * n + 1) % 2 = 0", Domain: "number_theory"},
	{Name: "disc_three_sum_assoc", Statement: "∀ a b c : Nat, (a + b) + c = a + (b + c)", Domain: "algebra"},
	// Stair 14 candidates: signed Int & divisibility/GCD + 1 false Int trap
	{Name: "disc_int_neg_add_cancel", Statement: "∀ a : Int, a + (-a) = 0", Domain: "int"},
	{Name: "disc_int_trap_nonneg", Statement: "∀ a : Int, 0 ≤ a", Domain: "int"},
	{Name: "disc_int_sq_nonneg_alias", Statement: "∀ a : Int, 0 ≤ a * a", Domain: "int"},
	{Name: "disc_div_self", Statement: "∀ a : Nat, a ∣ a", Domain: "divisibility"},
}

type pellUnitSeed struct {
	d, u, v int
}

func formatLinearTerm(coeff int, sym string) string {
	if coeff == 1 {
		return sym
	}
	return fmt.Sprintf("%d * %s", coeff, sym)
}

// offlinePellDiophantineTemplates generates novel Pell norm-invariance,
// negative-Pell modular obstruction, squarefree/ternary descent, and trap
// conjectures in domain "pell_diophantine".
func offlinePellDiophantineTemplates() []LeanConjecture {
	units := []pellUnitSeed{
		{d: 3, u: 2, v: 1},
		{d: 5, u: 9, v: 4},
		{d: 6, u: 5, v: 2},
		{d: 7, u: 8, v: 3},
	}
	out := make([]LeanConjecture, 0, len(units)+5)
	for _, p := range units {
		stmt := fmt.Sprintf(
			"∀ x y : Int, x ^ 2 - %d * y ^ 2 = 1 → (%s + %s) ^ 2 - %d * (%s + %s) ^ 2 = 1",
			p.d,
			formatLinearTerm(p.u, "x"),
			formatLinearTerm(p.d*p.v, "y"),
			p.d,
			formatLinearTerm(p.v, "x"),
			formatLinearTerm(p.u, "y"),
		)
		out = append(out, LeanConjecture{
			Name:      fmt.Sprintf("disc_pell_step_d%d", p.d),
			Statement: stmt,
			Domain:    "pell_diophantine",
		})
	}
	for _, d := range []int{7, 11} {
		out = append(out, LeanConjecture{
			Name:      fmt.Sprintf("disc_pell_neg_obs_d%d", d),
			Statement: fmt.Sprintf("∀ x y : Int, x ^ 2 - %d * y ^ 2 ≠ -1", d),
			Domain:    "pell_diophantine",
		})
	}
	out = append(out,
		LeanConjecture{
			Name:      "disc_pell_descent_sqrt10",
			Statement: "∀ a b : Nat, a ^ 2 = 10 * b ^ 2 → a = 0 ∧ b = 0",
			Domain:    "pell_diophantine",
		},
		LeanConjecture{
			Name:      "disc_pell_descent_ternary7",
			Statement: "∀ a b c : Nat, a ^ 2 + b ^ 2 = 7 * c ^ 2 → a = 0 ∧ b = 0 ∧ c = 0",
			Domain:    "pell_diophantine",
		},
		LeanConjecture{
			Name:      "disc_pell_trap_d3_bad_step",
			Statement: "∀ x y : Int, x ^ 2 - 3 * y ^ 2 = 1 → (2 * x + y) ^ 2 - 3 * (x + y) ^ 2 = 1",
			Domain:    "pell_diophantine",
		},
	)
	return out
}

// offlinePrimeFieldTemplates generates novel universal prime-field, residue
// infinitude, Bézout, Wilson, sum-of-two-squares descent, and trap conjectures
// in domain "prime_field".
func offlinePrimeFieldTemplates() []LeanConjecture {
	return []LeanConjecture{
		{
			Name:      "disc_pf_prime_binom_dvd",
			Statement: "∀ p k : Nat, NoetherPrime p → 1 ≤ k → k < p → p ∣ noetherChoose p k",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_freshman_dream",
			Statement: "∀ p a b : Nat, NoetherPrime p → ((a + b) ^ p) % p = (a ^ p + b ^ p) % p",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_wilson_dvd",
			Statement: "∀ p : Nat, NoetherPrime p → p ∣ noetherFact (p - 1) + 1",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_inf_primes_mod6_eq5",
			Statement: "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 6 = 5",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_inf_primes_mod3_eq2",
			Statement: "∀ n : Nat, ∃ p : Nat, n < p ∧ NoetherPrime p ∧ p % 3 = 2",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_quartic_diff_dvd240",
			Statement: "∀ p q : Nat, NoetherPrime p → NoetherPrime q → 7 ≤ p → 7 ≤ q → (240 : Int) ∣ ((p : Int) ^ 4 - (q : Int) ^ 4)",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_coprime_bezout",
			Statement: "∀ a b : Nat, Nat.gcd a b = 1 → ∃ x y : Int, (1 : Int) = x * (a : Int) + y * (b : Int)",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_two_sq_p2_dvd",
			Statement: "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ^ 2 ∣ a ^ 2 + b ^ 2",
			Domain:    "prime_field",
		},
		{
			Name:      "disc_pf_trap_wilson_composite",
			Statement: "∀ p : Nat, 2 ≤ p → (noetherFact (p - 1) + 1) % p = 0",
			Domain:    "prime_field",
		},
	}
}

// offlineExtremalGraphTemplates generates novel extremal graph theory, degree
// averaging, Ramsey, and cross-engine graph conjectures in domain
// "extremal_graphs".
func offlineExtremalGraphTemplates() []LeanConjecture {
	return []LeanConjecture{
		{
			Name:      "disc_graph_tri_free_edge_deg_sum",
			Statement: "∀ (adj : Nat → Nat → Bool) (n u v : Nat), (∀ a b : Nat, adj a b = adj b a) → (∀ a : Nat, adj a a = false) → (∀ a b c : Nat, a < n → b < n → c < n → adj a b = true → adj b c = true → adj a c = false) → u < n → v < n → adj u v = true → noetherDeg adj n u + noetherDeg adj n v ≤ n",
			Domain:    "extremal_graphs",
		},
		{
			Name:      "disc_graph_irrefl_deg_lt_n",
			Statement: "∀ (adj : Nat → Nat → Bool) (n u : Nat), (∀ a : Nat, adj a a = false) → u < n → noetherDeg adj n u + 1 ≤ n",
			Domain:    "extremal_graphs",
		},
		{
			Name:      "disc_graph_min_deg_le_avg",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), 0 < n → ∃ u : Nat, u < n ∧ n * noetherDeg adj n u ≤ noetherDegSum adj n",
			Domain:    "extremal_graphs",
		},
		{
			Name:      "disc_graph_ramsey_r33_n7",
			Statement: "∀ (adj : Nat → Nat → Bool), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → ∃ u v w : Nat, u < 7 ∧ v < 7 ∧ w < 7 ∧ u < v ∧ v < w ∧ ((adj u v = true ∧ adj v w = true ∧ adj u w = true) ∨ (adj u v = false ∧ adj v w = false ∧ adj u w = false))",
			Domain:    "extremal_graphs",
		},
		{
			Name:      "disc_graph_turan_k4_and_max_deg",
			Statement: "∀ (adj : Nat → Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u : Nat, adj u u = false) → (∀ a b c d : Nat, a < n → b < n → c < n → d < n → adj a b = true → adj a c = true → adj a d = true → adj b c = true → adj b d = true → adj c d = false) → 0 < n → 3 * noetherDegSum adj n ≤ 2 * n * n ∧ (∃ u : Nat, u < n ∧ noetherDegSum adj n ≤ n * noetherDeg adj n u)",
			Domain:    "extremal_graphs",
		},
		{
			Name:      "disc_graph_bipartite_and_min_deg",
			Statement: "∀ (adj : Nat → Nat → Bool) (col : Nat → Bool) (n : Nat), (∀ u v : Nat, adj u v = adj v u) → (∀ u v : Nat, u < n → v < n → adj u v = true → col u ≠ col v) → 0 < n → 2 * noetherDegSum adj n ≤ n * n ∧ (∃ u : Nat, u < n ∧ n * noetherDeg adj n u ≤ noetherDegSum adj n)",
			Domain:    "extremal_graphs",
		},
	}
}

// offlineComposedTheoremTemplates generates novel multi-step cross-engine
// theorems across all Stage-2 composition combinators (plus a subtle false
// trap) in domain "composed_theorems".
func offlineComposedTheoremTemplates() []LeanConjecture {
	return []LeanConjecture{
		{
			Name:      "disc_comp_pell_d3_and_prime240",
			Statement: "∀ (x y : Int) (p : Nat), x ^ 2 - 3 * y ^ 2 = 1 → NoetherPrime p → 7 ≤ p → (2 * x + 3 * y) ^ 2 - 3 * (x + 2 * y) ^ 2 = 1 ∧ (p ^ 4) % 240 = 1",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_wilson_and_fact_exp",
			Statement: "∀ p n : Nat, NoetherPrime p → 7 ≤ n → (noetherFact (p - 1) + 1) % p = 0 ∧ 3 ^ n < noetherFact n",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_desc_sqrt10_poly_zero",
			Statement: "∀ a b : Nat, a ^ 2 = 10 * b ^ 2 → a ^ 3 + 2 * a * b + b ^ 3 = 0",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_desc_ternary7_quad_zero",
			Statement: "∀ a b c : Nat, a ^ 2 + b ^ 2 = 7 * c ^ 2 → 2 * a ^ 2 + b * c + 3 * c ^ 2 = 0",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_lift_two_sq_quad_form",
			Statement: "∀ p a b : Nat, NoetherPrime p → p % 4 = 3 → p ∣ a ^ 2 + b ^ 2 → p ^ 2 ∣ 3 * a ^ 2 + 2 * a * b + 5 * b ^ 2",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_lift_fermat_poly_cubic",
			Statement: "∀ p a : Nat, NoetherPrime p → p ∣ (a ^ p - a) * (a ^ 3 + a + 1)",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_sum_weighted_plus_5row",
			Statement: "∀ n : Nat, 2 * noetherSum (fun k => k * noetherChoose n k) (n + 1) + 5 * noetherSum (fun k => noetherChoose n k) (n + 1) = (n + 5) * 2 ^ n",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_bridge_fib_gcd_3m_2n",
			Statement: "∀ m n : Nat, Nat.gcd (noetherFib m) (noetherFib n) ∣ noetherFib (3 * m + 2 * n)",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_bridge_pow3_sum_div",
			Statement: "∀ a b c : Nat, (3 ^ a - 1) ∣ (3 ^ (a * b) - 1) + (3 ^ (a * c) - 1)",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_trans_amgm5_pow3_fact",
			Statement: "∀ a b c d e n : Nat, 7 ≤ n → 5 * a * b * c * d * e + 3 ^ n < a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 + e ^ 5 + noetherFact n",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_trans_weighted_cubic_sq_pow2",
			Statement: "∀ a b n : Nat, 5 ≤ n → 3 * a * a * b + n * n < 2 * a ^ 3 + b ^ 3 + 2 ^ n",
			Domain:    "composed_theorems",
		},
		{
			Name:      "disc_comp_trap_weighted_cubic_from4",
			Statement: "∀ a b n : Nat, 4 ≤ n → 3 * a * a * b + n * n < 2 * a ^ 3 + b ^ 3 + 2 ^ n",
			Domain:    "composed_theorems",
		},
	}
}

// offlineDiscoveryTemplates returns the ordered offline autonomous discovery
// stream: legacy catalog entries first (preserving existing mixed/domain
// behavior), followed by interleaved cross-domain research templates across
// pell_diophantine, prime_field, extremal_graphs, and composed_theorems.
func offlineDiscoveryTemplates() []LeanConjecture {
	groups := [][]LeanConjecture{
		offlinePellDiophantineTemplates(),
		offlinePrimeFieldTemplates(),
		offlineExtremalGraphTemplates(),
		offlineComposedTheoremTemplates(),
	}
	extraLen := 0
	maxGroup := 0
	for _, g := range groups {
		extraLen += len(g)
		if len(g) > maxGroup {
			maxGroup = len(g)
		}
	}
	out := make([]LeanConjecture, 0, len(offlineDiscoveryCatalog)+extraLen)
	out = append(out, offlineDiscoveryCatalog...)
	for i := 0; i < maxGroup; i++ {
		for _, g := range groups {
			if i < len(g) {
				out = append(out, g[i])
			}
		}
	}
	return out
}

// Generate returns up to count novel conjectures from the offline catalog and
// cross-domain research templates.
func (OfflineConjectureGenerator) Generate(ctx context.Context, domain string, _ int, existing []VerifiedLemma, refuted []string, count int) ([]LeanConjecture, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if count <= 0 {
		count = 4
	}
	dom := strings.ToLower(strings.TrimSpace(domain))
	if dom == "" || dom == "all" {
		dom = "mixed"
	}

	knownNames := make(map[string]struct{}, len(existing))
	knownStmts := make(map[string]struct{}, len(existing)+len(refuted))
	for _, l := range existing {
		knownNames[l.Name] = struct{}{}
		knownStmts[normalizeStatementKey(l.Statement)] = struct{}{}
	}
	for _, r := range refuted {
		knownStmts[normalizeStatementKey(r)] = struct{}{}
	}

	out := make([]LeanConjecture, 0, count)
	for _, cand := range offlineDiscoveryTemplates() {
		if dom != "mixed" && cand.Domain != dom {
			continue
		}
		if _, dupName := knownNames[cand.Name]; dupName {
			continue
		}
		if _, dupStmt := knownStmts[normalizeStatementKey(cand.Statement)]; dupStmt {
			continue
		}
		out = append(out, cand)
		if len(out) >= count {
			break
		}
	}
	return out, nil
}

// HTTPChatConjectureGenerator queries an OpenAI-compatible chat completions API
// to invent novel, non-trivial Lean 4 conjectures conditioned on the current
// verified lemma library and previously refuted statements.
type HTTPChatConjectureGenerator struct {
	BaseURL string
	Model   string
	APIKey  string
	Timeout time.Duration
}

// Generate asks the LLM for count novel Lean 4 conjectures (Nat, Int, or
// divisibility/GCD) as a JSON array and strictly validates identifiers and
// propositions before returning them.
func (g *HTTPChatConjectureGenerator) Generate(ctx context.Context, domain string, round int, existing []VerifiedLemma, refuted []string, count int) ([]LeanConjecture, error) {
	if strings.TrimSpace(g.BaseURL) == "" {
		return nil, errors.New("HTTPChatConjectureGenerator: BaseURL is required")
	}
	if count <= 0 {
		count = 4
	}
	if count > 20 {
		count = 20
	}
	timeout := g.Timeout
	if timeout <= 0 {
		timeout = 45 * time.Second
	}
	dom := strings.TrimSpace(domain)
	if dom == "" {
		dom = "mixed"
	}

	var prompt strings.Builder
	fmt.Fprintf(&prompt, "Discovery Round %d (target domain: %s).\n", round, dom)
	fmt.Fprintf(&prompt, "Invent %d NOVEL, non-trivial, self-contained Lean 4 theorems (zero Mathlib, core Lean 4 only) that build on or go beyond the existing library.\n", count)
	prompt.WriteString("Output ONLY a JSON array of objects: [{\"name\": \"valid_ident\", \"statement\": \"single_line_prop\", \"domain\": \"number_theory|algebra|int|divisibility|primes|sums|combinatorics|recurrences|graph_theory|pell_diophantine|prime_field|extremal_graphs|composed_theorems\"}].\n")
	prompt.WriteString("Strict rules:\n")
	prompt.WriteString("- Use ONLY core Lean 4 types and Noether core definitions: Nat, Int, Bool, divisibility (∣), Nat.gcd, NoetherPrime, noetherFact, noetherSum, noetherFib, noetherChoose, noetherDeg, noetherDegSum, ∀, ∃, +, -, *, /, %, ^, ≤, <, =, ≠, ∧, ∨, →. Do NOT use Real, Rat, Mathlib, Finset, or undefined symbols.\n")
	if dom == "int" {
		prompt.WriteString("- Focus specifically on signed Int theorems (negative numbers allowed, e.g., signed inequalities, squares, modular arithmetic, algebraic identities over Int).\n")
	} else if dom == "divisibility" {
		prompt.WriteString("- Focus specifically on divisibility (∣) and Nat.gcd theorems over Nat.\n")
	} else if dom == "primes" {
		prompt.WriteString("- Focus specifically on NoetherPrime and noetherFact theorems (e.g., prime properties, primality of small numbers, composite obstructions, prime divisors).\n")
	} else if dom == "sums" {
		prompt.WriteString("- Focus specifically on finite sum identities using `noetherSum (fun k => ...) n` (e.g., sums of squares, cubes, powers of 2, arithmetic/geometric progressions).\n")
	} else if dom == "combinatorics" {
		prompt.WriteString("- Focus specifically on binomial coefficients `noetherChoose n k` (e.g., Pascal identities, hockey-stick identities, binomial bounds, symmetry).\n")
	} else if dom == "recurrences" {
		prompt.WriteString("- Focus specifically on Fibonacci numbers `noetherFib n` (e.g., sum identities, divisibility/parity patterns, Cassini-style identities, monotonicity/bounds).\n")
	} else if dom == "graph_theory" {
		prompt.WriteString("- Focus specifically on finite simple graphs over `adj : Nat → Nat → Bool` using `noetherDeg adj n u` and `noetherDegSum adj n` (e.g., degree bounds, handshaking parity, complete/empty/regular graphs, double counting).\n")
	} else if dom == "pell_diophantine" {
		prompt.WriteString("- Focus specifically on Pell equations, multiplicative quadratic norms over Int, modular Diophantine obstructions, and infinite descent on quadratic forms.\n")
	} else if dom == "prime_field" {
		prompt.WriteString("- Focus specifically on universal prime-field theorems over NoetherPrime (Fermat's Little Theorem, Wilson's Theorem, Freshman's dream, Bézout's identity, primes in residue classes, sum-of-two-squares descent).\n")
	} else if dom == "extremal_graphs" {
		prompt.WriteString("- Focus specifically on extremal graph theory over `adj : Nat → Nat → Bool` (Turán K_r-free edge bounds, triangle-free edge-degree sums, bipartite caps, min/max degree averaging, finite Ramsey bounds).\n")
	} else if dom == "composed_theorems" {
		prompt.WriteString("- Focus specifically on multi-step cross-domain theorems combining two or more mathematical mechanisms (conjunctions, zero-forcing descent consequences, prime divisibility lifting, binomial/Fibonacci sum chaining, Fibonacci/Mersenne bridges, additive inequality chains).\n")
	}
	prompt.WriteString("- Names must be unique ASCII identifiers matching ^[A-Za-z_][A-Za-z0-9_]*$ (prefix with disc_r<round>_).\n")
	prompt.WriteString("- Every statement must be a single line, mathematically interesting, and NOT duplicate any existing or refuted statement.\n\n")

	if len(existing) > 0 {
		prompt.WriteString("Existing verified library (do NOT repeat these):\n")
		limit := len(existing)
		if limit > 32 {
			existing = existing[len(existing)-32:]
		}
		for _, l := range existing {
			fmt.Fprintf(&prompt, "- %s : %s\n", l.Name, l.Statement)
		}
		prompt.WriteByte('\n')
	}
	if len(refuted) > 0 {
		prompt.WriteString("Already refuted false conjectures (do NOT repeat these):\n")
		if len(refuted) > 20 {
			refuted = refuted[len(refuted)-20:]
		}
		for _, r := range refuted {
			fmt.Fprintf(&prompt, "- %s\n", r)
		}
		prompt.WriteByte('\n')
	}

	reqBody := chatCompletionRequest{
		Model:       g.Model,
		Temperature: 0.4,
		Messages: []chatMessage{
			{Role: "system", Content: "You are a creative formal mathematician inventing novel, true, non-trivial Lean 4 Nat conjectures. Output ONLY valid JSON."},
			{Role: "user", Content: prompt.String()},
		},
	}
	payload, err := json.Marshal(reqBody)
	if err != nil {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator marshal: %w", err)
	}

	endpoint := strings.TrimRight(g.BaseURL, "/")
	if !strings.HasSuffix(endpoint, "/chat/completions") {
		endpoint += "/chat/completions"
	}

	reqCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	req, err := http.NewRequestWithContext(reqCtx, http.MethodPost, endpoint, bytes.NewReader(payload))
	if err != nil {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator request: %w", err)
	}
	req.Header.Set("Content-Type", "application/json")
	if g.APIKey != "" {
		req.Header.Set("Authorization", "Bearer "+g.APIKey)
	}

	client := &http.Client{Timeout: timeout}
	resp, err := client.Do(req)
	if err != nil {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator do: %w", err)
	}
	defer resp.Body.Close()

	respBytes, err := io.ReadAll(io.LimitReader(resp.Body, 2*1024*1024))
	if err != nil {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator read: %w", err)
	}
	if resp.StatusCode < 200 || resp.StatusCode >= 300 {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator HTTP %d: %s", resp.StatusCode, strings.TrimSpace(string(respBytes)))
	}

	var parsed chatCompletionResponse
	if err := json.Unmarshal(respBytes, &parsed); err != nil {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator decode: %w", err)
	}
	if parsed.Error != nil && parsed.Error.Message != "" {
		return nil, fmt.Errorf("HTTPChatConjectureGenerator API error: %s", parsed.Error.Message)
	}
	if len(parsed.Choices) == 0 {
		return nil, errors.New("HTTPChatConjectureGenerator: empty choices")
	}

	return parseGeneratedConjectures(parsed.Choices[0].Message.Content, dom, count)
}

func parseGeneratedConjectures(raw, defaultDomain string, maxCount int) ([]LeanConjecture, error) {
	cleaned := strings.TrimSpace(raw)
	if start := strings.Index(cleaned, "["); start >= 0 {
		if end := strings.LastIndex(cleaned, "]"); end > start {
			cleaned = cleaned[start : end+1]
		}
	}
	var items []struct {
		Name      string `json:"name"`
		Statement string `json:"statement"`
		Domain    string `json:"domain"`
	}
	if err := json.Unmarshal([]byte(cleaned), &items); err != nil {
		return nil, fmt.Errorf("parse generated conjectures JSON: %w", err)
	}
	out := make([]LeanConjecture, 0, len(items))
	for _, it := range items {
		name := strings.TrimSpace(it.Name)
		stmt := strings.TrimSpace(it.Statement)
		dom := strings.TrimSpace(it.Domain)
		if dom == "" {
			dom = defaultDomain
		}
		if err := ValidateLeanQualifiedIdent(name); err != nil || strings.Contains(name, ".") {
			continue
		}
		if err := ValidateLeanStatement(stmt); err != nil {
			continue
		}
		out = append(out, LeanConjecture{
			Name:      name,
			Statement: stmt,
			Domain:    dom,
		})
		if len(out) >= maxCount {
			break
		}
	}
	return out, nil
}

// RunDiscoveryLoop executes Stair 13: an autonomous multi-round
// Conjecture -> Refute -> Prove loop. Each round invents novel conjectures,
// filters duplicates, runs Counterexample-First refutation + Lean 4 verification
// via RunProofBatch, commits newly verified theorems into lib, and feeds both
// new lemmas and newly refuted statements into subsequent rounds.
func RunDiscoveryLoop(
	ctx context.Context,
	cfg DiscoveryConfig,
	lib *LemmaLibrary,
	generator LeanConjectureGenerator,
	proposer LeanProposer,
	decomposer LeanDecomposer,
) (*DiscoveryReport, error) {
	if generator == nil {
		return nil, errors.New("RunDiscoveryLoop: generator is required")
	}
	if proposer == nil {
		return nil, errors.New("RunDiscoveryLoop: proposer is required")
	}
	if lib == nil {
		lib = NewLemmaLibrary()
	}

	domain := strings.TrimSpace(cfg.Domain)
	if domain == "" {
		domain = "mixed"
	}
	rounds := cfg.Rounds
	if rounds <= 0 {
		rounds = 3
	}
	if rounds > 20 {
		rounds = 20
	}
	perRound := cfg.CandidatesPerRound
	if perRound <= 0 {
		perRound = 4
	}
	if perRound > 20 {
		perRound = 20
	}
	maxAttempts := cfg.MaxAttempts
	if maxAttempts <= 0 {
		maxAttempts = 4
	}

	start := time.Now()
	report := &DiscoveryReport{
		Domain:            domain,
		RoundsRequested:   rounds,
		LibrarySizeBefore: len(lib.Names()),
		NewTheorems:       make([]string, 0),
		Rounds:            make([]DiscoveryRoundReport, 0, rounds),
	}

	seenNames := make(map[string]struct{})
	seenStmts := make(map[string]struct{})
	for _, l := range lib.All() {
		seenNames[l.Name] = struct{}{}
		seenStmts[normalizeStatementKey(l.Statement)] = struct{}{}
	}
	refutedStmts := make([]string, 0)
	consecutiveEmptyRounds := 0

	for r := 1; r <= rounds; r++ {
		if err := ctx.Err(); err != nil {
			break
		}
		roundStart := time.Now()
		existing := lib.All()

		candidates, err := generator.Generate(ctx, domain, r, existing, refutedStmts, perRound)
		if err != nil {
			return nil, fmt.Errorf("discovery round %d generate: %w", r, err)
		}

		// Deduplicate and validate every candidate before spending Lean/AI calls.
		filtered := make([]LeanConjecture, 0, len(candidates))
		skipped := 0
		for _, c := range candidates {
			name := strings.TrimSpace(c.Name)
			stmt := strings.TrimSpace(c.Statement)
			key := normalizeStatementKey(stmt)
			if name == "" || stmt == "" || strings.Contains(name, ".") {
				skipped++
				continue
			}
			if ValidateLeanQualifiedIdent(name) != nil || ValidateLeanStatement(stmt) != nil {
				skipped++
				continue
			}
			if _, ok := seenNames[name]; ok {
				skipped++
				continue
			}
			if _, ok := seenStmts[key]; ok {
				skipped++
				continue
			}
			seenNames[name] = struct{}{}
			seenStmts[key] = struct{}{}
			c.Name = name
			c.Statement = stmt
			if c.Domain == "" {
				c.Domain = domain
			}
			if c.MaxAttempts <= 0 {
				c.MaxAttempts = maxAttempts
			}
			filtered = append(filtered, c)
		}

		roundRep := DiscoveryRoundReport{
			Round:             r,
			Generated:         len(candidates),
			SkippedDuplicates: skipped,
			Attempted:         len(filtered),
			Outcomes:          make([]LeanProofOutcome, 0, len(filtered)),
		}

		if len(filtered) > 0 {
			outcomes, batchErr := RunProofBatch(ctx, filtered, lib, proposer, decomposer, cfg.Batch)
			if batchErr != nil {
				return nil, fmt.Errorf("discovery round %d batch: %w", r, batchErr)
			}
			roundRep.Outcomes = outcomes
			for _, o := range outcomes {
				report.TotalBlockedRepeats += o.BlockedRepeats
				report.TotalAbsorbedLemmas += len(o.AbsorbedLemmas)
				for _, absName := range o.AbsorbedLemmas {
					seenNames[absName] = struct{}{}
				}
				switch {
				case o.EpistemicStatus == "PROVED" && o.VerifiedByLean:
					roundRep.Proved++
					roundRep.NewLemmas = append(roundRep.NewLemmas, o.Name)
					report.NewTheorems = append(report.NewTheorems, o.Name)
				case o.EpistemicStatus == "REFUTED" && o.VerifiedByLean:
					roundRep.Refuted++
					if o.Attempts == 0 {
						roundRep.ZeroCallRefutations++
					}
					refutedStmts = append(refutedStmts, o.Statement)
				default:
					roundRep.Unknown++
				}
			}
			for _, l := range lib.All() {
				seenNames[l.Name] = struct{}{}
				seenStmts[normalizeStatementKey(l.Statement)] = struct{}{}
			}
		}

		roundRep.LibrarySizeAfter = len(lib.Names())
		roundRep.ElapsedMs = time.Since(roundStart).Milliseconds()

		report.RoundsCompleted++
		report.TotalGenerated += roundRep.Generated
		report.TotalSkipped += roundRep.SkippedDuplicates
		report.TotalProved += roundRep.Proved
		report.TotalRefuted += roundRep.Refuted
		report.TotalUnknown += roundRep.Unknown
		report.ZeroCallRefutations += roundRep.ZeroCallRefutations
		report.Rounds = append(report.Rounds, roundRep)

		if roundRep.Attempted == 0 && roundRep.Proved == 0 {
			consecutiveEmptyRounds++
			if consecutiveEmptyRounds >= 2 {
				report.StoppedEarly = true
				report.StopReason = "stagnant_duplicate_rounds"
				break
			}
		} else {
			consecutiveEmptyRounds = 0
		}

		if cfg.StopOnNoProgress && roundRep.Proved == 0 {
			report.StoppedEarly = true
			report.StopReason = "no_progress"
			break
		}
	}

	report.LibrarySizeAfter = len(lib.Names())
	report.ElapsedMs = time.Since(start).Milliseconds()
	if esc, ok := proposer.(*EscalatingProposer); ok {
		st := esc.Stats()
		report.Escalation = &st
	}
	return report, nil
}
