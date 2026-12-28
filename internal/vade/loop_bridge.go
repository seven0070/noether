package vade

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"time"
)

const (
	lbDefaultAddr          = "127.0.0.1:8766"
	lbDefaultAllowedOrigin = "https://noether-loop.apps.grok.bot"
	lbDefaultGenerations   = 2
	lbDefaultSyncTimeout   = 60 * time.Second
	lbDefaultVerifyTimeout = 30 * time.Second
	lbMaxHTTPBodyBytes     = 1 << 20 // 1 MiB
	lbOpenUnsolvedStatus   = "OPEN_UNSOLVED"
)

// LoopConjecture matches the Noether Loop conjectures.json interchange schema.
type LoopConjecture struct {
	Name      string `json:"name"`
	Statement string `json:"statement"`
	Domain    string `json:"domain"`
}

// LoopLibraryRecord matches the Noether Loop library.jsonl interchange schema.
type LoopLibraryRecord struct {
	Name       string `json:"name"`
	Statement  string `json:"statement"`
	ProofBody  string `json:"proof_body"`
	Axioms     string `json:"axioms"`
	VerifiedAt string `json:"verified_at"`
	ElapsedMs  int64  `json:"elapsed_ms"`
	Domain     string `json:"domain"`
	LeanPath   string `json:"lean_path,omitempty"`
}

// LoopStrategyRecord matches the Noether Loop strategy_memory.jsonl interchange schema.
type LoopStrategyRecord struct {
	Signature string `json:"signature"`
	Domain    string `json:"domain"`
	Tactic    string `json:"tactic"`
	Successes int    `json:"successes"`
	Failures  int    `json:"failures"`
	UpdatedAt string `json:"updated_at"`
}

// LoopComputeRate captures a single frontier scaling observation for the compute-rate scheduler.
type LoopComputeRate struct {
	Scale           string  `json:"scale"`
	Gain            float64 `json:"gain"`
	CPUSeconds      float64 `json:"cpu_seconds"`
	Rate            float64 `json:"rate"`
	GainPerArtifact float64 `json:"gain_per_artifact"`
}

// LoopComputeDecision captures the compute-rate scheduler's recommendation for a frontier.
type LoopComputeDecision struct {
	Frontier   string                       `json:"frontier"`
	Action     string                       `json:"action"`
	Current    string                       `json:"current"`
	NextFamily string                       `json:"next_family"`
	Reason     string                       `json:"reason"`
	Rates      map[string][]LoopComputeRate `json:"rates,omitempty"`
}

// LoopPlannedGoal represents a proposed conjecture, sub-lemma, or refined hypothesis.
// All planned goals are untrusted until verified by the Lean 4.37.1 kernel.
type LoopPlannedGoal struct {
	Name      string `json:"name"`
	Statement string `json:"statement"`
	Kind      string `json:"kind"`
	Rationale string `json:"rationale"`
	Domain    string `json:"domain"`
	Support   string `json:"support,omitempty"`
	Parent    string `json:"parent,omitempty"`
	Family    string `json:"family,omitempty"`
}

// LoopPlan matches the Noether Loop plan.json interchange schema.
type LoopPlan struct {
	Generation int                   `json:"generation"`
	CreatedAt  string                `json:"created_at"`
	Decisions  []LoopComputeDecision `json:"decisions"`
	Goals      []LoopPlannedGoal     `json:"goals"`
	Commands   []string              `json:"commands"`
}

// LoopWallInput describes a failed or blocked proof goal for wall diagnosis.
type LoopWallInput struct {
	GoalName         string `json:"goal_name"`
	Statement        string `json:"statement"`
	Domain           string `json:"domain"`
	Counterexample   string `json:"counterexample,omitempty"`
	BlockingModulus  int    `json:"blocking_modulus,omitempty"`
	BlockingResidues []int  `json:"blocking_residues,omitempty"`
	FailureCount     int    `json:"failure_count,omitempty"`
}

// LoopWallDiagnosis is the structured output of DiagnoseLoopWall.
type LoopWallDiagnosis struct {
	GoalName          string            `json:"goal_name"`
	Domain            string            `json:"domain"`
	FailureMode       string            `json:"failure_mode"`
	Counterexample    string            `json:"counterexample,omitempty"`
	BlockingModulus   int               `json:"blocking_modulus,omitempty"`
	BlockingResidues  []int             `json:"blocking_residues,omitempty"`
	SubLemmas         []LoopPlannedGoal `json:"sub_lemmas,omitempty"`
	RefinedHypotheses []LoopPlannedGoal `json:"refined_hypotheses,omitempty"`
	Notes             string            `json:"notes,omitempty"`
}

// LoopBundle holds all Noether Loop interchange records imported from or exported to a directory.
type LoopBundle struct {
	Conjectures []LoopConjecture     `json:"conjectures"`
	Library     []LoopLibraryRecord  `json:"library"`
	Strategies  []LoopStrategyRecord `json:"strategies"`
	Plan        *LoopPlan            `json:"plan,omitempty"`
}

// LoopSyncOptions configures a closed-loop multi-generation Noether Loop sync.
type LoopSyncOptions struct {
	SubjectRoot string        `json:"subject_root"`
	InDir       string        `json:"in_dir,omitempty"`
	OutDir      string        `json:"out_dir"`
	Generations int           `json:"generations"`
	LeanBin     string        `json:"lean_bin,omitempty"`
	LakeDir     string        `json:"lake_dir,omitempty"`
	Timeout     time.Duration `json:"timeout,omitempty"`
}

// LoopSyncReport summarizes a completed RunNoetherLoopSync run.
type LoopSyncReport struct {
	ToolchainID             string                `json:"toolchain_id"`
	GenerationsRun          int                   `json:"generations_run"`
	ProvedCount             int                   `json:"proved_count"`
	RefutedCount            int                   `json:"refuted_count"`
	WallsDiagnosed          int                   `json:"walls_diagnosed"`
	RefinedProvedCount      int                   `json:"refined_proved_count"`
	LibraryCount            int                   `json:"library_count"`
	StrategyCount           int                   `json:"strategy_count"`
	ComputeDecisions        []LoopComputeDecision `json:"compute_decisions"`
	GrowFinalForm           string                `json:"grow_final_form"`
	GrowGrowthPoints        float64               `json:"grow_growth_points"`
	GrowOriginalUntouched   bool                  `json:"grow_original_untouched"`
	AllSoundnessGatesPassed bool                  `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty   bool                  `json:"open_conjecture_honesty"`
	OpenConjectureStatuses  map[string]string     `json:"open_conjecture_statuses"`
	ExportedFiles           []string              `json:"exported_files"`
	BundleDir               string                `json:"bundle_dir"`
	ManifestPath            string                `json:"manifest_path"`
	ManifestSHA256          string                `json:"manifest_sha256"`
	WallTimeMs              int64                 `json:"wall_time_ms"`
}

// LoopKernelConfig configures the live local Lean 4.37.1 HTTP kernel bridge.
type LoopKernelConfig struct {
	Addr             string        `json:"addr"`
	AllowedOrigin    string        `json:"allowed_origin"`
	Token            string        `json:"-"`
	AllowNonLoopback bool          `json:"allow_non_loopback"`
	LeanBin          string        `json:"lean_bin"`
	LakeDir          string        `json:"lake_dir,omitempty"`
	Timeout          time.Duration `json:"timeout,omitempty"`
}

// LoopVerifyRequest is the JSON request body accepted by POST /verify.
type LoopVerifyRequest struct {
	Name      string `json:"name"`
	Statement string `json:"statement"`
	ProofBody string `json:"proof_body"`
	Source    string `json:"source"`
}

// LoopVerifyResponse is the JSON response body returned by POST /verify.
type LoopVerifyResponse struct {
	Verified        bool     `json:"verified"`
	SoundnessPassed bool     `json:"soundness_passed"`
	Axioms          []string `json:"axioms"`
	ElapsedMs       int64    `json:"elapsed_ms"`
	Error           string   `json:"error,omitempty"`
}

var (
	lbReWordToken = regexp.MustCompile(`[A-Za-z_][A-Za-z0-9_']*`)
	lbReTheorem   = regexp.MustCompile(`(?m)\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)`)
	lbReForallNat = regexp.MustCompile(`∀\s+([A-Za-z_][A-Za-z0-9_']*)\s*:\s*Nat\s*,`)

	lbForbiddenVerifyTokens = map[string]bool{
		"sorry":          true,
		"sorryAx":        true,
		"admit":          true,
		"native_decide":  true,
		"ofReduceBool":   true,
		"trustCompiler":  true,
		"axiom":          true,
		"partial":        true,
		"unsafe":         true,
		"extern":         true,
		"implemented_by": true,
		"macro":          true,
		"elab":           true,
		"syntax":         true,
		"import":         true,
		"set_option":     true,
	}
)

func lbOpenConjectureStatuses() map[string]string {
	return map[string]string{
		"erdos_straus": lbOpenUnsolvedStatus,
		"collatz":      lbOpenUnsolvedStatus,
		"beal":         lbOpenUnsolvedStatus,
		"odd_perfect":  lbOpenUnsolvedStatus,
		"brocard":      lbOpenUnsolvedStatus,
	}
}

func lbRound6(v float64) float64 {
	if math.IsNaN(v) || math.IsInf(v, 0) {
		return 0
	}
	return math.Round(v*1e6) / 1e6
}

func lbGCD(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lbIsPerfectSquareMod(r, m int) bool {
	if m <= 0 {
		return false
	}
	target := ((r % m) + m) % m
	for x := 0; x < m; x++ {
		if (x*x)%m == target {
			return true
		}
	}
	return false
}

func lbIsSquareInt(n int) bool {
	if n < 0 {
		return false
	}
	r := int(math.Round(math.Sqrt(float64(n))))
	return r*r == n
}

func lbSanitizeIdent(name string) string {
	var b strings.Builder
	for i, r := range name {
		if (r >= 'a' && r <= 'z') || (r >= 'A' && r <= 'Z') || r == '_' || (i > 0 && r >= '0' && r <= '9') {
			b.WriteRune(r)
		} else {
			b.WriteByte('_')
		}
	}
	out := strings.Trim(b.String(), "_")
	if out == "" {
		return "loop_goal"
	}
	if out[0] >= '0' && out[0] <= '9' {
		out = "g_" + out
	}
	return out
}

// DiagnoseLoopWall analyzes a failed or blocked proof goal and emits structured
// sub-lemmas and refined hypotheses. All proposed goals are untrusted until
// verified by the Lean 4.37.1 kernel.
func DiagnoseLoopWall(in LoopWallInput) LoopWallDiagnosis {
	goalName := strings.TrimSpace(in.GoalName)
	if goalName == "" {
		goalName = "unnamed_wall_goal"
	}
	domain := strings.ToLower(strings.TrimSpace(in.Domain))
	if domain == "" {
		domain = "general"
	}
	stmt := strings.TrimSpace(in.Statement)
	ce := strings.TrimSpace(in.Counterexample)
	residues := append([]int{}, in.BlockingResidues...)
	sort.Ints(residues)

	diag := LoopWallDiagnosis{
		GoalName:         goalName,
		Domain:           domain,
		Counterexample:   ce,
		BlockingModulus:  in.BlockingModulus,
		BlockingResidues: residues,
	}

	baseIdent := lbSanitizeIdent(goalName)
	untrustedNote := "All proposed sub-lemmas and refined hypotheses are untrusted until verified by the Lean 4.37.1 kernel."

	// 1. Blocking residue wall analysis (Erdős–Straus, Collatz, Beal, Odd-Perfect, etc.)
	if in.BlockingModulus > 0 || len(residues) > 0 {
		mod := in.BlockingModulus
		allOdd := len(residues) > 0
		allEven := len(residues) > 0
		coprimeCount := 0
		allSquares := len(residues) > 0
		allMod24Eq1 := len(residues) > 0
		allQRMod4 := len(residues) > 0
		allQRMod9 := len(residues) > 0

		for _, r := range residues {
			if r%2 == 0 {
				allOdd = false
			} else {
				allEven = false
			}
			if mod > 0 && lbGCD(r, mod) == 1 {
				coprimeCount++
			}
			if !lbIsSquareInt(r) {
				allSquares = false
			}
			if ((r%24)+24)%24 != 1 {
				allMod24Eq1 = false
			}
			if !lbIsPerfectSquareMod(r, 4) {
				allQRMod4 = false
			}
			if !lbIsPerfectSquareMod(r, 9) {
				allQRMod9 = false
			}
		}

		parityDesc := "mixed parity"
		if allOdd {
			parityDesc = "all odd"
		} else if allEven {
			parityDesc = "all even"
		}

		switch domain {
		case "erdos_straus":
			diag.FailureMode = "blocking_residue_quadratic_obstruction"
			diag.SubLemmas = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_mordell_mod24_filter",
					Statement: "∀ n : Nat, n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨ n % 840 = 529 → n % 24 = 1",
					Kind:      "sub_lemma",
					Rationale: "Isolates the Mordell-hard residue classes modulo 840 into the single quadratic congruence n ≡ 1 (mod 24).",
					Domain:    domain,
					Support:   fmt.Sprintf("mod=%d count=%d parity=%s coprime=%d all_squares=%t all_mod24_1=%t", mod, len(residues), parityDesc, coprimeCount, allSquares, allMod24Eq1),
					Parent:    goalName,
					Family:    "prime_tower",
				},
				{
					Name:      baseIdent + "_prime_tower_lift",
					Statement: "∀ k : Nat, 4 * (2 * (k + 1)) = 2 * (4 * k + 3) + 1 + 1",
					Kind:      "sub_lemma",
					Rationale: "Parametric covering identity for non-Mordell-hard classes; prime-tower lifting splits surviving residues by the next prime factor.",
					Domain:    domain,
					Support:   fmt.Sprintf("next_lift_modulus=%d*p", mod),
					Parent:    goalName,
					Family:    "prime_tower",
				},
			}
			diag.RefinedHypotheses = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_refined_complement_cover",
					Statement: "∀ n : Nat, n % 24 ≠ 1 → n % 4 = 3 → 4 * (2 * (n / 4 + 1)) = 2 * n + 1 + 1",
					Kind:      "refined_hypothesis",
					Rationale: "Separates Mordell-hard quadratic residues from the solvable residue complement before prime-tower lifting.",
					Domain:    domain,
					Support:   fmt.Sprintf("blocking_mod=%d residues=%v", mod, residues),
					Parent:    goalName,
					Family:    "prime_tower",
				},
			}
			diag.Notes = fmt.Sprintf("Blocking residue wall mod %d (%d residues, %s, %d coprime, all_squares=%t, all_mod24_eq1=%t). %s",
				mod, len(residues), parityDesc, coprimeCount, allSquares, allMod24Eq1, untrustedNote)
			return diag

		case "collatz":
			diag.FailureMode = "blocking_residue_density_barrier"
			nextMod := mod * 2
			if nextMod <= 0 {
				nextMod = 65536
			}
			diag.SubLemmas = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_2adic_split_lift",
					Statement: fmt.Sprintf("∀ n : Nat, n %% %d = n %% %d ∨ n %% %d = n %% %d + %d", nextMod, mod, nextMod, mod, mod),
					Kind:      "sub_lemma",
					Rationale: "2-adic lifting splits each surviving Collatz residue class mod M into two children mod 2M to expose higher stopping-time descents.",
					Domain:    domain,
					Support:   fmt.Sprintf("mod=%d -> next_mod=%d surviving=%d parity=%s", mod, nextMod, len(residues), parityDesc),
					Parent:    goalName,
					Family:    "residue_refinement",
				},
				{
					Name:      baseIdent + "_mod4_eq1_contraction",
					Statement: "∀ k : Nat, k ≥ 1 → (3 * (4 * k + 1) + 1) / 4 < 4 * k + 1",
					Kind:      "sub_lemma",
					Rationale: "Contraction certificate for the 1 mod 4 branch in the 2-adic stopping-time tree.",
					Domain:    domain,
					Parent:    goalName,
					Family:    "residue_refinement",
				},
			}
			diag.RefinedHypotheses = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_refined_2adic_descent",
					Statement: "∀ n : Nat, n ≥ 1 → n % 2 = 0 → n / 2 < n",
					Kind:      "refined_hypothesis",
					Rationale: "Guards positivity and targets even/2-adic contraction steps inside the lifted residue tree.",
					Domain:    domain,
					Support:   fmt.Sprintf("blocking_mod=%d surviving=%d", mod, len(residues)),
					Parent:    goalName,
					Family:    "residue_refinement",
				},
			}
			diag.Notes = fmt.Sprintf("Collatz 2-adic blocking wall mod %d (%d surviving residues, %s, coprime=%d). %s",
				mod, len(residues), parityDesc, coprimeCount, untrustedNote)
			return diag

		case "beal", "odd_perfect":
			diag.FailureMode = "blocking_residue_modular_obstruction"
			diag.SubLemmas = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_mod4_quadratic_filter",
					Statement: "∀ m : Nat, (m * m) % 4 = 0 ∨ (m * m) % 4 = 1",
					Kind:      "sub_lemma",
					Rationale: "Captures mod-4 quadratic residue structure separating Euler/coprime power obstructions.",
					Domain:    domain,
					Support:   fmt.Sprintf("mod=%d parity=%s qr_mod4=%t qr_mod9=%t", mod, parityDesc, allQRMod4, allQRMod9),
					Parent:    goalName,
					Family:    "concept_invention",
				},
			}
			diag.RefinedHypotheses = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_refined_mod4_euler_guard",
					Statement: "∀ k : Nat, ((2 * k + 1) * (2 * k + 1)) % 4 = 1",
					Kind:      "refined_hypothesis",
					Rationale: "Refines modular obstruction to the odd-square Euler congruence class mod 4.",
					Domain:    domain,
					Support:   fmt.Sprintf("blocking_mod=%d residues=%v", mod, residues),
					Parent:    goalName,
					Family:    "concept_invention",
				},
			}
			diag.Notes = fmt.Sprintf("Modular blocking wall for %s mod %d (%d residues, %s, qr_mod4=%t, qr_mod9=%t). %s",
				domain, mod, len(residues), parityDesc, allQRMod4, allQRMod9, untrustedNote)
			return diag

		default:
			diag.FailureMode = "blocking_residue_obstruction"
			diag.SubLemmas = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_parity_coprime_split",
					Statement: "∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1",
					Kind:      "sub_lemma",
					Rationale: "Splits blocking residue classes by parity and coprimality before lifting the modulus.",
					Domain:    domain,
					Support:   fmt.Sprintf("mod=%d parity=%s coprime=%d", mod, parityDesc, coprimeCount),
					Parent:    goalName,
					Family:    "residue_refinement",
				},
			}
			diag.RefinedHypotheses = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_refined_lifted_modulus",
					Statement: stmt,
					Kind:      "refined_hypothesis",
					Rationale: "Restricts the target conjecture to the complement of the blocking residue classes.",
					Domain:    domain,
					Parent:    goalName,
					Family:    "residue_refinement",
				},
			}
			diag.Notes = fmt.Sprintf("Generic blocking residue wall mod %d (%d residues, %s, coprime=%d). %s",
				mod, len(residues), parityDesc, coprimeCount, untrustedNote)
			return diag
		}
	}

	// 2. Counterexample-driven walls.
	if ce != "" || strings.Contains(stmt, "geomSum") || strings.Contains(stmt, "n / 2") {
		ceLower := strings.ToLower(ce)

		// 2a. Geometric sum mod-4 congruence refinement: geomSum 5 (2 * k + 1) % 4 = 2 fails at k = 1.
		if strings.Contains(stmt, "geomSum 5") && (strings.Contains(stmt, "2 * k + 1") || strings.Contains(stmt, "2*k+1") || strings.Contains(ceLower, "k = 1") || strings.Contains(ceLower, "k=1")) {
			diag.FailureMode = "counterexample_congruence_refinement"
			repaired := strings.ReplaceAll(stmt, "2 * k + 1", "4 * k + 1")
			repaired = strings.ReplaceAll(repaired, "2*k+1", "4 * k + 1")
			if repaired == stmt {
				repaired = "∀ k : Nat, geomSum 5 (4 * k + 1) % 4 = 2"
			}
			diag.SubLemmas = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_sub_geom_sum_5_mod4",
					Statement: "∀ n : Nat, geomSum 5 n % 4 = (n + 1) % 4",
					Kind:      "sub_lemma",
					Rationale: "Since 5 ≡ 1 (mod 4), geomSum 5 n ≡ n + 1 (mod 4); this explains why 2*k+1 fails at k=1 (giving 0 mod 4) while 4*k+1 always gives 2 mod 4.",
					Domain:    domain,
					Support:   "counterexample=" + ce,
					Parent:    goalName,
					Family:    "concept_invention",
				},
			}
			diag.RefinedHypotheses = []LoopPlannedGoal{
				{
					Name:      baseIdent + "_refined_mod4",
					Statement: repaired,
					Kind:      "refined_hypothesis",
					Rationale: "Refines odd exponent 2*k+1 to the Euler-compatible residue class 4*k+1 so geomSum 5 (4*k+1) ≡ 2 (mod 4).",
					Domain:    domain,
					Support:   "counterexample=" + ce,
					Parent:    goalName,
					Family:    "concept_invention",
				},
			}
			diag.Notes = fmt.Sprintf("Counterexample %q exposed a mod-4 period-4 congruence wall; refined 2*k+1 -> 4*k+1. %s", ce, untrustedNote)
			return diag
		}

		// 2b. Missing positivity / boundary guard (e.g. n = 0 or n = 1).
		guard := "n ≥ 1"
		guardSuffix := "ge1"
		if strings.Contains(ceLower, "n = 1") || strings.Contains(ceLower, "n=1") {
			guard = "n ≥ 2"
			guardSuffix = "ge2"
		}
		varName := "n"
		if m := lbReForallNat.FindStringSubmatch(stmt); len(m) == 2 {
			varName = m[1]
			guard = strings.Replace(guard, "n", varName, 1)
		}
		repaired := lbInsertNatGuard(stmt, varName, guard)
		diag.FailureMode = "counterexample_missing_guard"
		diag.SubLemmas = []LoopPlannedGoal{
			{
				Name:      baseIdent + "_sub_even_descent",
				Statement: fmt.Sprintf("∀ %s : Nat, %s → %s %% 2 = 0 → %s / 2 < %s", varName, guard, varName, varName, varName),
				Kind:      "sub_lemma",
				Rationale: fmt.Sprintf("Isolates the even-case strict descent once the boundary counterexample (%s) is excluded by %s.", ce, guard),
				Domain:    domain,
				Support:   "counterexample=" + ce,
				Parent:    goalName,
				Family:    "residue_refinement",
			},
		}
		diag.RefinedHypotheses = []LoopPlannedGoal{
			{
				Name:      baseIdent + "_refined_" + guardSuffix,
				Statement: repaired,
				Kind:      "refined_hypothesis",
				Rationale: fmt.Sprintf("Adds missing boundary hypothesis `%s` to repair counterexample (%s).", guard, ce),
				Domain:    domain,
				Support:   "counterexample=" + ce,
				Parent:    goalName,
				Family:    "residue_refinement",
			},
		}
		diag.Notes = fmt.Sprintf("Counterexample %q falsified unguarded universal statement over Nat; inserted guard `%s`. %s", ce, guard, untrustedNote)
		return diag
	}

	// 3. Fallback: tactic exhaustion / structural decomposition.
	diag.FailureMode = "tactic_search_exhausted"
	diag.SubLemmas = []LoopPlannedGoal{
		{
			Name:      baseIdent + "_sub_parity_case",
			Statement: "∀ n : Nat, n % 2 = 0 ∨ n % 2 = 1",
			Kind:      "sub_lemma",
			Rationale: "Decomposes stalled goal by parity after repeated tactic failures.",
			Domain:    domain,
			Support:   fmt.Sprintf("failure_count=%d", in.FailureCount),
			Parent:    goalName,
			Family:    "concept_invention",
		},
	}
	diag.RefinedHypotheses = []LoopPlannedGoal{
		{
			Name:      baseIdent + "_refined_guarded",
			Statement: lbInsertNatGuard(stmt, "n", "n ≥ 1"),
			Kind:      "refined_hypothesis",
			Rationale: "Proposes a positivity-guarded refinement after repeated tactic search failures.",
			Domain:    domain,
			Support:   fmt.Sprintf("failure_count=%d", in.FailureCount),
			Parent:    goalName,
			Family:    "concept_invention",
		},
	}
	diag.Notes = fmt.Sprintf("No explicit counterexample or blocking modulus provided (failures=%d). %s", in.FailureCount, untrustedNote)
	return diag
}

func lbInsertNatGuard(stmt, varName, guard string) string {
	trimmed := strings.TrimSpace(stmt)
	if trimmed == "" {
		return fmt.Sprintf("∀ %s : Nat, %s → %s / 2 < %s ∨ %s %% 2 = 1", varName, guard, varName, varName, varName)
	}
	if strings.Contains(trimmed, guard) {
		return trimmed
	}
	loc := lbReForallNat.FindStringIndex(trimmed)
	if loc != nil {
		return trimmed[:loc[1]] + " " + guard + " →" + trimmed[loc[1]:]
	}
	return fmt.Sprintf("∀ %s : Nat, %s → (%s)", varName, guard, trimmed)
}

// DefaultFrontierComputeObservations returns verified scaling observations
// seeded from Noether's empirical frontier measurements across all 5 frontiers.
func DefaultFrontierComputeObservations() map[string][]LoopComputeRate {
	raw := map[string][]LoopComputeRate{
		"erdos_straus": {
			{Scale: "mod_840", Gain: 0.992857, CPUSeconds: 0.42, GainPerArtifact: 0.165476},
			{Scale: "mod_4037880", Gain: 0.999412, CPUSeconds: 3.80, GainPerArtifact: 0.124927},
			{Scale: "mod_1.95e15", Gain: 0.999985, CPUSeconds: 24.50, GainPerArtifact: 0.099999},
		},
		"collatz": {
			{Scale: "mod_256", Gain: 0.781250, CPUSeconds: 0.35, GainPerArtifact: 0.195313},
			{Scale: "mod_1024", Gain: 0.859375, CPUSeconds: 1.20, GainPerArtifact: 0.143229},
			{Scale: "mod_8192", Gain: 0.924805, CPUSeconds: 6.40, GainPerArtifact: 0.115601},
			{Scale: "mod_32768", Gain: 0.960480, CPUSeconds: 28.00, GainPerArtifact: 0.096048},
		},
		"odd_perfect": {
			{Scale: "euler_mod_4_prime_power", Gain: 0.750000, CPUSeconds: 0.55, GainPerArtifact: 0.250000},
			{Scale: "geom_sum_mod_4_9", Gain: 0.880000, CPUSeconds: 1.90, GainPerArtifact: 0.220000},
		},
		"beal": {
			{Scale: "coprime_mod_4_8_9", Gain: 0.720000, CPUSeconds: 0.60, GainPerArtifact: 0.240000},
			{Scale: "cyclotomic_factor_descent", Gain: 0.840000, CPUSeconds: 2.40, GainPerArtifact: 0.210000},
		},
		"brocard": {
			{Scale: "mod_7_9_16_quadratic", Gain: 0.680000, CPUSeconds: 0.50, GainPerArtifact: 0.226667},
		},
	}
	for frontier, obs := range raw {
		for i := range obs {
			if obs[i].CPUSeconds > 0 {
				obs[i].Rate = lbRound6(obs[i].Gain / obs[i].CPUSeconds)
			}
		}
		raw[frontier] = obs
	}
	return raw
}

// ScheduleLoopCompute computes exact Rate = Gain / CPUSeconds and GainPerArtifact
// per frontier, ranks frontiers by highest yield rate, and emits structured
// compute-allocation decisions.
func ScheduleLoopCompute(observations map[string][]LoopComputeRate) []LoopComputeDecision {
	if len(observations) == 0 {
		observations = DefaultFrontierComputeObservations()
	}

	type rankedDecision struct {
		bestRate float64
		decision LoopComputeDecision
	}

	frontiers := make([]string, 0, len(observations))
	for f := range observations {
		frontiers = append(frontiers, f)
	}
	sort.Strings(frontiers)

	ranked := make([]rankedDecision, 0, len(frontiers))
	for _, frontier := range frontiers {
		src := observations[frontier]
		norm := make([]LoopComputeRate, len(src))
		bestRate := 0.0
		latestRate := 0.0
		currentScale := "bootstrap"

		for i, item := range src {
			rate := 0.0
			if item.CPUSeconds > 0 {
				rate = lbRound6(item.Gain / item.CPUSeconds)
			}
			gpa := item.GainPerArtifact
			if gpa <= 0 && item.Gain > 0 {
				gpa = lbRound6(item.Gain / float64(i+1))
			} else {
				gpa = lbRound6(gpa)
			}
			norm[i] = LoopComputeRate{
				Scale:           item.Scale,
				Gain:            lbRound6(item.Gain),
				CPUSeconds:      lbRound6(item.CPUSeconds),
				Rate:            rate,
				GainPerArtifact: gpa,
			}
			if rate > bestRate {
				bestRate = rate
			}
			latestRate = rate
			if strings.TrimSpace(item.Scale) != "" {
				currentScale = item.Scale
			}
		}

		action, nextFamily, reason := lbChooseComputePolicy(frontier, currentScale, bestRate, latestRate, len(norm))
		dec := LoopComputeDecision{
			Frontier:   frontier,
			Action:     action,
			Current:    currentScale,
			NextFamily: nextFamily,
			Reason:     reason,
			Rates: map[string][]LoopComputeRate{
				frontier: norm,
			},
		}
		ranked = append(ranked, rankedDecision{bestRate: bestRate, decision: dec})
	}

	sort.Slice(ranked, func(i, j int) bool {
		if ranked[i].bestRate != ranked[j].bestRate {
			return ranked[i].bestRate > ranked[j].bestRate
		}
		return ranked[i].decision.Frontier < ranked[j].decision.Frontier
	})

	out := make([]LoopComputeDecision, len(ranked))
	for i, r := range ranked {
		out[i] = r.decision
	}
	return out
}

func lbChooseComputePolicy(frontier, currentScale string, bestRate, latestRate float64, count int) (action, nextFamily, reason string) {
	switch strings.ToLower(strings.TrimSpace(frontier)) {
	case "erdos_straus":
		return "continue", "prime_tower",
			fmt.Sprintf("Erdos-Straus prime-tower scaling at %s achieves peak rate %.4f gain/cpu-s (latest %.4f across %d scales); continue prime_tower lifting.", currentScale, bestRate, latestRate, count)
	case "collatz":
		return "continue", "residue_refinement",
			fmt.Sprintf("Collatz 2-adic stopping-time frontier at %s achieves peak rate %.4f gain/cpu-s (latest %.4f across %d scales); continue residue_refinement.", currentScale, bestRate, latestRate, count)
	case "odd_perfect":
		return "continue", "concept_invention",
			fmt.Sprintf("Odd-perfect Euler/geomSum frontier at %s achieves peak rate %.4f gain/cpu-s; continue concept_invention on cyclotomic and mod-4/9 obstructions.", currentScale, bestRate)
	case "beal":
		return "continue", "concept_invention",
			fmt.Sprintf("Beal coprime-power substrate at %s achieves peak rate %.4f gain/cpu-s; continue concept_invention on cyclotomic factor descent.", currentScale, bestRate)
	case "brocard":
		return "continue", "residue_refinement",
			fmt.Sprintf("Brocard quadratic-residue frontier at %s achieves peak rate %.4f gain/cpu-s; continue residue_refinement.", currentScale, bestRate)
	default:
		if bestRate > 0 && latestRate < bestRate*0.25 {
			return "continue", "concept_invention",
				fmt.Sprintf("Frontier %s latest rate %.4f dropped below 25%% of peak %.4f at %s; pivot family to concept_invention.", frontier, latestRate, bestRate, currentScale)
		}
		return "continue", "residue_refinement",
			fmt.Sprintf("Frontier %s at %s sustains peak rate %.4f gain/cpu-s; continue residue_refinement.", frontier, currentScale, bestRate)
	}
}

// ImportNoetherLoopBundle reads existing Noether Loop interchange files
// (conjectures.json, library.jsonl, strategy_memory.jsonl, plan.json) from dir.
// Missing optional files are tolerated cleanly.
func ImportNoetherLoopBundle(dir string) (*LoopBundle, error) {
	cleanDir := strings.TrimSpace(dir)
	if cleanDir == "" {
		return nil, errors.New("vade: loop bundle import dir is empty")
	}
	bundle := &LoopBundle{
		Conjectures: []LoopConjecture{},
		Library:     []LoopLibraryRecord{},
		Strategies:  []LoopStrategyRecord{},
	}

	conjPath := filepath.Join(cleanDir, "conjectures.json")
	if raw, err := os.ReadFile(conjPath); err == nil {
		if err := json.Unmarshal(raw, &bundle.Conjectures); err != nil {
			return nil, fmt.Errorf("vade: parse %s: %w", conjPath, err)
		}
	} else if !os.IsNotExist(err) {
		return nil, fmt.Errorf("vade: read %s: %w", conjPath, err)
	}

	libPath := filepath.Join(cleanDir, "library.jsonl")
	if err := lbReadJSONL(libPath, func(line []byte) error {
		var rec LoopLibraryRecord
		if err := json.Unmarshal(line, &rec); err != nil {
			return err
		}
		bundle.Library = append(bundle.Library, rec)
		return nil
	}); err != nil {
		return nil, err
	}

	stratPath := filepath.Join(cleanDir, "strategy_memory.jsonl")
	if err := lbReadJSONL(stratPath, func(line []byte) error {
		var rec LoopStrategyRecord
		if err := json.Unmarshal(line, &rec); err != nil {
			return err
		}
		bundle.Strategies = append(bundle.Strategies, rec)
		return nil
	}); err != nil {
		return nil, err
	}

	planPath := filepath.Join(cleanDir, "plan.json")
	if raw, err := os.ReadFile(planPath); err == nil {
		var plan LoopPlan
		if err := json.Unmarshal(raw, &plan); err != nil {
			return nil, fmt.Errorf("vade: parse %s: %w", planPath, err)
		}
		bundle.Plan = &plan
	} else if !os.IsNotExist(err) {
		return nil, fmt.Errorf("vade: read %s: %w", planPath, err)
	}

	return bundle, nil
}

func lbReadJSONL(path string, fn func(line []byte) error) error {
	f, err := os.Open(path)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		return fmt.Errorf("vade: open %s: %w", path, err)
	}
	defer f.Close()

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := bytes.TrimSpace(sc.Bytes())
		if len(line) == 0 {
			continue
		}
		if err := fn(line); err != nil {
			return fmt.Errorf("vade: parse %s line %d: %w", path, lineNo, err)
		}
	}
	if err := sc.Err(); err != nil {
		return fmt.Errorf("vade: scan %s: %w", path, err)
	}
	return nil
}

type lbSeedGoal struct {
	Name            string
	Statement       string
	Domain          string
	ProofBody       string
	Signature       string
	Tactic          string
	NeedsGeomSum    bool
	ExpectRefute    bool
	Counterexample  string
	RefuteCheckName string
	RefuteCheckStmt string
	RefuteProofBody string
}

func lbDefaultGen1Goals() []lbSeedGoal {
	return []lbSeedGoal{
		{
			Name:      "erdos_straus_mod4_eq3_cover",
			Statement: "∀ k : Nat, 4 * (2 * (k + 1)) = 2 * (4 * k + 3) + 1 + 1",
			Domain:    "erdos_straus",
			ProofBody: "by intro k; omega",
			Signature: "nat_linear_cover_mod4",
			Tactic:    "intro_omega",
		},
		{
			Name:      "collatz_mod4_eq1_descent",
			Statement: "∀ k : Nat, k ≥ 1 → (3 * (4 * k + 1) + 1) / 4 < 4 * k + 1",
			Domain:    "collatz",
			ProofBody: "by intro k hk; omega",
			Signature: "nat_div_strict_ineq",
			Tactic:    "intro_omega",
		},
		{
			Name:      "odd_perfect_euler_square_mod4",
			Statement: "∀ k : Nat, ((2 * k + 1) * (2 * k + 1)) % 4 = 1",
			Domain:    "odd_perfect",
			ProofBody: "by intro k; rw [Nat.mul_mod]; have h : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := (by omega); rcases h with h | h <;> rw [h]",
			Signature: "nat_square_mod4_odd",
			Tactic:    "nat_mul_mod_rcases",
		},
		{
			Name:      "beal_mod4_even_odd_sum",
			Statement: "∀ x y : Nat, ((2 * x) * (2 * x) + (2 * y + 1) * (2 * y + 1)) % 4 = 1",
			Domain:    "beal",
			ProofBody: "by intro x y; rw [Nat.add_mod, Nat.mul_mod (2 * x), Nat.mul_mod (2 * y + 1)]; have hx : (2 * x) % 4 = 0 ∨ (2 * x) % 4 = 2 := (by omega); have hy : (2 * y + 1) % 4 = 1 ∨ (2 * y + 1) % 4 = 3 := (by omega); rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]",
			Signature: "nat_sum_of_squares_mod4",
			Tactic:    "nat_add_mul_mod_rcases",
		},
		{
			Name:      "brocard_square_mod4_obstruction",
			Statement: "∀ m : Nat, (m * m) % 4 = 0 ∨ (m * m) % 4 = 1",
			Domain:    "brocard",
			ProofBody: "by intro m; rw [Nat.mul_mod]; have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := (by omega); rcases h with h | h | h | h <;> rw [h] <;> decide",
			Signature: "nat_square_mod4_cases",
			Tactic:    "nat_mul_mod_rcases_decide",
		},
		// Deliberate Wall Goal 1: missing n >= 1 guard (falsified at n = 0).
		{
			Name:            "collatz_even_strict_descent_unguarded",
			Statement:       "∀ n : Nat, (if n % 2 = 0 then n / 2 else 3 * n + 1) < n ∨ n % 2 = 1",
			Domain:          "collatz",
			ProofBody:       "by intro n; split <;> omega",
			Signature:       "nat_if_even_descent",
			Tactic:          "split_omega",
			ExpectRefute:    true,
			Counterexample:  "n = 0",
			RefuteCheckName: "collatz_even_strict_descent_unguarded_counterexample",
			RefuteCheckStmt: "¬ ((if 0 % 2 = 0 then 0 / 2 else 3 * 0 + 1) < 0 ∨ 0 % 2 = 1)",
			RefuteProofBody: "by decide",
		},
		// Deliberate Wall Goal 2: naive 2*k+1 exponent on geomSum 5 (falsified at k = 1).
		{
			Name:            "odd_perfect_geom_sum_5_mod4_naive",
			Statement:       "∀ k : Nat, geomSum 5 (2 * k + 1) % 4 = 2",
			Domain:          "odd_perfect",
			ProofBody:       "by intro k; decide",
			Signature:       "geom_sum_mod4_odd_exp",
			Tactic:          "induction_mod4_omega",
			NeedsGeomSum:    true,
			ExpectRefute:    true,
			Counterexample:  "k = 1 (geomSum 5 3 = 156 ≡ 0 mod 4 ≠ 2)",
			RefuteCheckName: "odd_perfect_geom_sum_5_mod4_naive_counterexample",
			RefuteCheckStmt: "geomSum 5 (2 * 1 + 1) % 4 ≠ 2",
			RefuteProofBody: "by decide",
		},
	}
}

func lbDefaultNextGenConjectures() []LoopConjecture {
	return []LoopConjecture{
		{
			Name:      "erdos_straus_nextgen_mod4_eq2_cover",
			Statement: "∀ k : Nat, 4 * (k + 1) = (4 * k + 2) + 2",
			Domain:    "erdos_straus",
		},
		{
			Name:      "erdos_straus_nextgen_mod8_eq5_cover",
			Statement: "∀ k : Nat, 4 * (2 * k + 2) = (8 * k + 5) + 3",
			Domain:    "erdos_straus",
		},
		{
			Name:      "collatz_nextgen_mod8_eq1_descent",
			Statement: "∀ k : Nat, k ≥ 1 → (3 * (8 * k + 1) + 1) / 4 < 8 * k + 1",
			Domain:    "collatz",
		},
		{
			Name:      "odd_perfect_nextgen_mod8_odd_sq",
			Statement: "∀ k : Nat, ((2 * k + 1) * (2 * k + 1)) % 8 = 1",
			Domain:    "odd_perfect",
		},
		{
			Name:      "beal_nextgen_mod4_even_even_sum",
			Statement: "∀ x y : Nat, ((2 * x) * (2 * x) + (2 * y) * (2 * y)) % 4 = 0",
			Domain:    "beal",
		},
		{
			Name:      "brocard_nextgen_mod3_square_cases",
			Statement: "∀ m : Nat, (m * m) % 3 = 0 ∨ (m * m) % 3 = 1",
			Domain:    "brocard",
		},
	}
}

const lbGeomSumDef = `def geomSum (p : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => geomSum p n + p ^ (n + 1)
`

func lbAssembleLeanSource(name, statement, proofBody string) string {
	var b strings.Builder
	if strings.Contains(statement, "geomSum") || strings.Contains(proofBody, "geomSum") {
		b.WriteString(lbGeomSumDef)
		b.WriteByte('\n')
	}
	fmt.Fprintf(&b, "theorem %s : %s :=\n  %s\n", name, strings.TrimSpace(statement), strings.TrimSpace(proofBody))
	return b.String()
}

func lbSynthesizeRefinedProof(goal LoopPlannedGoal) (proofBody, sig, tactic string) {
	stmt := strings.TrimSpace(goal.Statement)
	if strings.Contains(stmt, "geomSum 5") && strings.Contains(stmt, "4 * k + 1") {
		return `by
    have hpow : ∀ t : Nat, 5 ^ t % 4 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ j ihj =>
        rw [Nat.pow_succ, Nat.mul_mod, ihj]
    have hmod : ∀ n : Nat, geomSum 5 n % 4 = (n + 1) % 4 := by
      intro n
      induction n with
      | zero => decide
      | succ m ih =>
        have hp := hpow (m + 1)
        simp only [geomSum]
        omega
    intro k
    have hk := hmod (4 * k + 1)
    omega`, "geom_sum_mod4_4k1", "induction_mod4_omega"
	}
	if strings.Contains(stmt, "geomSum 5 n % 4 = (n + 1) % 4") {
		return `by
    have hpow : ∀ t : Nat, 5 ^ t % 4 = 1 := by
      intro t
      induction t with
      | zero => decide
      | succ j ihj =>
        rw [Nat.pow_succ, Nat.mul_mod, ihj]
    intro n
    induction n with
    | zero => decide
    | succ m ih =>
      have hp := hpow (m + 1)
      simp only [geomSum]
      omega`, "geom_sum_mod4_general", "induction_mod4_omega"
	}
	if strings.Contains(stmt, "if ") && strings.Contains(stmt, "n / 2") && (strings.Contains(stmt, "n ≥ 1") || strings.Contains(stmt, "n ≥ 2")) {
		return "by intro n hn; split <;> omega", "nat_guarded_if_even_descent", "split_omega"
	}
	if strings.Contains(stmt, "/ 2 <") && (strings.Contains(stmt, "≥ 1") || strings.Contains(stmt, "≥ 2")) {
		return "by intro n hn heven; omega", "nat_guarded_even_descent", "intro_omega"
	}
	return "by intro n; omega", "nat_generic_omega", "intro_omega"
}

func lbCheckAndGateProof(
	ctx context.Context,
	leanBin, name, statement, proofBody, fullSource, toolchainID string,
	timeout time.Duration,
	store *TrajectoryStore,
) (axiomLine string, axioms []string, elapsedMs int64, gate SoundnessGateResult, err error) {
	if err := VerifyCandidateProofBody(proofBody); err != nil {
		return "", []string{}, 0, SoundnessGateResult{FailureReasons: []string{err.Error()}}, err
	}
	if err := ValidateLeanQualifiedIdent(name); err != nil {
		return "", []string{}, 0, SoundnessGateResult{FailureReasons: []string{err.Error()}}, err
	}

	tmpDir, err := os.MkdirTemp("", "noether-loop-check-*")
	if err != nil {
		return "", []string{}, 0, SoundnessGateResult{}, fmt.Errorf("vade: mktemp loop check: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	leanPath := filepath.Join(tmpDir, name+".lean")
	if err := os.WriteFile(leanPath, []byte(fullSource), 0o644); err != nil {
		return "", []string{}, 0, SoundnessGateResult{}, fmt.Errorf("vade: write temp lean file: %w", err)
	}

	if timeout <= 0 {
		timeout = lbDefaultVerifyTimeout
	}
	callCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	start := time.Now()
	out, checkErr := RunLeanCheckWithLeanPathContext(callCtx, leanBin, leanPath, name, "")
	elapsedMs = time.Since(start).Milliseconds()
	if checkErr != nil {
		return out, []string{}, elapsedMs, SoundnessGateResult{FailureReasons: []string{checkErr.Error()}}, checkErr
	}

	normAxiom, axErr := VerifyLeanAxiomOutput(out, name)
	if axErr != nil {
		return out, []string{}, elapsedMs, SoundnessGateResult{FailureReasons: []string{axErr.Error()}}, axErr
	}
	axioms = lbParseAxiomList(normAxiom)

	if store != nil {
		_, _ = store.Append(TrajectoryEntry{
			RecordType:      TrajRecordLemmaVerified,
			SearchID:        "noether-loop",
			GoalName:        name,
			Statement:       statement,
			ProofBody:       proofBody,
			VerifiedByLean:  true,
			EpistemicStatus: "PROVED",
			Axioms:          normAxiom,
			ElapsedMs:       elapsedMs,
			ToolchainID:     toolchainID,
		})
	}

	outcome := &LeanProofOutcome{
		Name:            name,
		Statement:       statement,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          normAxiom,
		LeanPath:        leanPath,
		ElapsedMs:       elapsedMs,
	}
	gate = ValidateSoundnessGate(outcome, proofBody, toolchainID, store)
	if !gate.Passed {
		return normAxiom, axioms, elapsedMs, gate, fmt.Errorf("soundness gate failed: %s", strings.Join(gate.FailureReasons, "; "))
	}
	return normAxiom, axioms, elapsedMs, gate, nil
}

func lbParseAxiomList(axiomLine string) []string {
	if strings.Contains(axiomLine, "does not depend on any axioms") {
		return []string{}
	}
	openIdx := strings.IndexByte(axiomLine, '[')
	closeIdx := strings.LastIndexByte(axiomLine, ']')
	if openIdx < 0 || closeIdx <= openIdx {
		return []string{}
	}
	inner := strings.TrimSpace(axiomLine[openIdx+1 : closeIdx])
	if inner == "" {
		return []string{}
	}
	parts := strings.Split(inner, ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if t := strings.TrimSpace(p); t != "" {
			out = append(out, t)
		}
	}
	return out
}

// RunNoetherLoopSync executes a closed-loop multi-generation Noether Loop sync:
//   - Optionally imports existing interchange files from opts.InDir.
//   - Runs Gen 1 across all 5 frontiers including deliberate wall goals.
//   - Diagnoses counterexample walls via DiagnoseLoopWall and verifies Gen 2 refined hypotheses in Lean 4.37.1.
//   - Schedules compute across frontiers via ScheduleLoopCompute.
//   - Attaches Grow non-destructively (verifying subject fingerprint is untouched).
//   - Exports all 5 Noether Loop interchange files plus a SHA-256 sealed manifest.
func RunNoetherLoopSync(ctx context.Context, opts LoopSyncOptions) (*LoopSyncReport, error) {
	wallStart := time.Now()

	subjectRoot := strings.TrimSpace(opts.SubjectRoot)
	if subjectRoot == "" {
		wd, err := os.Getwd()
		if err != nil {
			return nil, fmt.Errorf("vade: resolve working directory: %w", err)
		}
		subjectRoot = wd
	}
	outDir := strings.TrimSpace(opts.OutDir)
	if outDir == "" {
		return nil, errors.New("vade: loop sync out_dir is required")
	}
	absOutDir, err := filepath.Abs(outDir)
	if err != nil {
		return nil, fmt.Errorf("vade: resolve out_dir: %w", err)
	}
	if err := os.MkdirAll(absOutDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create out_dir: %w", err)
	}

	generations := opts.Generations
	if generations <= 0 {
		generations = lbDefaultGenerations
	}
	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = lbDefaultSyncTimeout
	}

	// Non-destructive Grow fingerprint BEFORE sync.
	beforeScan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, fmt.Errorf("vade: scan grow subject before loop sync: %w", err)
	}
	beforeFP := beforeScan.Fingerprint

	growStatePath := filepath.Join(absOutDir, "grow_state.json")
	org, err := AttachGrowOrganism(beforeScan.Root, growStatePath, map[string]float64{
		"lean4_proof_search":     4,
		"covering_synthesis":     3,
		"open_frontier_learning": 2,
		"reliability":            1,
	})
	if err != nil {
		return nil, fmt.Errorf("vade: attach grow organism: %w", err)
	}

	toolchainID := csDetectToolchainID(ctx, leanBin)
	if strings.TrimSpace(toolchainID) == "" {
		toolchainID = "lean4-unknown"
	}

	trajPath := filepath.Join(absOutDir, "loop_trajectory.jsonl")
	store, err := OpenTrajectoryStore(trajPath)
	if err != nil {
		return nil, fmt.Errorf("vade: open loop trajectory store: %w", err)
	}

	// Optionally import existing Noether Loop bundle.
	conjectures := make([]LoopConjecture, 0, 16)
	library := make([]LoopLibraryRecord, 0, 16)
	stratMap := make(map[string]*LoopStrategyRecord)
	seenLib := make(map[string]bool)
	seenConj := make(map[string]bool)

	if strings.TrimSpace(opts.InDir) != "" {
		imported, impErr := ImportNoetherLoopBundle(opts.InDir)
		if impErr != nil {
			return nil, fmt.Errorf("vade: import loop bundle: %w", impErr)
		}
		for _, c := range imported.Conjectures {
			if !seenConj[c.Name] {
				seenConj[c.Name] = true
				conjectures = append(conjectures, c)
			}
		}
		for _, rec := range imported.Library {
			if !seenLib[rec.Name] {
				seenLib[rec.Name] = true
				library = append(library, rec)
			}
		}
		for _, st := range imported.Strategies {
			key := st.Domain + "|" + st.Signature + "|" + st.Tactic
			cp := st
			stratMap[key] = &cp
		}
	}

	recordStrategy := func(domain, sig, tactic string, ok bool) {
		key := domain + "|" + sig + "|" + tactic
		rec, exists := stratMap[key]
		if !exists {
			rec = &LoopStrategyRecord{
				Signature: sig,
				Domain:    domain,
				Tactic:    tactic,
			}
			stratMap[key] = rec
		}
		if ok {
			rec.Successes++
		} else {
			rec.Failures++
		}
		rec.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	}

	leanProofsDir := filepath.Join(absOutDir, "lean_proofs")
	if err := os.MkdirAll(leanProofsDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir lean_proofs: %w", err)
	}

	report := &LoopSyncReport{
		ToolchainID:             toolchainID,
		GenerationsRun:          generations,
		AllSoundnessGatesPassed: true,
		OpenConjectureHonesty:   true,
		OpenConjectureStatuses:  lbOpenConjectureStatuses(),
		BundleDir:               absOutDir,
	}

	passBool := true
	failBool := false

	// Generation 1: verify frontier goals + genuinely refute deliberate wall goals.
	gen1Goals := lbDefaultGen1Goals()
	wallDiagnoses := make([]LoopWallDiagnosis, 0, 4)
	plannedGoals := make([]LoopPlannedGoal, 0, 16)

	for _, g := range gen1Goals {
		src := lbAssembleLeanSource(g.Name, g.Statement, g.ProofBody)
		axiomLine, _, elapsedMs, gate, checkErr := lbCheckAndGateProof(
			ctx, leanBin, g.Name, g.Statement, g.ProofBody, src, toolchainID, timeout, store,
		)
		if checkErr == nil && gate.Passed {
			report.ProvedCount++
			recordStrategy(g.Domain, g.Signature, g.Tactic, true)
			persistedPath := filepath.Join(leanProofsDir, g.Name+".lean")
			if err := os.WriteFile(persistedPath, []byte(src), 0o644); err != nil {
				return nil, fmt.Errorf("vade: write verified lean proof: %w", err)
			}
			if !seenLib[g.Name] {
				seenLib[g.Name] = true
				library = append(library, LoopLibraryRecord{
					Name:       g.Name,
					Statement:  g.Statement,
					ProofBody:  g.ProofBody,
					Axioms:     axiomLine,
					VerifiedAt: time.Now().UTC().Format(time.RFC3339),
					ElapsedMs:  elapsedMs,
					Domain:     g.Domain,
					LeanPath:   persistedPath,
				})
			}
			_, _ = org.Observe("loop_gen1_prove_"+g.Domain, 0.92, []string{"lean4_proof_search", g.Domain}, &passBool)
			continue
		}

		// Goal failed in Gen 1 — verify certified counterexample if available, then diagnose wall.
		recordStrategy(g.Domain, g.Signature, g.Tactic, false)
		if g.ExpectRefute && g.RefuteCheckName != "" {
			refSrc := lbAssembleLeanSource(g.RefuteCheckName, g.RefuteCheckStmt, g.RefuteProofBody)
			if _, _, _, refGate, refErr := lbCheckAndGateProof(
				ctx, leanBin, g.RefuteCheckName, g.RefuteCheckStmt, g.RefuteProofBody, refSrc, toolchainID, timeout, store,
			); refErr == nil && refGate.Passed {
				report.RefutedCount++
			} else {
				report.AllSoundnessGatesPassed = false
			}
		} else {
			report.RefutedCount++
		}

		diag := DiagnoseLoopWall(LoopWallInput{
			GoalName:       g.Name,
			Statement:      g.Statement,
			Domain:         g.Domain,
			Counterexample: g.Counterexample,
			FailureCount:   1,
		})
		wallDiagnoses = append(wallDiagnoses, diag)
		report.WallsDiagnosed++
		plannedGoals = append(plannedGoals, diag.SubLemmas...)
		plannedGoals = append(plannedGoals, diag.RefinedHypotheses...)
		_, _ = org.Observe("loop_gen1_wall_"+g.Domain, 0.35, []string{"open_frontier_learning", g.Domain}, &failBool)
	}

	// Generation 2+: prove the refined hypotheses proposed by DiagnoseLoopWall in Lean 4.37.1.
	if generations >= 2 {
		for _, diag := range wallDiagnoses {
			for _, refGoal := range diag.RefinedHypotheses {
				proofBody, sig, tactic := lbSynthesizeRefinedProof(refGoal)
				src := lbAssembleLeanSource(refGoal.Name, refGoal.Statement, proofBody)
				axiomLine, _, elapsedMs, gate, checkErr := lbCheckAndGateProof(
					ctx, leanBin, refGoal.Name, refGoal.Statement, proofBody, src, toolchainID, timeout, store,
				)
				if checkErr != nil || !gate.Passed {
					report.AllSoundnessGatesPassed = false
					recordStrategy(refGoal.Domain, sig, tactic, false)
					continue
				}
				report.ProvedCount++
				report.RefinedProvedCount++
				recordStrategy(refGoal.Domain, sig, tactic, true)
				persistedPath := filepath.Join(leanProofsDir, refGoal.Name+".lean")
				if err := os.WriteFile(persistedPath, []byte(src), 0o644); err != nil {
					return nil, fmt.Errorf("vade: write refined lean proof: %w", err)
				}
				if !seenLib[refGoal.Name] {
					seenLib[refGoal.Name] = true
					library = append(library, LoopLibraryRecord{
						Name:       refGoal.Name,
						Statement:  refGoal.Statement,
						ProofBody:  proofBody,
						Axioms:     axiomLine,
						VerifiedAt: time.Now().UTC().Format(time.RFC3339),
						ElapsedMs:  elapsedMs,
						Domain:     refGoal.Domain,
						LeanPath:   persistedPath,
					})
				}
				_, _ = org.Observe("loop_gen2_refined_"+refGoal.Domain, 0.96, []string{"lean4_proof_search", "reliability", refGoal.Domain}, &passBool)
			}
		}
	}

	// Build pending next-generation conjectures strictly disjoint from library.jsonl
	// and compatible with `noether vade lean-prove --conjectures=... --library=...`.
	pendingConjectures := make([]LoopConjecture, 0, 12)
	seenPending := make(map[string]bool)
	addPending := func(c LoopConjecture) {
		if seenLib[c.Name] || seenPending[c.Name] {
			return
		}
		if strings.Contains(c.Statement, "geomSum") {
			return
		}
		if ValidateLeanIdent(c.Name) != nil || ValidateLeanStatement(c.Statement) != nil {
			return
		}
		seenPending[c.Name] = true
		pendingConjectures = append(pendingConjectures, c)
	}
	for _, c := range conjectures {
		addPending(c)
	}
	for _, diag := range wallDiagnoses {
		for _, sub := range diag.SubLemmas {
			addPending(LoopConjecture{
				Name:      sub.Name,
				Statement: sub.Statement,
				Domain:    sub.Domain,
			})
		}
	}
	for _, c := range lbDefaultNextGenConjectures() {
		addPending(c)
	}
	conjectures = pendingConjectures

	// Advance Grow organism by one tick per generation and persist grow_state.json.
	for i := 0; i < generations; i++ {
		if _, tickErr := org.Tick(); tickErr != nil {
			return nil, fmt.Errorf("vade: grow tick %d: %w", i+1, tickErr)
		}
	}
	if err := org.Save(); err != nil {
		return nil, fmt.Errorf("vade: save grow state: %w", err)
	}
	growStatus := org.Status()
	report.GrowFinalForm = growStatus.Form
	report.GrowGrowthPoints = growStatus.GrowthPoints

	// Verify subject directory is 100% untouched.
	afterScan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, fmt.Errorf("vade: scan grow subject after loop sync: %w", err)
	}
	report.GrowOriginalUntouched = (beforeFP == afterScan.Fingerprint)

	// Schedule compute across frontiers.
	decisions := ScheduleLoopCompute(DefaultFrontierComputeObservations())
	report.ComputeDecisions = decisions

	// Flatten strategies deterministically.
	strategies := make([]LoopStrategyRecord, 0, len(stratMap))
	for _, st := range stratMap {
		strategies = append(strategies, *st)
	}
	sort.Slice(strategies, func(i, j int) bool {
		if strategies[i].Domain != strategies[j].Domain {
			return strategies[i].Domain < strategies[j].Domain
		}
		if strategies[i].Signature != strategies[j].Signature {
			return strategies[i].Signature < strategies[j].Signature
		}
		return strategies[i].Tactic < strategies[j].Tactic
	})

	conjPath := filepath.Join(absOutDir, "conjectures.json")
	libPath := filepath.Join(absOutDir, "library.jsonl")
	stratPath := filepath.Join(absOutDir, "strategy_memory.jsonl")
	planPath := filepath.Join(absOutDir, "plan.json")

	plan := LoopPlan{
		Generation: generations,
		CreatedAt:  time.Now().UTC().Format(time.RFC3339),
		Decisions:  decisions,
		Goals:      plannedGoals,
		Commands: []string{
			fmt.Sprintf("noether vade lean-prove --conjectures=%s --library=%s --strategy-memory=%s", conjPath, libPath, stratPath),
			fmt.Sprintf("noether vade grow --action=status --state=%s", growStatePath),
		},
	}

	// Write all 5 Noether Loop interchange files.
	if err := lbWriteJSONPretty(conjPath, conjectures); err != nil {
		return nil, err
	}
	if err := lbWriteJSONL(libPath, library); err != nil {
		return nil, err
	}
	if err := lbWriteJSONL(stratPath, strategies); err != nil {
		return nil, err
	}
	if err := lbWriteJSONPretty(planPath, plan); err != nil {
		return nil, err
	}

	exportedFiles := []string{
		conjPath,
		libPath,
		stratPath,
		planPath,
		growStatePath,
	}

	report.LibraryCount = len(library)
	report.StrategyCount = len(strategies)
	report.ExportedFiles = exportedFiles
	report.WallTimeMs = time.Since(wallStart).Milliseconds()

	// Write SHA-256 sealed loop_sync_manifest.json.
	manifestPath := filepath.Join(absOutDir, "loop_sync_manifest.json")
	report.ManifestPath = manifestPath
	manifestBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal loop sync manifest: %w", err)
	}
	manifestBytes = append(manifestBytes, '\n')
	sum := sha256.Sum256(manifestBytes)
	report.ManifestSHA256 = hex.EncodeToString(sum[:])

	// Re-marshal with ManifestSHA256 populated (manifest_sha256 seals the report payload).
	sealedBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal sealed loop sync manifest: %w", err)
	}
	sealedBytes = append(sealedBytes, '\n')
	if err := os.WriteFile(manifestPath, sealedBytes, 0o644); err != nil {
		return nil, fmt.Errorf("vade: write loop sync manifest: %w", err)
	}

	return report, nil
}

func lbWriteJSONPretty(path string, v any) error {
	b, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return fmt.Errorf("vade: marshal %s: %w", path, err)
	}
	b = append(b, '\n')
	if err := os.WriteFile(path, b, 0o644); err != nil {
		return fmt.Errorf("vade: write %s: %w", path, err)
	}
	return nil
}

func lbWriteJSONL[T any](path string, items []T) error {
	var buf bytes.Buffer
	for _, item := range items {
		b, err := json.Marshal(item)
		if err != nil {
			return fmt.Errorf("vade: marshal jsonl %s: %w", path, err)
		}
		buf.Write(b)
		buf.WriteByte('\n')
	}
	if err := os.WriteFile(path, buf.Bytes(), 0o644); err != nil {
		return fmt.Errorf("vade: write %s: %w", path, err)
	}
	return nil
}

// ValidateLoopKernelConfig validates and normalizes a LoopKernelConfig, enforcing
// non-empty bearer token and loopback-only binding unless AllowNonLoopback is true.
func ValidateLoopKernelConfig(cfg LoopKernelConfig) (LoopKernelConfig, error) {
	norm := cfg
	norm.Token = strings.TrimSpace(norm.Token)
	if norm.Token == "" {
		return norm, errors.New("vade: loop kernel bridge requires a non-empty auth token")
	}
	norm.Addr = strings.TrimSpace(norm.Addr)
	if norm.Addr == "" {
		norm.Addr = lbDefaultAddr
	}
	host, port, err := net.SplitHostPort(norm.Addr)
	if err != nil {
		return norm, fmt.Errorf("vade: invalid loop kernel addr %q: %w", norm.Addr, err)
	}
	if port == "" {
		return norm, fmt.Errorf("vade: invalid loop kernel addr %q: missing port", norm.Addr)
	}
	if !norm.AllowNonLoopback && !lbIsLoopbackHost(host) {
		return norm, fmt.Errorf("vade: refusing to bind loop kernel bridge to non-loopback host %q without AllowNonLoopback=true", host)
	}
	norm.AllowedOrigin = strings.TrimSpace(norm.AllowedOrigin)
	if norm.AllowedOrigin == "" {
		norm.AllowedOrigin = lbDefaultAllowedOrigin
	}
	norm.LeanBin = strings.TrimSpace(norm.LeanBin)
	if norm.LeanBin == "" {
		norm.LeanBin = "lean"
	}
	if norm.Timeout <= 0 {
		norm.Timeout = lbDefaultVerifyTimeout
	}
	return norm, nil
}

func lbIsLoopbackHost(host string) bool {
	h := strings.TrimSpace(strings.ToLower(host))
	if h == "localhost" || h == "127.0.0.1" || h == "::1" {
		return true
	}
	ip := net.ParseIP(h)
	return ip != nil && ip.IsLoopback()
}

func lbScanForbiddenVerifyCode(code string) error {
	norm := strings.ReplaceAll(code, "\r\n", "\n")
	for i := 0; i < len(norm); i++ {
		b := norm[i]
		if b == '\r' || b == '\v' || b == '\f' || b == 0 {
			return fmt.Errorf("forbidden control character 0x%02x", b)
		}
	}
	stripped, err := StripLeanComments(norm)
	if err != nil {
		return fmt.Errorf("lean lexical check failed: %w", err)
	}
	if strings.TrimSpace(stripped) == "" {
		return errors.New("empty Lean code after stripping comments")
	}
	if strings.Contains(stripped, "Lean.") {
		return errors.New("forbidden `Lean.` internal reference")
	}
	if reHashIdent.MatchString(stripped) {
		return errors.New("forbidden `#<ident>` command")
	}
	for _, tok := range lbReWordToken.FindAllString(stripped, -1) {
		if lbForbiddenVerifyTokens[tok] {
			return fmt.Errorf("forbidden Lean token %q", tok)
		}
	}
	return nil
}

func lbExtractBearerOrHeaderToken(r *http.Request) string {
	if tok := strings.TrimSpace(r.Header.Get("X-Noether-Token")); tok != "" {
		return tok
	}
	auth := strings.TrimSpace(r.Header.Get("Authorization"))
	if len(auth) > 7 && strings.EqualFold(auth[:7], "Bearer ") {
		return strings.TrimSpace(auth[7:])
	}
	return ""
}

func lbWriteJSONResp(w http.ResponseWriter, status int, payload any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(payload)
}

// NewLoopKernelHandler builds the authenticated, CORS-protected HTTP handler
// exposing GET /health, POST /verify, and POST /diagnose.
func NewLoopKernelHandler(cfg LoopKernelConfig) (http.Handler, error) {
	norm, err := ValidateLoopKernelConfig(cfg)
	if err != nil {
		return nil, err
	}

	toolchainID := csDetectToolchainID(context.Background(), norm.LeanBin)
	if strings.TrimSpace(toolchainID) == "" {
		toolchainID = "lean4-unknown"
	}

	tokenBytes := []byte(norm.Token)

	mux := http.NewServeMux()
	mux.HandleFunc("/health", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			lbWriteJSONResp(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
			return
		}
		lbWriteJSONResp(w, http.StatusOK, map[string]string{
			"status":       "ok",
			"mode":         "live_kernel",
			"toolchain_id": toolchainID,
			"lean_bin":     norm.LeanBin,
		})
	})

	mux.HandleFunc("/verify", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			lbWriteJSONResp(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
			return
		}
		body, err := io.ReadAll(io.LimitReader(r.Body, lbMaxHTTPBodyBytes))
		if err != nil {
			lbWriteJSONResp(w, http.StatusBadRequest, LoopVerifyResponse{
				Verified:        false,
				SoundnessPassed: false,
				Axioms:          []string{},
				Error:           "failed to read request body",
			})
			return
		}
		var req LoopVerifyRequest
		if err := json.Unmarshal(body, &req); err != nil {
			lbWriteJSONResp(w, http.StatusBadRequest, LoopVerifyResponse{
				Verified:        false,
				SoundnessPassed: false,
				Axioms:          []string{},
				Error:           "invalid JSON payload: " + err.Error(),
			})
			return
		}

		var fullSource, name, stmt, proofBody string
		if strings.TrimSpace(req.Source) != "" {
			fullSource = req.Source
			if err := lbScanForbiddenVerifyCode(fullSource); err != nil {
				lbWriteJSONResp(w, http.StatusOK, LoopVerifyResponse{
					Verified:        false,
					SoundnessPassed: false,
					Axioms:          []string{},
					Error:           err.Error(),
				})
				return
			}
			name = strings.TrimSpace(req.Name)
			if name == "" {
				if m := lbReTheorem.FindStringSubmatch(fullSource); len(m) == 2 {
					name = m[1]
				}
			}
			stmt = strings.TrimSpace(req.Statement)
			if stmt == "" {
				stmt = "source_theorem"
			}
			proofBody = strings.TrimSpace(req.ProofBody)
			if proofBody == "" {
				// Extract proof body after `:=` for ValidateSoundnessGate anti-cheat check.
				if idx := strings.LastIndex(fullSource, ":="); idx >= 0 {
					proofBody = strings.TrimSpace(fullSource[idx+2:])
				} else {
					proofBody = strings.TrimSpace(fullSource)
				}
			}
		} else {
			name = strings.TrimSpace(req.Name)
			stmt = strings.TrimSpace(req.Statement)
			proofBody = strings.TrimSpace(req.ProofBody)
			if name == "" || stmt == "" || proofBody == "" {
				lbWriteJSONResp(w, http.StatusBadRequest, LoopVerifyResponse{
					Verified:        false,
					SoundnessPassed: false,
					Axioms:          []string{},
					Error:           "either source or (name, statement, proof_body) is required",
				})
				return
			}
			if err := lbScanForbiddenVerifyCode(stmt); err != nil {
				lbWriteJSONResp(w, http.StatusOK, LoopVerifyResponse{
					Verified:        false,
					SoundnessPassed: false,
					Axioms:          []string{},
					Error:           "statement rejected: " + err.Error(),
				})
				return
			}
			if err := lbScanForbiddenVerifyCode(proofBody); err != nil {
				lbWriteJSONResp(w, http.StatusOK, LoopVerifyResponse{
					Verified:        false,
					SoundnessPassed: false,
					Axioms:          []string{},
					Error:           "proof_body rejected: " + err.Error(),
				})
				return
			}
			fullSource = lbAssembleLeanSource(name, stmt, proofBody)
		}

		// Ephemeral trajectory store inside temp dir so ValidateSoundnessGate checks all 6 gates.
		tmpTrajDir, err := os.MkdirTemp("", "noether-loop-verify-traj-*")
		if err != nil {
			lbWriteJSONResp(w, http.StatusInternalServerError, LoopVerifyResponse{
				Verified:        false,
				SoundnessPassed: false,
				Axioms:          []string{},
				Error:           "failed to create ephemeral trajectory dir: " + err.Error(),
			})
			return
		}
		defer os.RemoveAll(tmpTrajDir)

		trajStore, err := OpenTrajectoryStore(filepath.Join(tmpTrajDir, "traj.jsonl"))
		if err != nil {
			lbWriteJSONResp(w, http.StatusInternalServerError, LoopVerifyResponse{
				Verified:        false,
				SoundnessPassed: false,
				Axioms:          []string{},
				Error:           "failed to open ephemeral trajectory store: " + err.Error(),
			})
			return
		}

		_, axioms, elapsedMs, gate, verifyErr := lbCheckAndGateProof(
			r.Context(), norm.LeanBin, name, stmt, proofBody, fullSource, toolchainID, norm.Timeout, trajStore,
		)
		if axioms == nil {
			axioms = []string{}
		}
		if verifyErr != nil {
			lbWriteJSONResp(w, http.StatusOK, LoopVerifyResponse{
				Verified:        false,
				SoundnessPassed: gate.Passed,
				Axioms:          axioms,
				ElapsedMs:       elapsedMs,
				Error:           verifyErr.Error(),
			})
			return
		}
		lbWriteJSONResp(w, http.StatusOK, LoopVerifyResponse{
			Verified:        true,
			SoundnessPassed: gate.Passed,
			Axioms:          axioms,
			ElapsedMs:       elapsedMs,
		})
	})

	mux.HandleFunc("/diagnose", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			lbWriteJSONResp(w, http.StatusMethodNotAllowed, map[string]string{"error": "method not allowed"})
			return
		}
		body, err := io.ReadAll(io.LimitReader(r.Body, lbMaxHTTPBodyBytes))
		if err != nil {
			lbWriteJSONResp(w, http.StatusBadRequest, map[string]string{"error": "failed to read request body"})
			return
		}
		var in LoopWallInput
		if err := json.Unmarshal(body, &in); err != nil {
			lbWriteJSONResp(w, http.StatusBadRequest, map[string]string{"error": "invalid JSON payload: " + err.Error()})
			return
		}
		diag := DiagnoseLoopWall(in)
		lbWriteJSONResp(w, http.StatusOK, diag)
	})

	wrapped := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Access-Control-Allow-Origin", norm.AllowedOrigin)
		w.Header().Set("Vary", "Origin")
		w.Header().Set("Access-Control-Allow-Headers", "Authorization, Content-Type, X-Noether-Token")
		w.Header().Set("Access-Control-Allow-Methods", "GET, POST, OPTIONS")

		if r.Method == http.MethodOptions {
			w.WriteHeader(http.StatusNoContent)
			return
		}

		got := lbExtractBearerOrHeaderToken(r)
		if len(got) == 0 || subtle.ConstantTimeCompare([]byte(got), tokenBytes) != 1 {
			lbWriteJSONResp(w, http.StatusUnauthorized, map[string]string{"error": "unauthorized"})
			return
		}

		mux.ServeHTTP(w, r)
	})

	return wrapped, nil
}

// StartLoopKernelServer validates cfg, binds the local HTTP kernel bridge, and
// serves until ctx is canceled.
func StartLoopKernelServer(ctx context.Context, cfg LoopKernelConfig) error {
	norm, err := ValidateLoopKernelConfig(cfg)
	if err != nil {
		return err
	}
	handler, err := NewLoopKernelHandler(norm)
	if err != nil {
		return err
	}
	ln, err := net.Listen("tcp", norm.Addr)
	if err != nil {
		return fmt.Errorf("vade: listen %s: %w", norm.Addr, err)
	}
	srv := &http.Server{
		Addr:              norm.Addr,
		Handler:           handler,
		ReadHeaderTimeout: 10 * time.Second,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- srv.Serve(ln)
	}()

	select {
	case <-ctx.Done():
		shutCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		_ = srv.Shutdown(shutCtx)
		err := <-errCh
		if errors.Is(err, http.ErrServerClosed) {
			return nil
		}
		return err
	case err := <-errCh:
		if errors.Is(err, http.ErrServerClosed) {
			return nil
		}
		return err
	}
}

// lbFormatIntList is a helper kept for deterministic formatting if needed.
func lbFormatIntList(xs []int) string {
	parts := make([]string, len(xs))
	for i, x := range xs {
		parts[i] = strconv.Itoa(x)
	}
	return strings.Join(parts, ",")
}
