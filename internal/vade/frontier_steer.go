package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	fsOpenUnsolvedStatus   = "OPEN_UNSOLVED"
	fsDefaultESBaseModulus = 840
	fsDefaultCollatzBits   = 13
	fsMaxCollatzBits       = 16
	fsDefaultOutDir        = "discoveries/lean_steer"
	fsDefaultTimeout       = 180 * time.Second
	fsBaselineCollatz10    = 960.0 / 1024.0
)

// FrontierSteerOptions configures the goal-steered Grow frontier push campaign.
type FrontierSteerOptions struct {
	SubjectRoot string        `json:"subject_root"`
	OutDir      string        `json:"out_dir"`
	LeanBin     string        `json:"lean_bin"`
	LakeDir     string        `json:"lake_dir"`
	CollatzBits int           `json:"collatz_bits"`
	VerifyLean  bool          `json:"verify_lean"`
	Timeout     time.Duration `json:"timeout"`
}

// ExtendedESModulusReport summarizes the CRT-extended Mordell Erdős–Straus covering
// modulo 840 * 11 * 19 * 23 = 4,037,880.
type ExtendedESModulusReport struct {
	BaseModulus         int      `json:"base_modulus"`
	ExtendedModulus     int      `json:"extended_modulus"`
	ExtendedPrimes      []int    `json:"extended_primes"`
	CoveredCount        int      `json:"covered_count"`
	UncoveredCount      int      `json:"uncovered_count"`
	Density             float64  `json:"density"`
	BaseDensity         float64  `json:"base_density"`
	DensityGain         float64  `json:"density_gain"`
	HardReductionPct    float64  `json:"hard_reduction_pct"`
	LeanModulePath      string   `json:"lean_module_path"`
	LeanVerified        bool     `json:"lean_verified"`
	SoundnessGatePassed bool     `json:"soundness_gate_passed"`
	Axioms              []string `json:"axioms"`
	ConjectureStatus    string   `json:"conjecture_status"`
}

// FrontierSteerReport captures the complete verified metrics of a goal-steered
// frontier push run driven through Noether's non-destructive Grow organism shell.
type FrontierSteerReport struct {
	ToolchainID                  string                       `json:"toolchain_id"`
	SubstrateManifestHash        string                       `json:"substrate_manifest_hash"`
	SubstrateDeclCount           int                          `json:"substrate_decl_count"`
	SubstrateSmokePassed         bool                         `json:"substrate_smoke_passed"`
	ErdosStrausBase              *ErdosStrausCoveringReport   `json:"erdos_straus_base,omitempty"`
	ErdosStrausExtended          *ExtendedESModulusReport     `json:"erdos_straus_extended,omitempty"`
	CollatzBaselineBits10Density float64                      `json:"collatz_baseline_bits10_density"`
	CollatzExtended              *CollatzTerrasCoveringReport `json:"collatz_extended,omitempty"`
	CollatzHardReductionPct      float64                      `json:"collatz_hard_reduction_pct"`
	GrowFinalForm                string                       `json:"grow_final_form"`
	GrowMetamorphoses            int                          `json:"grow_metamorphoses"`
	GrowGrowthPoints             float64                      `json:"grow_growth_points"`
	GrowOriginalUntouched        bool                         `json:"grow_original_untouched"`
	GrowDashboardPath            string                       `json:"grow_dashboard_path"`
	GrowStatePath                string                       `json:"grow_state_path"`
	AllSoundnessGatesPassed      bool                         `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty        bool                         `json:"open_conjecture_honesty"`
	OpenConjectureStatuses       map[string]string            `json:"open_conjecture_statuses"`
	ManifestPath                 string                       `json:"manifest_path"`
	ManifestSHA256               string                       `json:"manifest_sha256"`
	ReportMDPath                 string                       `json:"report_md_path"`
	WallTimeMs                   int64                        `json:"wall_time_ms"`
}

type fsMordellPrimeFamily struct {
	prime       int
	b           int
	zeroX       int
	zeroY       int
	zeroZ       int
	divisors    [][2]int // (d, e) with d * e == b
	coveredRes  []int
	uncoveredNo int
}

func fsMordellFamilies() []fsMordellPrimeFamily {
	return []fsMordellPrimeFamily{
		{
			prime:       11,
			b:           3,
			zeroX:       4,
			zeroY:       11,
			zeroZ:       44,
			divisors:    [][2]int{{3, 1}, {1, 3}},
			coveredRes:  []int{0, 8, 10},
			uncoveredNo: 8,
		},
		{
			prime:       19,
			b:           5,
			zeroX:       5,
			zeroY:       100,
			zeroZ:       1900,
			divisors:    [][2]int{{5, 1}, {1, 5}},
			coveredRes:  []int{0, 14, 18},
			uncoveredNo: 16,
		},
		{
			prime:       23,
			b:           6,
			zeroX:       6,
			zeroY:       276,
			zeroZ:       276,
			divisors:    [][2]int{{6, 1}, {3, 2}, {2, 3}, {1, 6}},
			coveredRes:  []int{0, 17, 20, 21, 22},
			uncoveredNo: 18,
		},
	}
}

func fsGCD(a, b int64) int64 {
	var ga, gb, g big.Int
	ga.SetInt64(a)
	gb.SetInt64(b)
	g.GCD(nil, nil, &ga, &gb)
	return g.Int64()
}

func fsValidateMordellFamily(fam fsMordellPrimeFamily) error {
	if 4*fam.b-1 != fam.prime {
		return fmt.Errorf("vade: invalid mordell prime relation for p=%d, b=%d", fam.prime, fam.b)
	}
	lhs := int64(4) * int64(fam.zeroX) * int64(fam.zeroY) * int64(fam.zeroZ)
	rhs := int64(fam.prime) * (int64(fam.zeroY)*int64(fam.zeroZ) + int64(fam.zeroX)*int64(fam.zeroZ) + int64(fam.zeroX)*int64(fam.zeroY))
	if fam.zeroX < 1 || fam.zeroY < 1 || fam.zeroZ < 1 || lhs != rhs {
		return fmt.Errorf("vade: invalid base decomposition for p=%d", fam.prime)
	}
	seen := map[int]bool{0: true}
	for _, de := range fam.divisors {
		d, e := de[0], de[1]
		if d < 1 || e < 1 || d*e != fam.b || d >= fam.prime {
			return fmt.Errorf("vade: invalid divisor pair (%d, %d) for p=%d, b=%d", d, e, fam.prime, fam.b)
		}
		seen[fam.prime-d] = true
	}
	if len(seen) != len(fam.coveredRes) {
		return fmt.Errorf("vade: residue count mismatch for p=%d: got %d, want %d", fam.prime, len(seen), len(fam.coveredRes))
	}
	for _, r := range fam.coveredRes {
		if !seen[r] {
			return fmt.Errorf("vade: residue %d mod %d not derived from divisors", r, fam.prime)
		}
	}
	if fam.prime-len(seen) != fam.uncoveredNo {
		return fmt.Errorf("vade: uncovered count mismatch for p=%d", fam.prime)
	}
	return nil
}

func fsEmitExtendedMordellLean(baseSelected []csESIdentitySpec, baseUncovered []int, fams []fsMordellPrimeFamily, extMod, extUncovered, extCovered int) (string, string) {
	var b strings.Builder
	b.WriteString("namespace NoetherFrontierSteer.MordellExtended\n\n")
	b.WriteString("def ErdosStraus (n : Nat) : Prop :=\n")
	b.WriteString("  ∃ x y z : Nat, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧\n")
	b.WriteString("    4 * x * y * z = n * (y * z + x * z + x * y)\n\n")

	b.WriteString("theorem es_mul {d k : Nat} (hd : ErdosStraus d) (hk : k ≥ 1) : ErdosStraus (k * d) := by\n")
	b.WriteString("  rcases hd with ⟨x, y, z, hx, hy, hz, h⟩\n")
	b.WriteString("  refine ⟨k * x, k * y, k * z,\n")
	b.WriteString("    Nat.mul_pos (by omega) (by omega),\n")
	b.WriteString("    Nat.mul_pos (by omega) (by omega),\n")
	b.WriteString("    Nat.mul_pos (by omega) (by omega), ?_⟩\n")
	b.WriteString("  grind\n\n")

	b.WriteString("theorem erdos_straus_mul (p k : Nat) (hk : k ≥ 1) (hp : ErdosStraus p) :\n")
	b.WriteString("    ErdosStraus (p * k) := by\n")
	b.WriteString("  rw [Nat.mul_comm]\n")
	b.WriteString("  exact es_mul hp hk\n\n")

	b.WriteString("theorem erdos_straus_mordell_family (b d e q : Nat)\n")
	b.WriteString("    (hb : b = d * e) (hd : d ≥ 1) (he : e ≥ 1) (hq : q ≥ 1)\n")
	b.WriteString("    (hn : (4 * b - 1) * q ≥ d + 1) :\n")
	b.WriteString("    ErdosStraus ((4 * b - 1) * q - d) := by\n")
	b.WriteString("  have hb_pos : b ≥ 1 := by\n")
	b.WriteString("    rw [hb]\n")
	b.WriteString("    exact Nat.mul_pos hd he\n")
	b.WriteString("  let n := (4 * b - 1) * q - d\n")
	b.WriteString("  have hn_pos : n ≥ 1 := by omega\n")
	b.WriteString("  have hsum : n + q + d = 4 * b * q := by\n")
	b.WriteString("    have h4b : 4 * b - 1 + 1 = 4 * b := by omega\n")
	b.WriteString("    have hmul : (4 * b - 1) * q + q = 4 * b * q := by\n")
	b.WriteString("      calc (4 * b - 1) * q + q\n")
	b.WriteString("          = (4 * b - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]\n")
	b.WriteString("        _ = 4 * b * q := by rw [h4b]\n")
	b.WriteString("    omega\n")
	b.WriteString("  refine ⟨b * q, b * n, e * q * n,\n")
	b.WriteString("    Nat.mul_pos hb_pos hq,\n")
	b.WriteString("    Nat.mul_pos hb_pos hn_pos,\n")
	b.WriteString("    Nat.mul_pos (Nat.mul_pos he hq) hn_pos, ?_⟩\n")
	b.WriteString("  rw [hb] at hsum ⊢\n")
	b.WriteString("  grind\n\n")

	b.WriteString("private theorem es_mordell_residue (b d e p n : Nat)\n")
	b.WriteString("    (hb : b = d * e) (hd : d ≥ 1) (he : e ≥ 1)\n")
	b.WriteString("    (hp : p = 4 * b - 1) (hd_lt : d < p)\n")
	b.WriteString("    (_hn : n ≥ p - d) (hmod : n % p = p - d) :\n")
	b.WriteString("    ErdosStraus n := by\n")
	b.WriteString("  let q := n / p + 1\n")
	b.WriteString("  have hq : q ≥ 1 := Nat.succ_pos (n / p)\n")
	b.WriteString("  have hnp : p * q ≥ d + 1 := by\n")
	b.WriteString("    have hle : p ≤ p * q := Nat.le_mul_of_pos_right p hq\n")
	b.WriteString("    omega\n")
	b.WriteString("  have heq : n = p * q - d := by\n")
	b.WriteString("    have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm\n")
	b.WriteString("    have hmul : p * q = p * (n / p) + p := by\n")
	b.WriteString("      dsimp only [q]\n")
	b.WriteString("      rw [Nat.mul_add, Nat.mul_one]\n")
	b.WriteString("    omega\n")
	b.WriteString("  rw [heq, hp]\n")
	b.WriteString("  exact erdos_straus_mordell_family b d e q hb hd he hq (by rw [← hp]; exact hnp)\n\n")

	// Emit base mod-840 covering identities reusing csCandidateESIdentities().
	for _, spec := range baseSelected {
		fmt.Fprintf(&b, "theorem %s (n : Nat) (hn : n ≥ %d) (hmod : n %% %d = %d) : ErdosStraus n := by\n",
			spec.name, spec.minN, spec.modulus, spec.residue)
		fmt.Fprintf(&b, "  let k : Nat := (n - %d) / %d\n", spec.base, spec.modulus)
		fmt.Fprintf(&b, "  have hnk : n = %d * k + %d := by omega\n", spec.modulus, spec.base)
		fmt.Fprintf(&b, "  rw [hnk]\n")
		fmt.Fprintf(&b, "  refine ⟨%s, %s, %s, ?_, ?_, ?_, ?_⟩\n", spec.xExpr, spec.yExpr, spec.zExpr)
		b.WriteString("  · grind\n")
		b.WriteString("  · grind\n")
		b.WriteString("  · grind\n")
		b.WriteString("  · grind\n\n")
	}

	boolParts := make([]string, 0, len(baseSelected)+len(baseUncovered))
	for _, spec := range baseSelected {
		boolParts = append(boolParts, fmt.Sprintf("(r %% %d == %d)", spec.modulus, spec.residue))
	}
	for _, r := range baseUncovered {
		boolParts = append(boolParts, fmt.Sprintf("(r == %d)", r))
	}
	depth := 1
	for (1 << depth) < fsDefaultESBaseModulus {
		depth++
	}
	b.WriteString("def checkTree (f : Nat → Bool) : Nat → Nat → Bool\n")
	b.WriteString("  | 0, lo => f lo\n")
	b.WriteString("  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)\n\n")
	b.WriteString("theorem checkTree_sound (f : Nat → Bool) :\n")
	b.WriteString("    ∀ d lo r, checkTree f d lo = true → lo ≤ r → r < lo + 2 ^ d → f r = true := by\n")
	b.WriteString("  intro d\n")
	b.WriteString("  induction d with\n")
	b.WriteString("  | zero =>\n")
	b.WriteString("    intro lo r hcheck hlo hhi\n")
	b.WriteString("    have : r = lo := by omega\n")
	b.WriteString("    subst this\n")
	b.WriteString("    exact hcheck\n")
	b.WriteString("  | succ d ih =>\n")
	b.WriteString("    intro lo r hcheck hlo hhi\n")
	b.WriteString("    simp only [checkTree, Bool.and_eq_true] at hcheck\n")
	b.WriteString("    rw [Nat.pow_succ] at hhi\n")
	b.WriteString("    by_cases hlt : r < lo + 2 ^ d\n")
	b.WriteString("    · exact ih lo r hcheck.1 hlo hlt\n")
	b.WriteString("    · exact ih (lo + 2 ^ d) r hcheck.2 (by omega) (by omega)\n\n")
	fmt.Fprintf(&b, "def esCoveredOrHard (r : Nat) : Bool :=\n  %s\n\n", strings.Join(boolParts, " || "))
	fmt.Fprintf(&b, "def esCoveredOrOOB (r : Nat) : Bool :=\n  (r >= %d) || esCoveredOrHard r\n\n", fsDefaultESBaseModulus)
	fmt.Fprintf(&b, "theorem esCoveredOrOOB_all : checkTree esCoveredOrOOB %d 0 = true := by\n  decide\n\n", depth)

	baseResParts := make([]string, len(baseUncovered))
	for i, r := range baseUncovered {
		baseResParts[i] = fmt.Sprintf("n %% %d ≠ %d", fsDefaultESBaseModulus, r)
	}
	baseResCond := strings.Join(baseResParts, " ∧ ")
	fmt.Fprintf(&b, "theorem erdos_straus_834_of_840 (n : Nat) (hn : n ≥ 2)\n")
	fmt.Fprintf(&b, "    (hres : %s) : ErdosStraus n := by\n", baseResCond)

	distinctMods := make([]int, 0, len(baseSelected))
	seenMod := make(map[int]bool, len(baseSelected))
	for _, spec := range baseSelected {
		if !seenMod[spec.modulus] {
			seenMod[spec.modulus] = true
			distinctMods = append(distinctMods, spec.modulus)
		}
	}
	for _, spec := range baseSelected {
		fmt.Fprintf(&b, "  if h_%s : n %% %d = %d then\n", spec.name, spec.modulus, spec.residue)
		fmt.Fprintf(&b, "    exact %s n (by omega) h_%s\n", spec.name, spec.name)
		fmt.Fprintf(&b, "  else\n")
	}
	b.WriteString("    exfalso\n")
	fmt.Fprintf(&b, "    have hcheck := checkTree_sound esCoveredOrOOB %d 0 (n %% %d) esCoveredOrOOB_all (Nat.zero_le _) (by omega)\n", depth, fsDefaultESBaseModulus)
	for _, m := range distinctMods {
		fmt.Fprintf(&b, "    have hd_mod%d : (n %% %d) %% %d = n %% %d := Nat.mod_mod_of_dvd n (by decide)\n",
			m, fsDefaultESBaseModulus, m, m)
	}
	b.WriteString("    simp only [esCoveredOrOOB, esCoveredOrHard, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq")
	for _, m := range distinctMods {
		fmt.Fprintf(&b, ", hd_mod%d", m)
	}
	b.WriteString("] at hcheck\n")
	b.WriteString("    omega\n\n")

	// Emit concrete Mordell prime family lemmas for p = 11, 19, 23.
	for _, fam := range fams {
		fmt.Fprintf(&b, "theorem es_mod%d_0 (n : Nat) (hn : n ≥ %d) (h : n %% %d = 0) : ErdosStraus n := by\n",
			fam.prime, fam.prime, fam.prime)
		fmt.Fprintf(&b, "  have hp : ErdosStraus %d := ⟨%d, %d, %d, by omega, by omega, by omega, by decide⟩\n",
			fam.prime, fam.zeroX, fam.zeroY, fam.zeroZ)
		fmt.Fprintf(&b, "  have heq : n = %d * (n / %d) := by omega\n", fam.prime, fam.prime)
		b.WriteString("  rw [heq]\n")
		fmt.Fprintf(&b, "  exact erdos_straus_mul %d (n / %d) (by omega) hp\n\n", fam.prime, fam.prime)

		for _, de := range fam.divisors {
			d, e := de[0], de[1]
			r := fam.prime - d
			fmt.Fprintf(&b, "theorem es_mod%d_%d (n : Nat) (hn : n ≥ %d) (h : n %% %d = %d) : ErdosStraus n :=\n",
				fam.prime, r, r, fam.prime, r)
			fmt.Fprintf(&b, "  es_mordell_residue %d %d %d %d n rfl (by omega) (by omega) rfl (by omega) hn h\n\n",
				fam.b, d, e, fam.prime)
		}
	}

	// Exact CRT count theorem.
	fmt.Fprintf(&b, "theorem mordell_extended_density_count :\n    %d - 6 * 8 * 16 * 18 = %d := by decide\n\n",
		extMod, extCovered)
	_ = extUncovered

	// Combined flagship theorem.
	b.WriteString("theorem mordell_extended_covered (n : Nat) (hn : n ≥ 2)\n")
	b.WriteString("    (hcov :\n")
	fmt.Fprintf(&b, "      (%s) ∨\n", baseResCond)
	for i, fam := range fams {
		parts := make([]string, len(fam.coveredRes))
		for j, r := range fam.coveredRes {
			parts[j] = fmt.Sprintf("n %% %d = %d", fam.prime, r)
		}
		sep := " ∨\n"
		if i == len(fams)-1 {
			sep = ") :\n"
		}
		fmt.Fprintf(&b, "      (%s)%s", strings.Join(parts, " ∨ "), sep)
	}
	b.WriteString("    ErdosStraus n := by\n")

	var body strings.Builder
	body.WriteString("  rcases hcov with h840 | h11 | h19 | h23\n")
	body.WriteString("  · exact erdos_straus_834_of_840 n hn h840\n")
	hyps := []string{"h11", "h19", "h23"}
	for i, fam := range fams {
		names := make([]string, len(fam.coveredRes))
		for j, r := range fam.coveredRes {
			names[j] = fmt.Sprintf("hr%d", r)
		}
		fmt.Fprintf(&body, "  · rcases %s with %s\n", hyps[i], strings.Join(names, " | "))
		for j, r := range fam.coveredRes {
			fmt.Fprintf(&body, "    · exact es_mod%d_%d n (by omega) %s\n", fam.prime, r, names[j])
		}
	}

	b.WriteString(body.String())
	b.WriteString("\nend NoetherFrontierSteer.MordellExtended\n\n")
	b.WriteString("#print axioms NoetherFrontierSteer.MordellExtended.mordell_extended_covered\n")

	return b.String(), strings.TrimSpace(body.String())
}

// ComputeExtendedErdosStraus computes the exact CRT Erdős–Straus covering modulo
// 840 * 11 * 19 * 23 = 4,037,880, emits a self-contained pure-core Lean 4.37.1 proof module,
// and optionally verifies it with Lean and Noether's soundness gate.
func ComputeExtendedErdosStraus(ctx context.Context, opts FrontierSteerOptions) (*ExtendedESModulusReport, error) {
	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}

	fams := fsMordellFamilies()
	extPrimes := make([]int, len(fams))
	extModBig := big.NewInt(fsDefaultESBaseModulus)
	extUncovBig := big.NewInt(6)

	for i, fam := range fams {
		if err := fsValidateMordellFamily(fam); err != nil {
			return nil, err
		}
		if fsGCD(fsDefaultESBaseModulus, int64(fam.prime)) != 1 {
			return nil, fmt.Errorf("vade: residue modulus collision between 840 and %d", fam.prime)
		}
		for j := 0; j < i; j++ {
			if fsGCD(int64(fams[j].prime), int64(fam.prime)) != 1 {
				return nil, fmt.Errorf("vade: residue modulus collision between %d and %d", fams[j].prime, fam.prime)
			}
		}
		extPrimes[i] = fam.prime
		extModBig.Mul(extModBig, big.NewInt(int64(fam.prime)))
		extUncovBig.Mul(extUncovBig, big.NewInt(int64(fam.uncoveredNo)))
	}

	if !extModBig.IsInt64() || !extUncovBig.IsInt64() {
		return nil, errors.New("vade: extended modulus overflows int64")
	}
	extMod := int(extModBig.Int64())
	extUncovered := int(extUncovBig.Int64())
	extCovered := extMod - extUncovered

	// Select and symbolically verify base mod-840 identities (reusing covering_synth.go).
	candidates := csCandidateESIdentities()
	covered840 := make([]bool, fsDefaultESBaseModulus)
	selected840 := make([]csESIdentitySpec, 0, len(candidates))
	for _, spec := range candidates {
		if fsDefaultESBaseModulus%spec.modulus != 0 {
			continue
		}
		if !csVerifyESIdentitySymbolic(spec) {
			return nil, fmt.Errorf("vade: symbolic verification failed for %s", spec.name)
		}
		newly := 0
		for r := 0; r < fsDefaultESBaseModulus; r++ {
			if r%spec.modulus == spec.residue && !covered840[r] {
				newly++
			}
		}
		if newly == 0 {
			continue
		}
		for r := 0; r < fsDefaultESBaseModulus; r++ {
			if r%spec.modulus == spec.residue {
				covered840[r] = true
			}
		}
		selected840 = append(selected840, spec)
	}
	uncovered840 := make([]int, 0, 6)
	for r := 0; r < fsDefaultESBaseModulus; r++ {
		if !covered840[r] {
			uncovered840 = append(uncovered840, r)
		}
	}
	if len(uncovered840) != 6 {
		return nil, fmt.Errorf("vade: expected 6 uncovered residues mod 840, got %d", len(uncovered840))
	}

	leanSrc, proofBody := fsEmitExtendedMordellLean(selected840, uncovered840, fams, extMod, extUncovered, extCovered)
	leanPath := filepath.Join(outDir, "erdos_straus_mordell_extended.lean")
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write erdos_straus_mordell_extended.lean: %w", err)
	}

	baseDensity := float64(fsDefaultESBaseModulus-len(uncovered840)) / float64(fsDefaultESBaseModulus)
	extDensity := float64(extCovered) / float64(extMod)
	baseUncovFrac := float64(len(uncovered840)) / float64(fsDefaultESBaseModulus)
	extUncovFrac := float64(extUncovered) / float64(extMod)
	hardReductionPct := (1.0 - extUncovFrac/baseUncovFrac) * 100.0

	report := &ExtendedESModulusReport{
		BaseModulus:      fsDefaultESBaseModulus,
		ExtendedModulus:  extMod,
		ExtendedPrimes:   extPrimes,
		CoveredCount:     extCovered,
		UncoveredCount:   extUncovered,
		Density:          extDensity,
		BaseDensity:      baseDensity,
		DensityGain:      extDensity - baseDensity,
		HardReductionPct: hardReductionPct,
		LeanModulePath:   leanPath,
		Axioms:           []string{},
		ConjectureStatus: fsOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		timeout := opts.Timeout
		if timeout <= 0 {
			timeout = fsDefaultTimeout
		}
		leanBin := strings.TrimSpace(opts.LeanBin)
		if leanBin == "" {
			leanBin = "lean"
		}
		csOpts := CoveringSynthOptions{
			VerifyLean: true,
			OutDir:     outDir,
			LeanBin:    leanBin,
			LakeDir:    opts.LakeDir,
			Timeout:    timeout,
		}
		axiomSym := "NoetherFrontierSteer.MordellExtended.mordell_extended_covered"
		verified, gatePassed, axioms, verr := csVerifyLeanModule(ctx, csOpts, outDir, leanPath, axiomSym, proofBody)
		if verr != nil {
			return report, verr
		}
		report.LeanVerified = verified
		report.SoundnessGatePassed = gatePassed
		report.Axioms = axioms
	}

	return report, nil
}

func fsEmitCollatzTerrasFastLean(prefixes []csCollatzPrefix) (string, string) {
	var b strings.Builder
	b.WriteString("namespace NoetherCovering.CollatzTerras\n\n")
	b.WriteString("def terrasStep (n : Nat) : Nat :=\n")
	b.WriteString("  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2\n\n")
	b.WriteString("def terrasIter : Nat → Nat → Nat\n")
	b.WriteString("  | 0, n => n\n")
	b.WriteString("  | s + 1, n => terrasIter s (terrasStep n)\n\n")

	b.WriteString("theorem terrasStep_even_eq (m c a b k : Nat) (ha : a = 2 * m) (hb : b = 2 * c) :\n")
	b.WriteString("    terrasStep (a * k + b) = m * k + c := by\n")
	b.WriteString("  unfold terrasStep\n")
	b.WriteString("  have h : a * k + b = 2 * (m * k + c) := by\n")
	b.WriteString("    rw [ha, hb, Nat.mul_assoc, ← Nat.mul_add]\n")
	b.WriteString("  rw [h, Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_right _ (by decide)]\n\n")

	b.WriteString("theorem terrasStep_odd_eq (m c a b a' b' k : Nat)\n")
	b.WriteString("    (ha : a = 2 * m) (hb : b = 2 * c + 1) (ha' : a' = 3 * m) (hb' : b' = 3 * c + 2) :\n")
	b.WriteString("    terrasStep (a * k + b) = a' * k + b' := by\n")
	b.WriteString("  unfold terrasStep\n")
	b.WriteString("  have h : a * k + b = 2 * (m * k + c) + 1 := by\n")
	b.WriteString("    rw [ha, hb, Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add]\n")
	b.WriteString("  have hm : (2 * (m * k + c) + 1) % 2 = 1 := by\n")
	b.WriteString("    rw [Nat.add_mod, Nat.mul_mod_right]\n")
	b.WriteString("  have h3 : 3 * (2 * (m * k + c) + 1) + 1 = 2 * (3 * (m * k + c) + 2) := by\n")
	b.WriteString("    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm 3 2,\n")
	b.WriteString("      Nat.mul_assoc, show 3 + 1 = 2 * 2 from rfl, ← Nat.mul_add]\n")
	b.WriteString("  have hr : 3 * (m * k + c) + 2 = a' * k + b' := by\n")
	b.WriteString("    rw [ha', hb', Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]\n")
	b.WriteString("  rw [h, ite_eq_right (by rw [hm]; decide), h3, Nat.mul_div_right _ (by decide), hr]\n\n")

	thmNames := make([]string, 0, len(prefixes))
	propParts := make([]string, 0, len(prefixes))

	for _, pref := range prefixes {
		name := fmt.Sprintf("terras_prefix_s%d_r%d", pref.depth, pref.residue)
		thmNames = append(thmNames, name)
		propParts = append(propParts, fmt.Sprintf("(k ≥ %d → terrasIter %d (%d * k + %d) < %d * k + %d)",
			pref.minK, pref.depth, pref.modulus, pref.residue, pref.modulus, pref.residue))

		fmt.Fprintf(&b, "theorem %s (k : Nat) (hk : k ≥ %d) :\n", name, pref.minK)
		fmt.Fprintf(&b, "    terrasIter %d (%d * k + %d) < %d * k + %d := by\n",
			pref.depth, pref.modulus, pref.residue, pref.modulus, pref.residue)

		hNames := make([]string, 0, len(pref.steps))
		for idx, st := range pref.steps {
			hName := fmt.Sprintf("h%d", idx+1)
			hNames = append(hNames, hName)
			m := st.aBefore / 2
			c := st.bBefore / 2
			if st.parity == 0 {
				fmt.Fprintf(&b, "  have %s : terrasStep (%d * k + %d) = %d * k + %d :=\n",
					hName, st.aBefore, st.bBefore, st.aAfter, st.bAfter)
				fmt.Fprintf(&b, "    terrasStep_even_eq %d %d %d %d k rfl rfl\n",
					m, c, st.aBefore, st.bBefore)
			} else {
				fmt.Fprintf(&b, "  have %s : terrasStep (%d * k + %d) = %d * k + %d :=\n",
					hName, st.aBefore, st.bBefore, st.aAfter, st.bAfter)
				fmt.Fprintf(&b, "    terrasStep_odd_eq %d %d %d %d %d %d k rfl rfl rfl rfl\n",
					m, c, st.aBefore, st.bBefore, st.aAfter, st.bAfter)
			}
		}
		fmt.Fprintf(&b, "  simp only [terrasIter, %s]\n", strings.Join(hNames, ", "))
		b.WriteString("  omega\n\n")
	}

	b.WriteString("theorem collatz_terras_covering_theorem : ∀ k : Nat,\n    ")
	b.WriteString(strings.Join(propParts, " ∧\n    "))
	b.WriteString(" := by\n")

	var body strings.Builder
	body.WriteString("  intro k\n")
	exactParts := make([]string, len(thmNames))
	for i, name := range thmNames {
		exactParts[i] = name + " k"
	}
	fmt.Fprintf(&body, "  exact ⟨%s⟩\n", strings.Join(exactParts, ", "))

	b.WriteString(body.String())
	b.WriteString("\nend NoetherCovering.CollatzTerras\n\n")
	b.WriteString("#print axioms NoetherCovering.CollatzTerras.collatz_terras_covering_theorem\n")

	return b.String(), strings.TrimSpace(body.String())
}

// fsSynthesizeCollatzTerrasExtended handles Collatz Terras coverings for bits 1..16
// (delegating bits <= 12 directly to SynthesizeCollatzTerrasCovering and reusing its
// trace/emit/verify helpers for bits 13..16 without modifying covering_synth.go).
func fsSynthesizeCollatzTerrasExtended(ctx context.Context, opts FrontierSteerOptions) (*CollatzTerrasCoveringReport, error) {
	bits := opts.CollatzBits
	if bits == 0 {
		bits = fsDefaultCollatzBits
	}
	if bits < 1 || bits > fsMaxCollatzBits {
		return nil, fmt.Errorf("vade: collatz_bits must be between 1 and %d, got %d", fsMaxCollatzBits, bits)
	}
	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = fsDefaultTimeout
	}
	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	csOpts := CoveringSynthOptions{
		CollatzBits: bits,
		VerifyLean:  opts.VerifyLean,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     opts.LakeDir,
		Timeout:     timeout,
	}
	if bits <= 12 {
		return SynthesizeCollatzTerrasCovering(ctx, csOpts)
	}

	start := time.Now()
	modulus := 1 << bits
	contractingCount := 0
	maxDepth := 0

	type fsPrefKey struct {
		depth   int
		residue int
	}
	prefixMap := make(map[fsPrefKey]csCollatzPrefix)
	for r := 0; r < modulus; r++ {
		cls, pref := csTraceCollatzClass(bits, r)
		if cls.Contracts {
			contractingCount++
			if cls.Steps > maxDepth {
				maxDepth = cls.Steps
			}
			key := fsPrefKey{depth: pref.depth, residue: pref.residue}
			if _, ok := prefixMap[key]; !ok {
				prefixMap[key] = *pref
			}
		}
	}

	prefixes := make([]csCollatzPrefix, 0, len(prefixMap))
	coveredByPrefixes := 0
	for _, pref := range prefixMap {
		prefixes = append(prefixes, pref)
		coveredByPrefixes += 1 << (bits - pref.depth)
	}
	if coveredByPrefixes != contractingCount {
		return nil, fmt.Errorf("vade: internal prefix partition mismatch: prefixes cover %d, classes=%d",
			coveredByPrefixes, contractingCount)
	}
	sort.Slice(prefixes, func(i, j int) bool {
		if prefixes[i].depth != prefixes[j].depth {
			return prefixes[i].depth < prefixes[j].depth
		}
		return prefixes[i].residue < prefixes[j].residue
	})

	leanSrc, proofBody := fsEmitCollatzTerrasFastLean(prefixes)
	leanPath := filepath.Join(outDir, fmt.Sprintf("collatz_terras_covering_%d.lean", modulus))
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write collatz-terras lean module: %w", err)
	}

	density := float64(contractingCount) / float64(modulus)
	report := &CollatzTerrasCoveringReport{
		Bits:                 bits,
		Modulus:              modulus,
		ContractingCount:     contractingCount,
		TotalClasses:         modulus,
		Density:              density,
		BaselineBits8Density: csBaselineBits8Density,
		DensityGain:          density - csBaselineBits8Density,
		MaxDepth:             maxDepth,
		RemainingHardCount:   modulus - contractingCount,
		LeanModulePath:       leanPath,
		Axioms:               []string{},
		ConjectureStatus:     fsOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		axiomSym := "NoetherCovering.CollatzTerras.collatz_terras_covering_theorem"
		verified, gatePassed, axioms, verr := csVerifyLeanModule(ctx, csOpts, outDir, leanPath, axiomSym, proofBody)
		if verr != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, verr
		}
		report.LeanVerified = verified
		report.SoundnessGatePassed = gatePassed
		report.Axioms = axioms
	}

	report.WallTimeMs = time.Since(start).Milliseconds()
	return report, nil
}

// RunGoalSteeredFrontierCampaign attaches Grow as a non-destructive organism shell to
// opts.SubjectRoot, steers it toward Noether's real unsolved frontier walls, drives real
// Lean-4-verified covering extensions for Erdős–Straus (mod 840 and mod 4,037,880) and
// Collatz Terras (default bits=13, mod 8,192), verifies the original subject SHA-256
// fingerprint is untouched, and writes dashboard, manifest (SHA-256), and markdown report
// strictly into opts.OutDir.
func RunGoalSteeredFrontierCampaign(ctx context.Context, opts FrontierSteerOptions) (*FrontierSteerReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	subjectRoot := strings.TrimSpace(opts.SubjectRoot)
	if subjectRoot == "" {
		subjectRoot = "."
	}
	outDirRaw := strings.TrimSpace(opts.OutDir)
	if outDirRaw == "" {
		outDirRaw = fsDefaultOutDir
	}
	outDir, err := filepath.Abs(outDirRaw)
	if err != nil {
		return nil, fmt.Errorf("vade: resolve out dir: %w", err)
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create out dir %q: %w", outDir, err)
	}

	collatzBits := opts.CollatzBits
	if collatzBits == 0 {
		collatzBits = fsDefaultCollatzBits
	}
	if collatzBits < 1 || collatzBits > fsMaxCollatzBits {
		return nil, fmt.Errorf("vade: collatz_bits must be between 1 and %d, got %d", fsMaxCollatzBits, collatzBits)
	}

	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	lakeDir := strings.TrimSpace(opts.LakeDir)
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = fsDefaultTimeout
	}

	normOpts := FrontierSteerOptions{
		SubjectRoot: subjectRoot,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		CollatzBits: collatzBits,
		VerifyLean:  opts.VerifyLean,
		Timeout:     timeout,
	}

	beforeScan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, fmt.Errorf("vade: scan grow subject before campaign: %w", err)
	}
	beforeFP := beforeScan.Fingerprint

	statePath := filepath.Join(outDir, "grow_state.json")
	steering := map[string]float64{
		"covering_synthesis":     4,
		"lean4_proof_search":     3,
		"open_frontier_learning": 2,
		"reliability":            1,
	}
	org, err := AttachGrowOrganism(beforeScan.Root, statePath, steering)
	if err != nil {
		return nil, fmt.Errorf("vade: attach grow organism: %w", err)
	}

	toolchainID := csDetectToolchainID(ctx, leanBin)
	report := &FrontierSteerReport{
		ToolchainID:                  toolchainID,
		CollatzBaselineBits10Density: fsBaselineCollatz10,
		GrowStatePath:                statePath,
		OpenConjectureHonesty:        true,
		OpenConjectureStatuses: map[string]string{
			"erdos_straus": fsOpenUnsolvedStatus,
			"collatz":      fsOpenUnsolvedStatus,
		},
	}

	allGates := opts.VerifyLean
	passBool := true
	failBool := false

	// 1. Pinned substrate verification.
	if lakeDir != "" {
		if info, serr := os.Stat(lakeDir); serr == nil && info.IsDir() {
			idx, ierr := BuildDeclarationIndex(lakeDir)
			if ierr != nil {
				return nil, fmt.Errorf("vade: build substrate declaration index: %w", ierr)
			}
			report.SubstrateManifestHash = idx.ManifestHash
			report.SubstrateDeclCount = idx.DeclCount
			if opts.VerifyLean {
				smokeRep, smErr := VerifySubstrateSmoke(ctx, leanBin, lakeDir, "")
				if smErr != nil {
					allGates = false
					_, _ = org.Observe("substrate_smoke_verify", 0.1, []string{"reliability", "lean4_proof_search"}, &failBool)
					return nil, fmt.Errorf("vade: substrate smoke verify failed: %w", smErr)
				}
				report.SubstrateSmokePassed = smokeRep.SmokePassed
				if !smokeRep.SmokePassed {
					allGates = false
				}
				smScore := 1.0
				if !smokeRep.SmokePassed {
					smScore = 0.1
				}
				smOK := smokeRep.SmokePassed
				if _, oerr := org.Observe("substrate_smoke_verify", smScore, []string{"reliability", "lean4_proof_search"}, &smOK); oerr != nil {
					return nil, oerr
				}
			} else {
				if _, oerr := org.Observe("substrate_index_verify", 0.8, []string{"reliability"}, &passBool); oerr != nil {
					return nil, oerr
				}
			}
		}
	}

	// 2. Erdős–Straus base covering (mod 840).
	esBase, err := SynthesizeErdosStrausCovering(ctx, CoveringSynthOptions{
		ErdosStrausModulus: fsDefaultESBaseModulus,
		VerifyLean:         opts.VerifyLean,
		OutDir:             outDir,
		LeanBin:            leanBin,
		LakeDir:            lakeDir,
		Timeout:            timeout,
	})
	if err != nil {
		return nil, fmt.Errorf("vade: base erdos_straus covering failed: %w", err)
	}
	report.ErdosStrausBase = esBase
	if esBase.ConjectureStatus != fsOpenUnsolvedStatus {
		report.OpenConjectureHonesty = false
	}
	if opts.VerifyLean && (!esBase.LeanVerified || !esBase.SoundnessGatePassed) {
		allGates = false
	}
	esBaseOK := !opts.VerifyLean || (esBase.LeanVerified && esBase.SoundnessGatePassed)
	if _, oerr := org.Observe("erdos_straus_covering_840", esBase.Density, []string{"covering_synthesis", "lean4_proof_search"}, &esBaseOK); oerr != nil {
		return nil, oerr
	}
	// Record real remaining mod-840 open wall (6 / 840).
	esBaseWallFrac := float64(len(esBase.UncoveredResidues)) / float64(esBase.TotalClasses)
	if _, oerr := org.Observe("erdos_straus_6_mod_840_wall", esBaseWallFrac, []string{"open_frontier_learning"}, &failBool); oerr != nil {
		return nil, oerr
	}

	// 3. Extended Erdős–Straus Mordell family (mod 4,037,880).
	esExt, err := ComputeExtendedErdosStraus(ctx, normOpts)
	if err != nil {
		return nil, fmt.Errorf("vade: extended erdos_straus mordell failed: %w", err)
	}
	report.ErdosStrausExtended = esExt
	if esExt.ConjectureStatus != fsOpenUnsolvedStatus {
		report.OpenConjectureHonesty = false
	}
	if opts.VerifyLean && (!esExt.LeanVerified || !esExt.SoundnessGatePassed) {
		allGates = false
	}
	esExtOK := !opts.VerifyLean || (esExt.LeanVerified && esExt.SoundnessGatePassed)
	if _, oerr := org.Observe("erdos_straus_mordell_4037880", esExt.Density, []string{"covering_synthesis", "lean4_proof_search"}, &esExtOK); oerr != nil {
		return nil, oerr
	}
	// Record real remaining mod-4,037,880 open wall (13,824 / 4,037,880).
	esExtWallFrac := float64(esExt.UncoveredCount) / float64(esExt.ExtendedModulus)
	if _, oerr := org.Observe("erdos_straus_13824_mod_4037880_wall", esExtWallFrac, []string{"open_frontier_learning"}, &failBool); oerr != nil {
		return nil, oerr
	}

	// 4. Extended Collatz Terras covering (default bits=13, mod 8,192).
	colExt, err := fsSynthesizeCollatzTerrasExtended(ctx, normOpts)
	if err != nil {
		return nil, fmt.Errorf("vade: extended collatz terras covering failed: %w", err)
	}
	report.CollatzExtended = colExt
	if colExt.ConjectureStatus != fsOpenUnsolvedStatus {
		report.OpenConjectureHonesty = false
	}
	if opts.VerifyLean && (!colExt.LeanVerified || !colExt.SoundnessGatePassed) {
		allGates = false
	}
	baseHardFrac := 64.0 / 1024.0
	extHardFrac := float64(colExt.RemainingHardCount) / float64(colExt.TotalClasses)
	report.CollatzHardReductionPct = ((baseHardFrac - extHardFrac) / baseHardFrac) * 100.0

	colOK := !opts.VerifyLean || (colExt.LeanVerified && colExt.SoundnessGatePassed)
	if _, oerr := org.Observe(fmt.Sprintf("collatz_terras_covering_%d", colExt.Modulus), colExt.Density, []string{"covering_synthesis", "lean4_proof_search", "reliability"}, &colOK); oerr != nil {
		return nil, oerr
	}
	// Record real remaining Collatz open wall (e.g. 367 / 8,192); 3rd real open wall triggers autonomous metamorphosis.
	if _, oerr := org.Observe(fmt.Sprintf("collatz_%d_mod_%d_wall", colExt.RemainingHardCount, colExt.Modulus), extHardFrac, []string{"open_frontier_learning"}, &failBool); oerr != nil {
		return nil, oerr
	}

	// Ensure Grow state retains strict OPEN_UNSOLVED statuses.
	org.State.OpenConjectureStatuses["erdos_straus"] = fsOpenUnsolvedStatus
	org.State.OpenConjectureStatuses["collatz"] = fsOpenUnsolvedStatus
	if err := org.Save(); err != nil {
		return nil, fmt.Errorf("vade: save grow state: %w", err)
	}

	// 5. Run Grow Plan() and render dashboard HTML.
	plan := org.Plan()
	dashPath, err := org.RenderDashboardHTML(filepath.Join(outDir, "grow_dashboard.html"))
	if err != nil {
		return nil, fmt.Errorf("vade: render grow dashboard: %w", err)
	}
	report.GrowDashboardPath = dashPath
	report.GrowFinalForm = org.Form().Name
	report.GrowMetamorphoses = len(org.State.Metamorphoses)
	report.GrowGrowthPoints = org.State.GrowthPoints

	// Verify subject directory remained byte-for-byte untouched.
	afterScan, err := ScanGrowSubject(beforeScan.Root)
	if err != nil {
		return nil, fmt.Errorf("vade: scan grow subject after campaign: %w", err)
	}
	report.GrowOriginalUntouched = (afterScan.Fingerprint == beforeFP)
	if !report.GrowOriginalUntouched {
		return report, errors.New("vade: non-destructive Grow invariant violated: subject fingerprint changed")
	}

	if !report.OpenConjectureHonesty {
		return report, errors.New("vade: epistemic honesty invariant violated: open conjectures must remain OPEN_UNSOLVED")
	}

	report.AllSoundnessGatesPassed = allGates
	report.ManifestPath = filepath.Join(outDir, "frontier_steer_manifest.json")
	report.ReportMDPath = filepath.Join(outDir, "frontier_steer_report.md")
	report.WallTimeMs = time.Since(start).Milliseconds()

	md := fsRenderReportMarkdown(report, plan)
	if err := os.WriteFile(report.ReportMDPath, []byte(md), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write frontier_steer_report.md: %w", err)
	}

	report.ManifestSHA256 = ""
	canonicalBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal frontier steer manifest: %w", err)
	}
	sum := sha256.Sum256(canonicalBytes)
	report.ManifestSHA256 = hex.EncodeToString(sum[:])

	finalBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal final frontier steer manifest: %w", err)
	}
	if err := os.WriteFile(report.ManifestPath, append(finalBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write frontier_steer_manifest.json: %w", err)
	}

	return report, nil
}

func fsRenderReportMarkdown(rep *FrontierSteerReport, plan GrowPlanReport) string {
	var b strings.Builder
	b.WriteString("# Noether Goal-Steered Frontier Push Report (v29.0.0)\n\n")
	fmt.Fprintf(&b, "- **Toolchain ID**: `%s`\n", rep.ToolchainID)
	fmt.Fprintf(&b, "- **Substrate Manifest Hash**: `%s` (`%d` declarations, smoke=`%t`)\n",
		rep.SubstrateManifestHash, rep.SubstrateDeclCount, rep.SubstrateSmokePassed)
	fmt.Fprintf(&b, "- **All Soundness Gates Passed**: `%t`\n", rep.AllSoundnessGatesPassed)
	fmt.Fprintf(&b, "- **Open Conjecture Honesty**: `%t` (both `erdos_straus` and `collatz` remain strictly `OPEN_UNSOLVED`)\n",
		rep.OpenConjectureHonesty)
	fmt.Fprintf(&b, "- **Grow Shell**: form=`%s`, metamorphoses=`%d`, growth=`%.4f`, original_untouched=`%t`\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Fprintf(&b, "- **Wall Time**: `%dms`\n\n", rep.WallTimeMs)

	if rep.ErdosStrausBase != nil {
		es := rep.ErdosStrausBase
		b.WriteString("## 1. Erdős–Straus Base Covering (mod 840)\n\n")
		fmt.Fprintf(&b, "- **Status**: `%s`\n", es.ConjectureStatus)
		fmt.Fprintf(&b, "- **Covered**: `%d / %d` (`%.4f%%`), uncovered=`%v`\n",
			es.CoveredCount, es.TotalClasses, es.Density*100.0, es.UncoveredResidues)
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t` | **Axioms**: `%v`\n\n",
			es.LeanVerified, es.SoundnessGatePassed, es.Axioms)
	}

	if rep.ErdosStrausExtended != nil {
		ex := rep.ErdosStrausExtended
		b.WriteString("## 2. Erdős–Straus Extended Mordell Family (mod 4,037,880)\n\n")
		fmt.Fprintf(&b, "- **Status**: `%s`\n", ex.ConjectureStatus)
		fmt.Fprintf(&b, "- **Extended Primes**: `%v` (modulus `840 × 11 × 19 × 23 = %d`)\n",
			ex.ExtendedPrimes, ex.ExtendedModulus)
		fmt.Fprintf(&b, "- **Covered**: `%d / %d` (`%.4f%%`), uncovered=`%d`\n",
			ex.CoveredCount, ex.ExtendedModulus, ex.Density*100.0, ex.UncoveredCount)
		fmt.Fprintf(&b, "- **Base Density (mod 840)**: `%.4f%%` | **Gain**: `%+.4f%%` | **Hard-Class Reduction**: `%.4f%%`\n",
			ex.BaseDensity*100.0, ex.DensityGain*100.0, ex.HardReductionPct)
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t` | **Axioms**: `%v`\n",
			ex.LeanVerified, ex.SoundnessGatePassed, ex.Axioms)
		fmt.Fprintf(&b, "- **Lean Module**: `%s`\n\n", ex.LeanModulePath)
	}

	if rep.CollatzExtended != nil {
		col := rep.CollatzExtended
		b.WriteString("## 3. Collatz Terras Extended Covering (mod 2^b)\n\n")
		fmt.Fprintf(&b, "- **Status**: `%s`\n", col.ConjectureStatus)
		fmt.Fprintf(&b, "- **Bits / Modulus**: `bits=%d` (`mod %d`)\n", col.Bits, col.Modulus)
		fmt.Fprintf(&b, "- **Contracting**: `%d / %d` (`%.4f%%`), remaining hard=`%d`, max depth=`%d`\n",
			col.ContractingCount, col.TotalClasses, col.Density*100.0, col.RemainingHardCount, col.MaxDepth)
		fmt.Fprintf(&b, "- **Baseline (bits=10, mod 1024)**: `960 / 1024` (`%.4f%%`) | **Hard-Class Reduction**: `%.4f%%`\n",
			rep.CollatzBaselineBits10Density*100.0, rep.CollatzHardReductionPct)
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t` | **Axioms**: `%v`\n",
			col.LeanVerified, col.SoundnessGatePassed, col.Axioms)
		fmt.Fprintf(&b, "- **Lean Module**: `%s`\n\n", col.LeanModulePath)
	}

	b.WriteString("## 4. Grow Next-Frontier Plan\n\n")
	if plan.Locked {
		fmt.Fprintf(&b, "- Plan locked (form=`%s`, needs=`%s`)\n", plan.Form, plan.Needs)
	} else {
		for i, step := range plan.Steps {
			fmt.Fprintf(&b, "%d. %s\n", i+1, step)
		}
	}
	b.WriteString("\n")
	return b.String()
}
