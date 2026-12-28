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
	ptOpenUnsolvedStatus        = "OPEN_UNSOLVED"
	ptBaseModulus               = 840
	ptBaseUncoveredCount        = 6
	ptV29Modulus                = 4037880
	ptV29UncoveredCount         = 13824
	ptDefaultCollatzBits        = 15
	ptMaxCollatzBits            = 16
	ptBaselineCollatz13HardFrac = 367.0 / 8192.0
	ptDefaultOutDir             = "discoveries/lean_tower"
	ptDefaultTimeout            = 120 * time.Second
)

var ptDefaultPrimes = []int{11, 19, 23, 31, 47, 59, 71, 79}

var ptOpenConjectureKeys = []string{
	"erdos_straus",
	"collatz",
	"beal",
	"odd_perfect",
	"brocard",
}

// PrimeTowerOptions configures the Stair 54 Multi-Frontier Prime-Tower campaign.
type PrimeTowerOptions struct {
	SubjectRoot string        `json:"subject_root"`
	OutDir      string        `json:"out_dir"`
	LeanBin     string        `json:"lean_bin"`
	LakeDir     string        `json:"lake_dir"`
	Primes      []int         `json:"primes"`
	CollatzBits int           `json:"collatz_bits"`
	VerifyLean  bool          `json:"verify_lean"`
	Timeout     time.Duration `json:"timeout"`
}

// PrimeTowerPrimeInfo records the exact Mordell covering parameters and
// verified Egyptian-fraction witness for a single prime p ≡ 3 (mod 4).
type PrimeTowerPrimeInfo struct {
	Prime           int   `json:"prime"`
	B               int   `json:"b"`
	Divisors        []int `json:"divisors"`
	CoveredResidues []int `json:"covered_residues"`
	WitnessX        int   `json:"witness_x"`
	WitnessY        int   `json:"witness_y"`
	WitnessZ        int   `json:"witness_z"`
}

// ErdosStrausPrimeTowerReport summarizes the exact CRT prime-tower Erdős–Straus
// covering modulo 840 * ∏ p_i and its pure-core Lean 4.37.1 verification.
type ErdosStrausPrimeTowerReport struct {
	BaseModulus               int                   `json:"base_modulus"`
	Primes                    []int                 `json:"primes"`
	PrimeDetails              []PrimeTowerPrimeInfo `json:"prime_details"`
	TotalModulusStr           string                `json:"total_modulus_str"`
	CoveredCountStr           string                `json:"covered_count_str"`
	UncoveredCountStr         string                `json:"uncovered_count_str"`
	Density                   float64               `json:"density"`
	UncoveredPct              float64               `json:"uncovered_pct"`
	HardReductionVsMordellPct float64               `json:"hard_reduction_vs_mordell_pct"`
	HardReductionVsV29Pct     float64               `json:"hard_reduction_vs_v29_pct"`
	LeanModulePath            string                `json:"lean_module_path"`
	LeanVerified              bool                  `json:"lean_verified"`
	SoundnessGatePassed       bool                  `json:"soundness_gate_passed"`
	Axioms                    []string              `json:"axioms"`
	ConjectureStatus          string                `json:"conjecture_status"`
	WallTimeMs                int64                 `json:"wall_time_ms"`
}

// MultiFrontierTowerReport captures all verified metrics of a Stair 54
// multi-frontier campaign across Erdős–Straus, Collatz, Beal, Odd Perfect, and Brocard.
type MultiFrontierTowerReport struct {
	ToolchainID                     string                       `json:"toolchain_id"`
	SubstrateManifestHash           string                       `json:"substrate_manifest_hash"`
	SubstrateDeclCount              int                          `json:"substrate_decl_count"`
	SubstrateSmokePassed            bool                         `json:"substrate_smoke_passed"`
	ErdosStrausTower                *ErdosStrausPrimeTowerReport `json:"erdos_straus_tower,omitempty"`
	CollatzBits15                   *CollatzTerrasCoveringReport `json:"collatz_bits15,omitempty"`
	CollatzHardReductionVsBits13Pct float64                      `json:"collatz_hard_reduction_vs_bits13_pct"`
	BealSubstrateVerified           bool                         `json:"beal_substrate_verified"`
	OddPerfectSubstrateVerified     bool                         `json:"odd_perfect_substrate_verified"`
	BrocardSubstrateVerified        bool                         `json:"brocard_substrate_verified"`
	GrowFinalForm                   string                       `json:"grow_final_form"`
	GrowMetamorphoses               int                          `json:"grow_metamorphoses"`
	GrowGrowthPoints                float64                      `json:"grow_growth_points"`
	GrowOriginalUntouched           bool                         `json:"grow_original_untouched"`
	GrowDashboardPath               string                       `json:"grow_dashboard_path"`
	GrowStatePath                   string                       `json:"grow_state_path"`
	AllSoundnessGatesPassed         bool                         `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty           bool                         `json:"open_conjecture_honesty"`
	OpenConjectureStatuses          map[string]string            `json:"open_conjecture_statuses"`
	ManifestPath                    string                       `json:"manifest_path"`
	ManifestSHA256                  string                       `json:"manifest_sha256"`
	ReportMDPath                    string                       `json:"report_md_path"`
	WallTimeMs                      int64                        `json:"wall_time_ms"`
}

func ptIsPrime(n int) bool {
	if n < 2 {
		return false
	}
	if n == 2 || n == 3 {
		return true
	}
	if n%2 == 0 || n%3 == 0 {
		return false
	}
	for i := 5; i*i <= n; i += 6 {
		if n%i == 0 || n%(i+2) == 0 {
			return false
		}
	}
	return true
}

func ptGCD(a, b int) int {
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

func ptVerifyESWitness(p, x, y, z int) bool {
	if p < 2 || x < 1 || y < 1 || z < 1 {
		return false
	}
	bp := big.NewInt(int64(p))
	bx := big.NewInt(int64(x))
	by := big.NewInt(int64(y))
	bz := big.NewInt(int64(z))

	lhs := big.NewInt(4)
	lhs.Mul(lhs, bx)
	lhs.Mul(lhs, by)
	lhs.Mul(lhs, bz)

	yz := new(big.Int).Mul(by, bz)
	xz := new(big.Int).Mul(bx, bz)
	xy := new(big.Int).Mul(bx, by)
	sum := new(big.Int).Add(yz, xz)
	sum.Add(sum, xy)
	rhs := new(big.Int).Mul(bp, sum)

	return lhs.Cmp(rhs) == 0
}

// ptFindESWitness finds a compact positive integer solution (x, y, z) to
// 4*x*y*z = p*(y*z + x*z + x*y) for any prime p ≡ 3 (mod 4).
func ptFindESWitness(p int) (int, int, int, error) {
	if p < 3 || p%4 != 3 {
		return 0, 0, 0, fmt.Errorf("vade: prime tower witness requires p %% 4 == 3, got %d", p)
	}
	b := (p + 1) / 4
	// Guaranteed exact closed-form fallback: 4/p = 1/b + 1/(2*b*p) + 1/(2*b*p).
	bestX, bestY, bestZ := b, 2*b*p, 2*b*p
	bestMax := bestZ

	// Search for a smaller witness to keep Lean 4 arithmetic minimal.
	xMax := b + 16
	if xMax > p {
		xMax = p
	}
	for x := b; x <= xMax; x++ {
		num := 4*x - p
		if num <= 0 {
			continue
		}
		px := int64(p) * int64(x)
		yMin := int(px/int64(num)) + 1
		yMax := int((2 * px) / int64(num))
		if yMax > bestMax {
			yMax = bestMax
		}
		for y := yMin; y <= yMax; y++ {
			den := int64(num)*int64(y) - px
			if den <= 0 {
				continue
			}
			pxy := px * int64(y)
			if pxy%den == 0 {
				z64 := pxy / den
				if z64 >= int64(y) && z64 < int64(bestMax) {
					z := int(z64)
					if ptVerifyESWitness(p, x, y, z) {
						bestX, bestY, bestZ = x, y, z
						bestMax = z
					}
				}
			}
		}
	}

	if !ptVerifyESWitness(p, bestX, bestY, bestZ) {
		return 0, 0, 0, fmt.Errorf("vade: internal witness verification failed for p=%d", p)
	}
	return bestX, bestY, bestZ, nil
}

func ptDivisors(b int) []int {
	divs := make([]int, 0)
	for d := 1; d*d <= b; d++ {
		if b%d == 0 {
			divs = append(divs, d)
			if d*d != b {
				divs = append(divs, b/d)
			}
		}
	}
	sort.Ints(divs)
	return divs
}

func ptBuildPrimeTowerDetails(primes []int) ([]PrimeTowerPrimeInfo, error) {
	if len(primes) == 0 {
		return nil, errors.New("vade: prime tower requires at least one prime")
	}
	seen := make(map[int]bool, len(primes))
	details := make([]PrimeTowerPrimeInfo, 0, len(primes))
	for _, p := range primes {
		if !ptIsPrime(p) {
			return nil, fmt.Errorf("vade: prime tower value %d is not prime", p)
		}
		if p%4 != 3 {
			return nil, fmt.Errorf("vade: prime tower prime %d must satisfy p %% 4 == 3", p)
		}
		if ptGCD(p, ptBaseModulus) != 1 {
			return nil, fmt.Errorf("vade: prime tower prime %d must be coprime to %d", p, ptBaseModulus)
		}
		if seen[p] {
			return nil, fmt.Errorf("vade: duplicate prime %d in prime tower", p)
		}
		seen[p] = true

		b := (p + 1) / 4
		divs := ptDivisors(b)
		resSet := map[int]bool{0: true}
		for _, d := range divs {
			if d < 1 || d >= p || b%d != 0 {
				return nil, fmt.Errorf("vade: invalid divisor %d for b=%d (p=%d)", d, b, p)
			}
			resSet[p-d] = true
		}
		coveredRes := make([]int, 0, len(resSet))
		for r := range resSet {
			coveredRes = append(coveredRes, r)
		}
		sort.Ints(coveredRes)

		wx, wy, wz, err := ptFindESWitness(p)
		if err != nil {
			return nil, err
		}
		details = append(details, PrimeTowerPrimeInfo{
			Prime:           p,
			B:               b,
			Divisors:        divs,
			CoveredResidues: coveredRes,
			WitnessX:        wx,
			WitnessY:        wy,
			WitnessZ:        wz,
		})
	}
	return details, nil
}

func ptSelectBase840Identities() ([]csESIdentitySpec, []int, error) {
	candidates := csCandidateESIdentities()
	covered840 := make([]bool, ptBaseModulus)
	selected840 := make([]csESIdentitySpec, 0, len(candidates))
	for _, spec := range candidates {
		if ptBaseModulus%spec.modulus != 0 {
			continue
		}
		if !csVerifyESIdentitySymbolic(spec) {
			return nil, nil, fmt.Errorf("vade: symbolic verification failed for %s", spec.name)
		}
		newly := 0
		for r := 0; r < ptBaseModulus; r++ {
			if r%spec.modulus == spec.residue && !covered840[r] {
				newly++
			}
		}
		if newly == 0 {
			continue
		}
		for r := 0; r < ptBaseModulus; r++ {
			if r%spec.modulus == spec.residue {
				covered840[r] = true
			}
		}
		selected840 = append(selected840, spec)
	}
	uncovered840 := make([]int, 0, ptBaseUncoveredCount)
	for r := 0; r < ptBaseModulus; r++ {
		if !covered840[r] {
			uncovered840 = append(uncovered840, r)
		}
	}
	if len(uncovered840) != ptBaseUncoveredCount {
		return nil, nil, fmt.Errorf("vade: expected %d uncovered residues mod %d, got %d",
			ptBaseUncoveredCount, ptBaseModulus, len(uncovered840))
	}
	return selected840, uncovered840, nil
}

func ptEmitPrimeTowerLean(baseSelected []csESIdentitySpec, baseUncovered []int, details []PrimeTowerPrimeInfo) (string, string) {
	var b strings.Builder
	b.WriteString("namespace NoetherPrimeTower.ErdosStraus\n\n")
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

	// Emit base mod-840 covering identities.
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
	for (1 << depth) < ptBaseModulus {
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
	fmt.Fprintf(&b, "def esCoveredOrOOB (r : Nat) : Bool :=\n  (r >= %d) || esCoveredOrHard r\n\n", ptBaseModulus)
	fmt.Fprintf(&b, "theorem esCoveredOrOOB_all : checkTree esCoveredOrOOB %d 0 = true := by\n  decide\n\n", depth)

	baseResParts := make([]string, len(baseUncovered))
	for i, r := range baseUncovered {
		baseResParts[i] = fmt.Sprintf("n %% %d ≠ %d", ptBaseModulus, r)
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
	fmt.Fprintf(&b, "    have hcheck := checkTree_sound esCoveredOrOOB %d 0 (n %% %d) esCoveredOrOOB_all (Nat.zero_le _) (by omega)\n", depth, ptBaseModulus)
	for _, m := range distinctMods {
		fmt.Fprintf(&b, "    have hd_mod%d : (n %% %d) %% %d = n %% %d := Nat.mod_mod_of_dvd n (by decide)\n",
			m, ptBaseModulus, m, m)
	}
	b.WriteString("    simp only [esCoveredOrOOB, esCoveredOrHard, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq")
	for _, m := range distinctMods {
		fmt.Fprintf(&b, ", hd_mod%d", m)
	}
	b.WriteString("] at hcheck\n")
	b.WriteString("    omega\n\n")

	// Emit prime-tower witnesses (0 mod p) and divisor residue theorems (-d mod p).
	for _, info := range details {
		fmt.Fprintf(&b, "theorem es_mod%d_0 (n : Nat) (hn : n ≥ %d) (h : n %% %d = 0) : ErdosStraus n := by\n",
			info.Prime, info.Prime, info.Prime)
		fmt.Fprintf(&b, "  have hp : ErdosStraus %d := ⟨%d, %d, %d, by omega, by omega, by omega, rfl⟩\n",
			info.Prime, info.WitnessX, info.WitnessY, info.WitnessZ)
		fmt.Fprintf(&b, "  have heq : n = %d * (n / %d) := by omega\n", info.Prime, info.Prime)
		b.WriteString("  rw [heq]\n")
		fmt.Fprintf(&b, "  exact erdos_straus_mul %d (n / %d) (by omega) hp\n\n", info.Prime, info.Prime)

		for _, d := range info.Divisors {
			e := info.B / d
			r := info.Prime - d
			fmt.Fprintf(&b, "theorem es_mod%d_%d (n : Nat) (hn : n ≥ %d) (h : n %% %d = %d) : ErdosStraus n :=\n",
				info.Prime, r, r, info.Prime, r)
			fmt.Fprintf(&b, "  es_mordell_residue %d %d %d %d n rfl (by omega) (by omega) rfl (by omega) hn h\n\n",
				info.B, d, e, info.Prime)
		}
	}

	// Combined flagship theorem across base mod-840 and all prime-tower families.
	b.WriteString("theorem mordell_prime_tower_covered (n : Nat) (hn : n ≥ 2)\n")
	b.WriteString("    (hcov :\n")
	fmt.Fprintf(&b, "      (%s) ∨\n", baseResCond)
	for i, info := range details {
		parts := make([]string, len(info.CoveredResidues))
		for j, r := range info.CoveredResidues {
			parts[j] = fmt.Sprintf("n %% %d = %d", info.Prime, r)
		}
		sep := " ∨\n"
		if i == len(details)-1 {
			sep = ") :\n"
		}
		fmt.Fprintf(&b, "      (%s)%s", strings.Join(parts, " ∨ "), sep)
	}
	b.WriteString("    ErdosStraus n := by\n")

	var body strings.Builder
	hyps := make([]string, 0, len(details)+1)
	hyps = append(hyps, "h840")
	for _, info := range details {
		hyps = append(hyps, fmt.Sprintf("hp%d", info.Prime))
	}
	fmt.Fprintf(&body, "  rcases hcov with %s\n", strings.Join(hyps, " | "))
	body.WriteString("  · exact erdos_straus_834_of_840 n hn h840\n")
	for _, info := range details {
		names := make([]string, len(info.CoveredResidues))
		for j, r := range info.CoveredResidues {
			names[j] = fmt.Sprintf("hr%d", r)
		}
		fmt.Fprintf(&body, "  · rcases hp%d with %s\n", info.Prime, strings.Join(names, " | "))
		for j, r := range info.CoveredResidues {
			fmt.Fprintf(&body, "    · exact es_mod%d_%d n (by omega) %s\n", info.Prime, r, names[j])
		}
	}

	b.WriteString(body.String())
	b.WriteString("\nend NoetherPrimeTower.ErdosStraus\n\n")
	b.WriteString("#print axioms NoetherPrimeTower.ErdosStraus.mordell_prime_tower_covered\n")

	return b.String(), strings.TrimSpace(body.String())
}

// SynthesizeErdosStrausPrimeTower validates the Mordell prime-tower primes,
// computes exact big.Int CRT density and hard-class reductions, emits a pure-core
// Lean 4.37.1 module (erdos_straus_prime_tower.lean), and optionally verifies it
// with Lean and Noether's soundness gate.
func SynthesizeErdosStrausPrimeTower(ctx context.Context, opts PrimeTowerOptions) (*ErdosStrausPrimeTowerReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	primes := opts.Primes
	if len(primes) == 0 {
		primes = append([]int(nil), ptDefaultPrimes...)
	} else {
		primes = append([]int(nil), primes...)
	}

	details, err := ptBuildPrimeTowerDetails(primes)
	if err != nil {
		return nil, err
	}

	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}

	selected840, uncovered840, err := ptSelectBase840Identities()
	if err != nil {
		return nil, err
	}

	totalMod := big.NewInt(ptBaseModulus)
	uncoveredCount := big.NewInt(ptBaseUncoveredCount)
	for _, info := range details {
		totalMod.Mul(totalMod, big.NewInt(int64(info.Prime)))
		uncovP := info.Prime - len(info.CoveredResidues)
		uncoveredCount.Mul(uncoveredCount, big.NewInt(int64(uncovP)))
	}
	coveredCount := new(big.Int).Sub(totalMod, uncoveredCount)

	densityRat := new(big.Rat).SetFrac(coveredCount, totalMod)
	density, _ := densityRat.Float64()

	uncovRat := new(big.Rat).SetFrac(uncoveredCount, totalMod)
	uncovPctRat := new(big.Rat).Mul(uncovRat, big.NewRat(100, 1))
	uncovPct, _ := uncovPctRat.Float64()

	mordellBaseUncov := big.NewRat(ptBaseUncoveredCount, ptBaseModulus)
	mordellRatio := new(big.Rat).Quo(uncovRat, mordellBaseUncov)
	mordellRedRat := new(big.Rat).Sub(big.NewRat(1, 1), mordellRatio)
	mordellRedRat.Mul(mordellRedRat, big.NewRat(100, 1))
	hardRedMordellPct, _ := mordellRedRat.Float64()

	v29BaseUncov := big.NewRat(ptV29UncoveredCount, ptV29Modulus)
	v29Ratio := new(big.Rat).Quo(uncovRat, v29BaseUncov)
	v29RedRat := new(big.Rat).Sub(big.NewRat(1, 1), v29Ratio)
	v29RedRat.Mul(v29RedRat, big.NewRat(100, 1))
	hardRedV29Pct, _ := v29RedRat.Float64()

	leanSrc, proofBody := ptEmitPrimeTowerLean(selected840, uncovered840, details)
	leanPath := filepath.Join(outDir, "erdos_straus_prime_tower.lean")
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write erdos_straus_prime_tower.lean: %w", err)
	}

	report := &ErdosStrausPrimeTowerReport{
		BaseModulus:               ptBaseModulus,
		Primes:                    primes,
		PrimeDetails:              details,
		TotalModulusStr:           totalMod.String(),
		CoveredCountStr:           coveredCount.String(),
		UncoveredCountStr:         uncoveredCount.String(),
		Density:                   density,
		UncoveredPct:              uncovPct,
		HardReductionVsMordellPct: hardRedMordellPct,
		HardReductionVsV29Pct:     hardRedV29Pct,
		LeanModulePath:            leanPath,
		Axioms:                    []string{},
		ConjectureStatus:          ptOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		timeout := opts.Timeout
		if timeout <= 0 {
			timeout = ptDefaultTimeout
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
		axiomSym := "NoetherPrimeTower.ErdosStraus.mordell_prime_tower_covered"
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

func ptEmitCollatzTerrasChunkedLean(prefixes []csCollatzPrefix) (string, string) {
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

	// Group prefix theorems into shallow chunks (size 16) so Lean 4 elaboration
	// stays well below default maxRecDepth even at bits=15 (315 minimal prefixes).
	const chunkSize = 16
	chunkNames := make([]string, 0, (len(prefixes)+chunkSize-1)/chunkSize)
	chunkProps := make([]string, 0, (len(prefixes)+chunkSize-1)/chunkSize)
	for start := 0; start < len(prefixes); start += chunkSize {
		end := start + chunkSize
		if end > len(prefixes) {
			end = len(prefixes)
		}
		cIdx := len(chunkNames)
		cName := fmt.Sprintf("terras_chunk_%d", cIdx)
		cPropName := fmt.Sprintf("TerrasChunk_%d", cIdx)
		chunkNames = append(chunkNames, cName)
		chunkProps = append(chunkProps, fmt.Sprintf("%s k", cPropName))

		fmt.Fprintf(&b, "def %s (k : Nat) : Prop :=\n    %s\n\n",
			cPropName, strings.Join(propParts[start:end], " ∧\n    "))
		fmt.Fprintf(&b, "theorem %s (k : Nat) : %s k := by\n", cName, cPropName)
		exactParts := make([]string, end-start)
		for i := start; i < end; i++ {
			exactParts[i-start] = thmNames[i] + " k"
		}
		fmt.Fprintf(&b, "  exact ⟨%s⟩\n\n", strings.Join(exactParts, ", "))
	}

	b.WriteString("theorem collatz_terras_covering_theorem : ∀ k : Nat,\n    ")
	b.WriteString(strings.Join(chunkProps, " ∧\n    "))
	b.WriteString(" := by\n")

	var body strings.Builder
	body.WriteString("  intro k\n")
	exactChunks := make([]string, len(chunkNames))
	for i, name := range chunkNames {
		exactChunks[i] = name + " k"
	}
	fmt.Fprintf(&body, "  exact ⟨%s⟩\n", strings.Join(exactChunks, ", "))

	b.WriteString(body.String())
	b.WriteString("\nend NoetherCovering.CollatzTerras\n\n")
	b.WriteString("#print axioms NoetherCovering.CollatzTerras.collatz_terras_covering_theorem\n")

	return b.String(), strings.TrimSpace(body.String())
}

func ptSynthesizeCollatzTerrasTower(ctx context.Context, opts PrimeTowerOptions) (*CollatzTerrasCoveringReport, error) {
	bits := opts.CollatzBits
	if bits == 0 {
		bits = ptDefaultCollatzBits
	}
	if bits < 1 || bits > ptMaxCollatzBits {
		return nil, fmt.Errorf("vade: collatz_bits must be between 1 and %d, got %d", ptMaxCollatzBits, bits)
	}
	if bits <= 13 {
		return fsSynthesizeCollatzTerrasExtended(ctx, FrontierSteerOptions{
			SubjectRoot: opts.SubjectRoot,
			OutDir:      opts.OutDir,
			LeanBin:     opts.LeanBin,
			LakeDir:     opts.LakeDir,
			CollatzBits: bits,
			VerifyLean:  opts.VerifyLean,
			Timeout:     opts.Timeout,
		})
	}

	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = ptDefaultTimeout
	}
	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}

	start := time.Now()
	modulus := 1 << bits
	contractingCount := 0
	maxDepth := 0

	type ptPrefKey struct {
		depth   int
		residue int
	}
	prefixMap := make(map[ptPrefKey]csCollatzPrefix)
	for r := 0; r < modulus; r++ {
		cls, pref := csTraceCollatzClass(bits, r)
		if cls.Contracts {
			contractingCount++
			if cls.Steps > maxDepth {
				maxDepth = cls.Steps
			}
			key := ptPrefKey{depth: pref.depth, residue: pref.residue}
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

	leanSrc, proofBody := ptEmitCollatzTerrasChunkedLean(prefixes)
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
		ConjectureStatus:     ptOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		csOpts := CoveringSynthOptions{
			CollatzBits: bits,
			VerifyLean:  true,
			OutDir:      outDir,
			LeanBin:     leanBin,
			LakeDir:     opts.LakeDir,
			Timeout:     timeout,
		}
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

func ptHasIndexedDecl(idx *SubstrateDeclarationIndex, name string) bool {
	if idx == nil {
		return false
	}
	for _, d := range idx.Declarations {
		if d.Name == name {
			return true
		}
	}
	return false
}

func ptHasPassedSmoke(rep *SubstrateVerifyReport, symbol string) bool {
	if rep == nil || !rep.SmokePassed {
		return false
	}
	for _, sc := range rep.SmokeChecks {
		if sc.Symbol == symbol && sc.Passed {
			return true
		}
	}
	return false
}

// RunMultiFrontierTowerCampaign attaches Grow non-destructively to opts.SubjectRoot,
// verifies the pinned Lean 4.37.1 substrate (including Beal, Odd Perfect, and Brocard
// modular obstructions), synthesizes and verifies the 8-prime Erdős–Straus Mordell
// prime tower (99.81625%) and Collatz Terras mod-32,768 covering (96.0480%), feeds
// real verified pass scores and remaining open walls into Grow, verifies the original
// subject SHA-256 fingerprint is untouched, and writes dashboard, manifest (SHA-256),
// and markdown report strictly into opts.OutDir.
func RunMultiFrontierTowerCampaign(ctx context.Context, opts PrimeTowerOptions) (*MultiFrontierTowerReport, error) {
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
		outDirRaw = ptDefaultOutDir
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
		collatzBits = ptDefaultCollatzBits
	}
	if collatzBits < 1 || collatzBits > ptMaxCollatzBits {
		return nil, fmt.Errorf("vade: collatz_bits must be between 1 and %d, got %d", ptMaxCollatzBits, collatzBits)
	}

	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	lakeDir := strings.TrimSpace(opts.LakeDir)
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = ptDefaultTimeout
	}

	primes := opts.Primes
	if len(primes) == 0 {
		primes = append([]int(nil), ptDefaultPrimes...)
	} else {
		primes = append([]int(nil), primes...)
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
		"open_frontier_learning": 3,
		"reliability":            2,
	}
	org, err := AttachGrowOrganism(beforeScan.Root, statePath, steering)
	if err != nil {
		return nil, fmt.Errorf("vade: attach grow organism: %w", err)
	}

	statuses := make(map[string]string, len(ptOpenConjectureKeys))
	for _, k := range ptOpenConjectureKeys {
		statuses[k] = ptOpenUnsolvedStatus
	}

	toolchainID := csDetectToolchainID(ctx, leanBin)
	report := &MultiFrontierTowerReport{
		ToolchainID:            toolchainID,
		GrowStatePath:          statePath,
		OpenConjectureHonesty:  true,
		OpenConjectureStatuses: statuses,
	}

	allGates := opts.VerifyLean
	passBool := true
	failBool := false

	// 1. Pinned substrate verification (Beal, Odd Perfect, Brocard + existing modules).
	if lakeDir != "" {
		if info, serr := os.Stat(lakeDir); serr == nil && info.IsDir() {
			idx, ierr := BuildDeclarationIndex(lakeDir)
			if ierr != nil {
				return nil, fmt.Errorf("vade: build substrate declaration index: %w", ierr)
			}
			report.SubstrateManifestHash = idx.ManifestHash
			report.SubstrateDeclCount = idx.DeclCount

			bealIndexed := ptHasIndexedDecl(idx, "NoetherSubstrate.BealAndOddPerfect.beal_general_cube_multiple_mod9")
			oddPerfIndexed := ptHasIndexedDecl(idx, "NoetherSubstrate.BealAndOddPerfect.geomSum_mod4_eq3_odd_exp_div4")
			brocardIndexed := ptHasIndexedDecl(idx, "NoetherSubstrate.BealAndOddPerfect.brocard_ge5_last_digit")

			if opts.VerifyLean {
				smokeRep, smErr := VerifySubstrateSmoke(ctx, leanBin, lakeDir, "")
				if smErr != nil {
					allGates = false
					_, _ = org.Observe("substrate_smoke_verify", 0.1, []string{"reliability", "lean4_proof_search"}, &failBool)
					return nil, fmt.Errorf("vade: substrate smoke verify failed: %w", smErr)
				}
				report.SubstrateSmokePassed = smokeRep.SmokePassed
				report.BealSubstrateVerified = bealIndexed && ptHasPassedSmoke(smokeRep, "NoetherSubstrate.Smoke.smoke_beal_cube_multiple_mod9")
				report.OddPerfectSubstrateVerified = oddPerfIndexed && ptHasPassedSmoke(smokeRep, "NoetherSubstrate.Smoke.smoke_odd_perfect_euler_mod4")
				report.BrocardSubstrateVerified = brocardIndexed && ptHasPassedSmoke(smokeRep, "NoetherSubstrate.Smoke.smoke_brocard_ge5_last_digit")

				if !smokeRep.SmokePassed || !report.BealSubstrateVerified || !report.OddPerfectSubstrateVerified || !report.BrocardSubstrateVerified {
					allGates = false
				}

				bealOK := report.BealSubstrateVerified
				if _, oerr := org.Observe("beal_modular_obstructions_substrate", ptBoolScore(bealOK), []string{"lean4_proof_search", "reliability"}, &bealOK); oerr != nil {
					return nil, oerr
				}
				if _, oerr := org.Observe("beal_open_diophantine_wall", 0.05, []string{"open_frontier_learning"}, &failBool); oerr != nil {
					return nil, oerr
				}

				oddOK := report.OddPerfectSubstrateVerified
				if _, oerr := org.Observe("odd_perfect_euler_mod4_substrate", ptBoolScore(oddOK), []string{"lean4_proof_search", "reliability"}, &oddOK); oerr != nil {
					return nil, oerr
				}
				if _, oerr := org.Observe("odd_perfect_open_existence_wall", 0.05, []string{"open_frontier_learning"}, &failBool); oerr != nil {
					return nil, oerr
				}

				brocardOK := report.BrocardSubstrateVerified
				if _, oerr := org.Observe("brocard_modular_filter_substrate", ptBoolScore(brocardOK), []string{"lean4_proof_search", "reliability"}, &brocardOK); oerr != nil {
					return nil, oerr
				}
				if _, oerr := org.Observe("brocard_open_factorial_square_wall", 0.05, []string{"open_frontier_learning"}, &failBool); oerr != nil {
					return nil, oerr
				}
			} else {
				if _, oerr := org.Observe("substrate_index_verify", 0.8, []string{"reliability"}, &passBool); oerr != nil {
					return nil, oerr
				}
			}
		}
	}

	// 2. Erdős–Straus 8-prime Mordell Prime Tower (99.81625%).
	esTower, err := SynthesizeErdosStrausPrimeTower(ctx, PrimeTowerOptions{
		SubjectRoot: subjectRoot,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		Primes:      primes,
		VerifyLean:  opts.VerifyLean,
		Timeout:     timeout,
	})
	if err != nil {
		return nil, fmt.Errorf("vade: erdos_straus prime tower failed: %w", err)
	}
	report.ErdosStrausTower = esTower
	if esTower.ConjectureStatus != ptOpenUnsolvedStatus {
		report.OpenConjectureHonesty = false
	}
	if opts.VerifyLean && (!esTower.LeanVerified || !esTower.SoundnessGatePassed) {
		allGates = false
	}
	esOK := !opts.VerifyLean || (esTower.LeanVerified && esTower.SoundnessGatePassed)
	if _, oerr := org.Observe("erdos_straus_prime_tower", esTower.Density, []string{"covering_synthesis", "lean4_proof_search"}, &esOK); oerr != nil {
		return nil, oerr
	}
	if _, oerr := org.Observe("erdos_straus_prime_tower_open_wall", esTower.UncoveredPct/100.0, []string{"open_frontier_learning"}, &failBool); oerr != nil {
		return nil, oerr
	}

	// 3. Collatz Terras extended covering (default bits=15, mod 32,768 -> 96.0480%).
	colRep, err := ptSynthesizeCollatzTerrasTower(ctx, PrimeTowerOptions{
		SubjectRoot: subjectRoot,
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		CollatzBits: collatzBits,
		VerifyLean:  opts.VerifyLean,
		Timeout:     timeout,
	})
	if err != nil {
		return nil, fmt.Errorf("vade: collatz terras covering (bits=%d) failed: %w", collatzBits, err)
	}
	report.CollatzBits15 = colRep
	if colRep.ConjectureStatus != ptOpenUnsolvedStatus {
		report.OpenConjectureHonesty = false
	}
	if opts.VerifyLean && (!colRep.LeanVerified || !colRep.SoundnessGatePassed) {
		allGates = false
	}
	colHardFrac := float64(colRep.RemainingHardCount) / float64(colRep.TotalClasses)
	report.CollatzHardReductionVsBits13Pct = ((ptBaselineCollatz13HardFrac - colHardFrac) / ptBaselineCollatz13HardFrac) * 100.0

	colOK := !opts.VerifyLean || (colRep.LeanVerified && colRep.SoundnessGatePassed)
	if _, oerr := org.Observe(fmt.Sprintf("collatz_terras_covering_%d", colRep.Modulus), colRep.Density, []string{"covering_synthesis", "lean4_proof_search", "reliability"}, &colOK); oerr != nil {
		return nil, oerr
	}
	if _, oerr := org.Observe(fmt.Sprintf("collatz_%d_mod_%d_wall", colRep.RemainingHardCount, colRep.Modulus), colHardFrac, []string{"open_frontier_learning"}, &failBool); oerr != nil {
		return nil, oerr
	}

	// Ensure Grow state retains strict OPEN_UNSOLVED statuses across all 5 frontiers.
	for _, k := range ptOpenConjectureKeys {
		org.State.OpenConjectureStatuses[k] = ptOpenUnsolvedStatus
		if report.OpenConjectureStatuses[k] != ptOpenUnsolvedStatus {
			report.OpenConjectureHonesty = false
		}
	}
	if err := org.Save(); err != nil {
		return nil, fmt.Errorf("vade: save grow state: %w", err)
	}

	// 4. Plan and render Grow dashboard HTML.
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
		return report, errors.New("vade: epistemic honesty invariant violated: all 5 open conjectures must remain OPEN_UNSOLVED")
	}

	report.AllSoundnessGatesPassed = allGates
	report.ManifestPath = filepath.Join(outDir, "prime_tower_manifest.json")
	report.ReportMDPath = filepath.Join(outDir, "prime_tower_report.md")
	report.WallTimeMs = time.Since(start).Milliseconds()

	md := ptRenderReportMarkdown(report, plan)
	if err := os.WriteFile(report.ReportMDPath, []byte(md), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write prime_tower_report.md: %w", err)
	}

	report.ManifestSHA256 = ""
	canonicalBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal prime tower manifest: %w", err)
	}
	sum := sha256.Sum256(canonicalBytes)
	report.ManifestSHA256 = hex.EncodeToString(sum[:])

	finalBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal final prime tower manifest: %w", err)
	}
	if err := os.WriteFile(report.ManifestPath, append(finalBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write prime_tower_manifest.json: %w", err)
	}

	return report, nil
}

func ptBoolScore(ok bool) float64 {
	if ok {
		return 1.0
	}
	return 0.1
}

func ptRenderReportMarkdown(rep *MultiFrontierTowerReport, plan GrowPlanReport) string {
	var b strings.Builder
	b.WriteString("# Noether Multi-Frontier Prime-Tower Report (v30.0.0)\n\n")
	fmt.Fprintf(&b, "- **Toolchain ID**: `%s`\n", rep.ToolchainID)
	fmt.Fprintf(&b, "- **Substrate Manifest Hash**: `%s` (`%d` declarations, smoke=`%t`)\n",
		rep.SubstrateManifestHash, rep.SubstrateDeclCount, rep.SubstrateSmokePassed)
	fmt.Fprintf(&b, "- **Substrate Frontiers**: Beal=`%t`, Odd Perfect=`%t`, Brocard=`%t`\n",
		rep.BealSubstrateVerified, rep.OddPerfectSubstrateVerified, rep.BrocardSubstrateVerified)
	fmt.Fprintf(&b, "- **All Soundness Gates Passed**: `%t`\n", rep.AllSoundnessGatesPassed)
	fmt.Fprintf(&b, "- **Open Conjecture Honesty**: `%t` (all 5 frontiers `erdos_straus`, `collatz`, `beal`, `odd_perfect`, `brocard` remain strictly `OPEN_UNSOLVED`)\n",
		rep.OpenConjectureHonesty)
	fmt.Fprintf(&b, "- **Grow Shell**: form=`%s`, metamorphoses=`%d`, growth=`%.4f`, original_untouched=`%t`\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Fprintf(&b, "- **Wall Time**: `%dms`\n\n", rep.WallTimeMs)

	if rep.ErdosStrausTower != nil {
		es := rep.ErdosStrausTower
		b.WriteString("## 1. Erdős–Straus Mordell Prime Tower\n\n")
		fmt.Fprintf(&b, "- **Status**: `%s`\n", es.ConjectureStatus)
		fmt.Fprintf(&b, "- **Base Modulus**: `%d` | **Tower Primes**: `%v`\n", es.BaseModulus, es.Primes)
		fmt.Fprintf(&b, "- **Total Modulus**: `%s`\n", es.TotalModulusStr)
		fmt.Fprintf(&b, "- **Covered**: `%s` (`%.5f%%`) | **Uncovered**: `%s` (`%.5f%%`)\n",
			es.CoveredCountStr, es.Density*100.0, es.UncoveredCountStr, es.UncoveredPct)
		fmt.Fprintf(&b, "- **Hard-Class Reduction**: vs Mordell 834/840 = `%.4f%%`, vs v29.0 (4,037,880) = `%.4f%%`\n",
			es.HardReductionVsMordellPct, es.HardReductionVsV29Pct)
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t` | **Axioms**: `%v`\n",
			es.LeanVerified, es.SoundnessGatePassed, es.Axioms)
		fmt.Fprintf(&b, "- **Lean Module**: `%s`\n\n", es.LeanModulePath)
	}

	if rep.CollatzBits15 != nil {
		col := rep.CollatzBits15
		b.WriteString("## 2. Collatz Terras Extended Covering (mod 2^b)\n\n")
		fmt.Fprintf(&b, "- **Status**: `%s`\n", col.ConjectureStatus)
		fmt.Fprintf(&b, "- **Bits / Modulus**: `bits=%d` (`mod %d`)\n", col.Bits, col.Modulus)
		fmt.Fprintf(&b, "- **Contracting**: `%d / %d` (`%.4f%%`), remaining hard=`%d`, max depth=`%d`\n",
			col.ContractingCount, col.TotalClasses, col.Density*100.0, col.RemainingHardCount, col.MaxDepth)
		fmt.Fprintf(&b, "- **Hard-Class Reduction vs bits=13 (367/8192)**: `%.4f%%`\n", rep.CollatzHardReductionVsBits13Pct)
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t` | **Axioms**: `%v`\n",
			col.LeanVerified, col.SoundnessGatePassed, col.Axioms)
		fmt.Fprintf(&b, "- **Lean Module**: `%s`\n\n", col.LeanModulePath)
	}

	b.WriteString("## 3. Pinned Substrate Modular Obstructions (Beal, Odd Perfect, Brocard)\n\n")
	fmt.Fprintf(&b, "- **Beal's Conjecture** (`OPEN_UNSOLVED`): substrate verified=`%t` (`beal_general_cube_multiple_mod9`)\n", rep.BealSubstrateVerified)
	fmt.Fprintf(&b, "- **Odd Perfect Numbers** (`OPEN_UNSOLVED`): substrate verified=`%t` (`geomSum_mod4_eq3_odd_exp_div4`)\n", rep.OddPerfectSubstrateVerified)
	fmt.Fprintf(&b, "- **Brocard's Problem** (`OPEN_UNSOLVED`): substrate verified=`%t` (`brocard_ge5_last_digit`)\n\n", rep.BrocardSubstrateVerified)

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
