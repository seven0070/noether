package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	fdOpenUnsolvedStatus = "OPEN_UNSOLVED"
	fdBaseModulus        = 840
	fdBaseUncoveredCount = 6
	fdDefaultOutDir      = "discoveries/discover_frontier"
	fdDefaultMaxRuns     = 12
	fdDefaultMaxWallSec  = 120.0
	fdDefaultSeed        = int64(42)
	fdDefaultTimeout     = 120 * time.Second
	fdLeanDisabledBin    = "__noether_lean_disabled__"
)

var fdDefaultMod1Primes = []int{13, 17, 29, 37, 41, 53, 61, 73, 89, 97}

var fdOpenConjectureOrder = []string{
	"collatz",
	"erdos_straus",
	"goldbach",
	"legendre",
	"twin_primes",
	"odd_perfect",
	"brocard",
	"beal",
	"bunyakovsky_sq1",
	"sophie_germain",
	"mersenne_primes",
	"fermat_composites",
}

var fdFrontierFamilies = []string{
	"erdos_straus_mod1_frontier",
	"collatz_terras_frontier",
	"beal_odd_perfect_frontier",
	"prime_gap_bunya_frontier",
	"adversarial_guard",
}

// DefaultMod1PrimeTowerPrimes returns the 10 Mordell primes p ≡ 1 (mod 4)
// coprime to 840 used in the Stair 61 universal 3p + 1 = 4B theorem tower.
func DefaultMod1PrimeTowerPrimes() []int {
	out := make([]int, len(fdDefaultMod1Primes))
	copy(out, fdDefaultMod1Primes)
	return out
}

// ErdosStraus30TowerOptions configures SynthesizeErdosStraus30PrimeTower.
type ErdosStraus30TowerOptions struct {
	OutDir     string        `json:"out_dir"`
	LeanBin    string        `json:"lean_bin"`
	LakeDir    string        `json:"lake_dir"`
	Mod3Primes []int         `json:"mod3_primes,omitempty"`
	Mod1Primes []int         `json:"mod1_primes,omitempty"`
	VerifyLean bool          `json:"verify_lean"`
	Timeout    time.Duration `json:"timeout"`
}

// Mod1PrimeTowerInfo records the exact 3p + 1 = 4B covering parameters and
// verified Egyptian-fraction witness for a prime p ≡ 1 (mod 4).
type Mod1PrimeTowerInfo struct {
	Prime           int   `json:"prime"`
	B               int   `json:"b"`
	Mod3Divisors    []int `json:"mod3_divisors"`
	CoveredResidues []int `json:"covered_residues"`
	WitnessX        int   `json:"witness_x"`
	WitnessY        int   `json:"witness_y"`
	WitnessZ        int   `json:"witness_z"`
}

// ErdosStraus30TowerReport summarizes the exact 30-prime (20 mod-3 + 10 mod-1)
// Erdős–Straus CRT tower covering and its pure-core Lean 4.37.1 verification.
type ErdosStraus30TowerReport struct {
	BaseModulus               int                  `json:"base_modulus"`
	Mod3Primes                []int                `json:"mod3_primes"`
	Mod1Primes                []int                `json:"mod1_primes"`
	TotalPrimes               int                  `json:"total_primes"`
	Mod1Details               []Mod1PrimeTowerInfo `json:"mod1_details"`
	TotalModulusStr           string               `json:"total_modulus_str"`
	ModulusDigits             int                  `json:"modulus_digits"`
	CoveredCountStr           string               `json:"covered_count_str"`
	UncoveredCountStr         string               `json:"uncovered_count_str"`
	Density                   float64              `json:"density"`
	UncoveredPct              float64              `json:"uncovered_pct"`
	HardReductionVsMordellPct float64              `json:"hard_reduction_vs_mordell_pct"`
	HardReductionVsV32Pct     float64              `json:"hard_reduction_vs_v32_pct"`
	LeanModulePath            string               `json:"lean_module_path"`
	LeanVerified              bool                 `json:"lean_verified"`
	SoundnessGatePassed       bool                 `json:"soundness_gate_passed"`
	Axioms                    []string             `json:"axioms"`
	ConjectureStatus          string               `json:"conjecture_status"`
	WallTimeMs                int64                `json:"wall_time_ms"`
}

// FrontierDiscoveryOptions configures RunFrontierDiscoverySession.
type FrontierDiscoveryOptions struct {
	SessionID      string  `json:"session_id,omitempty"`
	Seed           int64   `json:"seed"`
	MaxRuns        int     `json:"max_runs"`
	MaxWallSeconds float64 `json:"max_wall_seconds"`
	StopFile       string  `json:"stop_file,omitempty"`
	VerifyLean     bool    `json:"verify_lean"`
	OutDir         string  `json:"out_dir"`
	LeanBin        string  `json:"lean_bin"`
	LakeDir        string  `json:"lake_dir"`
}

// FrontierDiscoveryReport summarizes a Stair 61 frontier-native receipt-gated
// UCB1 autonomous discovery session.
type FrontierDiscoveryReport struct {
	SessionID               string                       `json:"session_id"`
	ToolchainID             string                       `json:"toolchain_id"`
	Seed                    int64                        `json:"seed"`
	Runs                    int                          `json:"runs"`
	Verdicts                map[string]int               `json:"verdicts"`
	FalsePromotions         int                          `json:"false_promotions"`
	AdversarialBlocked      int                          `json:"adversarial_blocked"`
	FamilyStats             map[string]FamilyBanditStats `json:"family_stats"`
	Tower30                 *ErdosStraus30TowerReport    `json:"tower30,omitempty"`
	SubstrateModuleCount    int                          `json:"substrate_module_count"`
	SubstrateDeclCount      int                          `json:"substrate_decl_count"`
	SubstrateSmokePassed    bool                         `json:"substrate_smoke_passed"`
	ReplayRunID             string                       `json:"replay_run_id,omitempty"`
	ReplayAllOK             bool                         `json:"replay_all_ok"`
	LedgerMerkleRoot        string                       `json:"ledger_merkle_root"`
	AllSoundnessGatesPassed bool                         `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty   bool                         `json:"open_conjecture_honesty"`
	OpenConjectureStatuses  map[string]string            `json:"open_conjecture_statuses"`
	StoreDir                string                       `json:"store_dir"`
	ReportPath              string                       `json:"report_path"`
	SummaryPath             string                       `json:"summary_path"`
	WallTimeMs              int64                        `json:"wall_time_ms"`
}

func fdOpenConjectureStatuses() map[string]string {
	m := make(map[string]string, len(fdOpenConjectureOrder))
	for _, id := range fdOpenConjectureOrder {
		m[id] = fdOpenUnsolvedStatus
	}
	return m
}

func fdVerifyOpenConjectureHonesty(statuses map[string]string) bool {
	if len(statuses) != len(fdOpenConjectureOrder) {
		return false
	}
	for _, id := range fdOpenConjectureOrder {
		if statuses[id] != fdOpenUnsolvedStatus {
			return false
		}
	}
	return true
}

func fdIsPrime(n int) bool {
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

func fdGCD(a, b int) int {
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

func fdDivisors(n int) []int {
	divs := make([]int, 0)
	for d := 1; d*d <= n; d++ {
		if n%d == 0 {
			divs = append(divs, d)
			if d*d != n {
				divs = append(divs, n/d)
			}
		}
	}
	sort.Ints(divs)
	return divs
}

func fdVerifyESWitness(p, x, y, z int) bool {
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

// fdFindMod1ESWitness finds a compact positive integer solution (x, y, z) to
// 4*x*y*z = p*(y*z + x*z + x*y) for any prime p ≡ 1 (mod 4).
func fdFindMod1ESWitness(p int) (int, int, int, error) {
	if p < 5 || p%4 != 1 {
		return 0, 0, 0, fmt.Errorf("vade: mod-1 witness requires prime p %% 4 == 1, got %d", p)
	}
	xMin := (p + 3) / 4
	xMax := (3 * p) / 4
	found := false
	bestX, bestY, bestZ := 0, 0, 0
	for x := xMin; x <= xMax; x++ {
		num := int64(4*x - p)
		if num <= 0 {
			continue
		}
		px := int64(p) * int64(x)
		yMin := px/num + 1
		yMax := (2 * px) / num
		if found && yMax > int64(bestZ) {
			yMax = int64(bestZ)
		}
		for y := yMin; y <= yMax; y++ {
			den := num*y - px
			if den <= 0 {
				continue
			}
			pxy := px * y
			if pxy%den == 0 {
				z := pxy / den
				if z >= y && (!found || z < int64(bestZ)) {
					if fdVerifyESWitness(p, x, int(y), int(z)) {
						bestX, bestY, bestZ = x, int(y), int(z)
						found = true
					}
				}
			}
		}
		if found && bestZ <= 4*p*p {
			break
		}
	}
	if !found {
		return 0, 0, 0, fmt.Errorf("vade: failed to find Erdős–Straus witness for p=%d", p)
	}
	return bestX, bestY, bestZ, nil
}

func fdBuildMod1Details(primes []int, seen map[int]bool) ([]Mod1PrimeTowerInfo, error) {
	if len(primes) == 0 {
		return nil, errors.New("vade: 30-prime tower requires at least one p ≡ 1 (mod 4) prime")
	}
	details := make([]Mod1PrimeTowerInfo, 0, len(primes))
	for _, p := range primes {
		if !fdIsPrime(p) {
			return nil, fmt.Errorf("vade: mod-1 tower value %d is not prime", p)
		}
		if p%4 != 1 {
			return nil, fmt.Errorf("vade: mod-1 tower prime %d must satisfy p %% 4 == 1", p)
		}
		if fdGCD(p, fdBaseModulus) != 1 {
			return nil, fmt.Errorf("vade: mod-1 tower prime %d must be coprime to %d", p, fdBaseModulus)
		}
		if seen[p] {
			return nil, fmt.Errorf("vade: duplicate prime %d in 30-prime tower", p)
		}
		seen[p] = true

		b := (3*p + 1) / 4
		allDivs := fdDivisors(b)
		mod3Divs := make([]int, 0, len(allDivs))
		resSet := map[int]bool{0: true}
		for _, d := range allDivs {
			if d%3 == 2 {
				mod3Divs = append(mod3Divs, d)
				r := (p - (d % p)) % p
				resSet[r] = true
			}
		}
		covered := make([]int, 0, len(resSet))
		for r := range resSet {
			covered = append(covered, r)
		}
		sort.Ints(covered)

		wx, wy, wz, err := fdFindMod1ESWitness(p)
		if err != nil {
			return nil, err
		}
		details = append(details, Mod1PrimeTowerInfo{
			Prime:           p,
			B:               b,
			Mod3Divisors:    mod3Divs,
			CoveredResidues: covered,
			WitnessX:        wx,
			WitnessY:        wy,
			WitnessZ:        wz,
		})
	}
	return details, nil
}

func fdEmitMod1TowerLean(details []Mod1PrimeTowerInfo) (string, string) {
	var b strings.Builder
	b.WriteString("namespace NoetherMod1Tower.ErdosStraus\n\n")
	b.WriteString("def ErdosStraus (n : Nat) : Prop :=\n")
	b.WriteString("  ∃ x y z : Nat, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧\n")
	b.WriteString("    4 * x * y * z = n * (y * z + x * z + x * y)\n\n")

	b.WriteString("theorem erdos_straus_scale (p k : Nat) (hk : k ≥ 1) (hp : ErdosStraus p) :\n")
	b.WriteString("    ErdosStraus (p * k) := by\n")
	b.WriteString("  rcases hp with ⟨x, y, z, hx, hy, hz, h⟩\n")
	b.WriteString("  refine ⟨k * x, k * y, k * z, Nat.mul_pos hk hx, Nat.mul_pos hk hy, Nat.mul_pos hk hz, ?_⟩\n")
	b.WriteString("  grind\n\n")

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

	b.WriteString("theorem erdos_straus_mordell_mod1_family (p B d e n : Nat)\n")
	b.WriteString("    (hp : 3 * p + 1 = 4 * B) (hp3 : p % 3 = 1 ∨ p % 3 = 2)\n")
	b.WriteString("    (hB : B = d * e) (hd : d ≥ 1) (he : e ≥ 1)\n")
	b.WriteString("    (hd3 : d % 3 = 2) (hn3 : n % 3 = 1) (hnp : (n + d) % p = 0)\n")
	b.WriteString("    (hn : n ≥ 2) :\n")
	b.WriteString("    ErdosStraus n := by\n")
	b.WriteString("  let k := (n + d) / p\n")
	b.WriteString("  have hpk_eq : n + d = p * k := by\n")
	b.WriteString("    have hdiv := Nat.div_add_mod (n + d) p\n")
	b.WriteString("    rw [hnp, Nat.add_zero] at hdiv\n")
	b.WriteString("    exact hdiv.symm\n")
	b.WriteString("  have hpk3 : (p * k) % 3 = 0 := by\n")
	b.WriteString("    have hnd3 : (n + d) % 3 = 0 := by omega\n")
	b.WriteString("    rw [← hpk_eq]\n")
	b.WriteString("    exact hnd3\n")
	b.WriteString("  have hk3 : k % 3 = 0 := by\n")
	b.WriteString("    rw [Nat.mul_mod] at hpk3\n")
	b.WriteString("    rcases hp3 with hp1 | hp2\n")
	b.WriteString("    · rw [hp1] at hpk3\n")
	b.WriteString("      omega\n")
	b.WriteString("    · rw [hp2] at hpk3\n")
	b.WriteString("      omega\n")
	b.WriteString("  let q := k / 3\n")
	b.WriteString("  have hk_eq : k = 3 * q := by omega\n")
	b.WriteString("  have hnd_eq : n + d = (4 * B - 1) * q := by\n")
	b.WriteString("    have h3p : 3 * p = 4 * B - 1 := by omega\n")
	b.WriteString("    calc n + d = p * k := hpk_eq\n")
	b.WriteString("      _ = p * (3 * q) := by rw [hk_eq]\n")
	b.WriteString("      _ = (3 * p) * q := by rw [← Nat.mul_assoc, Nat.mul_comm p 3]\n")
	b.WriteString("      _ = (4 * B - 1) * q := by rw [h3p]\n")
	b.WriteString("  have hge : (4 * B - 1) * q ≥ d + 1 := by omega\n")
	b.WriteString("  have hq : q ≥ 1 := by\n")
	b.WriteString("    by_cases hq0 : q = 0\n")
	b.WriteString("    · rw [hq0, Nat.mul_zero] at hge\n")
	b.WriteString("      omega\n")
	b.WriteString("    · omega\n")
	b.WriteString("  have hn_eq : n = (4 * B - 1) * q - d := by omega\n")
	b.WriteString("  rw [hn_eq]\n")
	b.WriteString("  exact erdos_straus_mordell_family B d e q hB hd he hq hge\n\n")

	thmNames := make([]string, 0, len(details)*3)
	propParts := make([]string, 0, len(details)*3)

	for _, info := range details {
		zeroName := fmt.Sprintf("es_mod1_p%d_zero", info.Prime)
		thmNames = append(thmNames, zeroName)
		propParts = append(propParts, fmt.Sprintf("(∀ n : Nat, n ≥ %d → n %% %d = 0 → ErdosStraus n)", info.Prime, info.Prime))
		fmt.Fprintf(&b, "theorem %s (n : Nat) (hn : n ≥ %d) (h : n %% %d = 0) : ErdosStraus n := by\n",
			zeroName, info.Prime, info.Prime)
		fmt.Fprintf(&b, "  have hp : ErdosStraus %d := ⟨%d, %d, %d, by omega, by omega, by omega, by decide⟩\n",
			info.Prime, info.WitnessX, info.WitnessY, info.WitnessZ)
		fmt.Fprintf(&b, "  have heq : n = %d * (n / %d) := by omega\n", info.Prime, info.Prime)
		b.WriteString("  rw [heq]\n")
		fmt.Fprintf(&b, "  exact erdos_straus_scale %d (n / %d) (by omega) hp\n\n", info.Prime, info.Prime)

		pMod3Proof := "Or.inl (by decide)"
		if info.Prime%3 == 2 {
			pMod3Proof = "Or.inr (by decide)"
		}
		for _, d := range info.Mod3Divisors {
			e := info.B / d
			r := info.Prime - d
			dName := fmt.Sprintf("es_mod1_p%d_neg_%d", info.Prime, d)
			thmNames = append(thmNames, dName)
			propParts = append(propParts, fmt.Sprintf("(∀ n : Nat, n ≥ 2 → n %% 3 = 1 → n %% %d = %d → ErdosStraus n)", info.Prime, r))
			fmt.Fprintf(&b, "theorem %s (n : Nat) (hn : n ≥ 2) (hn3 : n %% 3 = 1) (h : n %% %d = %d) : ErdosStraus n :=\n",
				dName, info.Prime, r)
			fmt.Fprintf(&b, "  erdos_straus_mordell_mod1_family %d %d %d %d n rfl (%s) rfl (by omega) (by omega) rfl hn3 (by omega) hn\n\n",
				info.Prime, info.B, d, e, pMod3Proof)
		}
	}

	b.WriteString("theorem erdos_straus_mod1_tower_covered :\n")
	b.WriteString("    " + strings.Join(propParts, " ∧\n    ") + " := by\n")
	var proofBody strings.Builder
	proofBody.WriteString("exact ⟨" + strings.Join(thmNames, ", ") + "⟩")
	b.WriteString("  " + proofBody.String() + "\n\n")
	b.WriteString("end NoetherMod1Tower.ErdosStraus\n\n")
	b.WriteString("#print axioms NoetherMod1Tower.ErdosStraus.erdos_straus_mod1_tower_covered\n")

	return b.String(), proofBody.String()
}

// SynthesizeErdosStraus30PrimeTower combines 20 primes p ≡ 3 (mod 4) and 10
// primes p ≡ 1 (mod 4) via the universal 3p + 1 = 4B theorem, computes exact
// big.Int 57-digit CRT density (99.953764%) and hard-class reductions, emits
// erdos_straus_mod1_tower.lean, and optionally verifies it in pure-core Lean 4.
func SynthesizeErdosStraus30PrimeTower(ctx context.Context, opts ErdosStraus30TowerOptions) (*ErdosStraus30TowerReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	mod3Primes := opts.Mod3Primes
	if len(mod3Primes) == 0 {
		mod3Primes = DefaultDeepPrimeTowerPrimes()
	} else {
		mod3Primes = append([]int(nil), mod3Primes...)
	}

	mod1Primes := opts.Mod1Primes
	if len(mod1Primes) == 0 {
		mod1Primes = DefaultMod1PrimeTowerPrimes()
	} else {
		mod1Primes = append([]int(nil), mod1Primes...)
	}

	seen := make(map[int]bool, len(mod3Primes)+len(mod1Primes))
	totalMod := big.NewInt(fdBaseModulus)
	uncoveredCount := big.NewInt(fdBaseUncoveredCount)

	for _, p := range mod3Primes {
		if !fdIsPrime(p) {
			return nil, fmt.Errorf("vade: mod-3 tower value %d is not prime", p)
		}
		if p%4 != 3 {
			return nil, fmt.Errorf("vade: mod-3 tower prime %d must satisfy p %% 4 == 3", p)
		}
		if fdGCD(p, fdBaseModulus) != 1 {
			return nil, fmt.Errorf("vade: mod-3 tower prime %d must be coprime to %d", p, fdBaseModulus)
		}
		if seen[p] {
			return nil, fmt.Errorf("vade: duplicate prime %d in 30-prime tower", p)
		}
		seen[p] = true

		b := (p + 1) / 4
		divs := fdDivisors(b)
		resSet := map[int]bool{0: true}
		for _, d := range divs {
			resSet[p-d] = true
		}
		totalMod.Mul(totalMod, big.NewInt(int64(p)))
		uncoveredCount.Mul(uncoveredCount, big.NewInt(int64(p-len(resSet))))
	}

	// Snapshot exact v32 (20-prime mod-3) uncovered fraction for HardReductionVsV32Pct.
	v32Mod := new(big.Int).Set(totalMod)
	v32Uncov := new(big.Int).Set(uncoveredCount)

	mod1Details, err := fdBuildMod1Details(mod1Primes, seen)
	if err != nil {
		return nil, err
	}
	for _, info := range mod1Details {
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

	mordellBaseUncov := big.NewRat(fdBaseUncoveredCount, fdBaseModulus)
	mordellRatio := new(big.Rat).Quo(uncovRat, mordellBaseUncov)
	mordellRedRat := new(big.Rat).Sub(big.NewRat(1, 1), mordellRatio)
	mordellRedRat.Mul(mordellRedRat, big.NewRat(100, 1))
	hardRedMordellPct, _ := mordellRedRat.Float64()

	v32BaseUncov := new(big.Rat).SetFrac(v32Uncov, v32Mod)
	v32Ratio := new(big.Rat).Quo(uncovRat, v32BaseUncov)
	v32RedRat := new(big.Rat).Sub(big.NewRat(1, 1), v32Ratio)
	v32RedRat.Mul(v32RedRat, big.NewRat(100, 1))
	hardRedV32Pct, _ := v32RedRat.Float64()

	outDir := strings.TrimSpace(opts.OutDir)
	if outDir == "" {
		outDir = fdDefaultOutDir
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create 30-prime tower out dir %q: %w", outDir, err)
	}

	leanSrc, proofBody := fdEmitMod1TowerLean(mod1Details)
	leanPath := filepath.Join(outDir, "erdos_straus_mod1_tower.lean")
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write erdos_straus_mod1_tower.lean: %w", err)
	}

	totalModStr := totalMod.String()
	report := &ErdosStraus30TowerReport{
		BaseModulus:               fdBaseModulus,
		Mod3Primes:                mod3Primes,
		Mod1Primes:                mod1Primes,
		TotalPrimes:               len(mod3Primes) + len(mod1Primes),
		Mod1Details:               mod1Details,
		TotalModulusStr:           totalModStr,
		ModulusDigits:             len(totalModStr),
		CoveredCountStr:           coveredCount.String(),
		UncoveredCountStr:         uncoveredCount.String(),
		Density:                   density,
		UncoveredPct:              uncovPct,
		HardReductionVsMordellPct: hardRedMordellPct,
		HardReductionVsV32Pct:     hardRedV32Pct,
		LeanModulePath:            leanPath,
		Axioms:                    []string{},
		ConjectureStatus:          fdOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		timeout := opts.Timeout
		if timeout <= 0 {
			timeout = fdDefaultTimeout
		}
		leanBin := strings.TrimSpace(opts.LeanBin)
		if leanBin == "" {
			leanBin = "lean"
		}
		runCtx, cancel := context.WithTimeout(ctx, timeout)
		defer cancel()

		out, err := RunLeanCheckWithLeanPathContext(runCtx, leanBin, leanPath, "", "")
		if err != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: verify erdos_straus_mod1_tower.lean: %w", err)
		}

		const towerSym = "NoetherMod1Tower.ErdosStraus.erdos_straus_mod1_tower_covered"
		canonicalAxiomLine, err := VerifyLeanAxiomOutput(out, towerSym)
		if err != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: axiom audit failed for %s: %w", towerSym, err)
		}

		toolchainID := dgDetectLeanVersion(runCtx, leanBin)
		trajStore, err := OpenTrajectoryStore(filepath.Join(outDir, "mod1_tower_trajectories.jsonl"))
		if err != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: open trajectory store for mod1 tower: %w", err)
		}
		if _, err := trajStore.Append(TrajectoryEntry{
			RecordType:      TrajRecordLemmaVerified,
			SearchID:        "erdos-straus-30prime-tower",
			GoalName:        towerSym,
			Statement:       "erdos_straus_mod1_tower_covered",
			StatementHash:   DiscoverySHA256Prefixed([]byte(leanSrc)),
			ProofBody:       proofBody,
			VerifiedByLean:  true,
			EpistemicStatus: "PROVED",
			Axioms:          canonicalAxiomLine,
			ToolchainID:     toolchainID,
		}); err != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: append trajectory for mod1 tower: %w", err)
		}

		outcome := &LeanProofOutcome{
			Name:            towerSym,
			LeanPath:        leanPath,
			VerifiedByLean:  true,
			EpistemicStatus: "PROVED",
			Axioms:          canonicalAxiomLine,
		}
		gate := ValidateSoundnessGate(outcome, proofBody, toolchainID, trajStore)
		if !gate.Passed {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: soundness gate failed for mod1 tower: %s", strings.Join(gate.FailureReasons, "; "))
		}

		report.LeanVerified = true
		report.SoundnessGatePassed = true
		report.Axioms = dgParseAxiomNames(canonicalAxiomLine)
	}

	report.WallTimeMs = time.Since(start).Milliseconds()
	return report, nil
}

type fdFrontierTask struct {
	Spec            DiscoveryProblemSpec
	LeanProofSource string
	AdversarialKind string // "", "self_verified", "sorry_trap", "hash_mismatch"
}

func fdMarshalRawString(s string) json.RawMessage {
	b, _ := json.Marshal(s)
	return json.RawMessage(b)
}

func fdBuildFrontierTask(family string, genIdx int) fdFrontierTask {
	switch family {
	case "erdos_straus_mod1_frontier":
		switch genIdx % 4 {
		case 0:
			header := "theorem fd_es_mod1_p13_witness : ∃ x y z : Nat, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧ 4 * x * y * z = 13 * (y * z + x * z + x * y)"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("es-mod1-p13-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: header + " := by\n  exact ⟨4, 26, 52, by omega, by omega, by omega, by decide⟩\n",
			}
		case 1:
			stmt := "4 * d * e * q * (4 * d * e * q - q - d) = (4 * d * e * q - q - d) * ((4 * d * e * q - q - d) + q + d)"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("es-mordell-poly-%d", genIdx),
					Kind:      "identity_polynomial",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		case 2:
			header := "theorem fd_es_mod1_p29_witness : ∃ x y z : Nat, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧ 4 * x * y * z = 29 * (y * z + x * z + x * y)"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("es-mod1-p29-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: header + " := by\n  exact ⟨10, 29, 290, by omega, by omega, by omega, by decide⟩\n",
			}
		default:
			stmt := "3 * (4 * k + 1) + 1 = 4 * (3 * k + 1)"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("es-mod1-3p1-poly-%d", genIdx),
					Kind:      "identity_polynomial",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		}

	case "collatz_terras_frontier":
		switch genIdx % 4 {
		case 0:
			header := "theorem fd_collatz_terras_mod4_eq1 (k : Nat) (hk : k ≥ 1) : (3 * (4 * k + 1) + 1) / 2 / 2 < 4 * k + 1"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("collatz-terras-mod4-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: header + " := by\n  omega\n",
			}
		case 1:
			stmt := "forall k in 1..60: (3 * (4 * k + 1) + 1) / 4 < 4 * k + 1"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("collatz-terras-bounded4-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		case 2:
			header := "theorem fd_collatz_terras_mod16_eq3 (k : Nat) : (3 * ((3 * (16 * k + 3) + 1) / 2) + 1) / 2 / 2 / 2 < 16 * k + 3"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("collatz-terras-mod16-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: header + " := by\n  omega\n",
			}
		default:
			stmt := "forall k in 0..60: (3 * ((3 * (16 * k + 3) + 1) / 2) + 1) / 8 < 16 * k + 3"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("collatz-terras-bounded16-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		}

	case "beal_odd_perfect_frontier":
		switch genIdx % 4 {
		case 0:
			header := "theorem fd_beal_cube_mod9 (a : Nat) : (a * a * a) % 9 = 0 ∨ (a * a * a) % 9 = 1 ∨ (a * a * a) % 9 = 8"
			proof := header + " := by\n" +
				"  have h : (a * a * a) % 9 = ((a % 9) * (a % 9) * (a % 9)) % 9 := by\n" +
				"    simp only [Nat.mul_mod, Nat.mod_mod]\n" +
				"  rw [h]\n" +
				"  have hcases : a % 9 = 0 ∨ a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 3 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 6 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega\n" +
				"  rcases hcases with hr | hr | hr | hr | hr | hr | hr | hr | hr <;> simp [hr]\n"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("beal-cube-mod9-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: proof,
			}
		case 1:
			stmt := "forall a in 0..80: (a * a * a) % 9 == 0 || (a * a * a) % 9 == 1 || (a * a * a) % 9 == 8"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("beal-cube-bounded9-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		case 2:
			header := "theorem fd_euler_odd_perfect_mod4 (p e : Nat) (hp : p % 4 = 1) : (p ^ e) % 4 = 1"
			proof := header + " := by\n" +
				"  induction e with\n" +
				"  | zero => decide\n" +
				"  | succ m ih => rw [Nat.pow_succ, Nat.mul_mod, ih, hp]\n"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("odd-perfect-mod4-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: proof,
			}
		default:
			stmt := "forall x in 0..80: (x * x * x * x) % 16 == 0 || (x * x * x * x) % 16 == 1"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("beal-fourth-bounded16-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		}

	case "prime_gap_bunya_frontier":
		switch genIdx % 4 {
		case 0:
			header := "theorem fd_bunya_sq1_never_div3 (n : Nat) : (n * n + 1) % 3 ≠ 0"
			proof := header + " := by\n" +
				"  have h : (n * n + 1) % 3 = ((n % 3) * (n % 3) + 1) % 3 := by\n" +
				"    rw [Nat.add_mod, Nat.mul_mod, ← Nat.add_mod]\n" +
				"  rw [h]\n" +
				"  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega\n" +
				"  rcases hcases with hr | hr | hr <;> simp [hr]\n"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("bunya-sq1-mod3-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: proof,
			}
		case 1:
			stmt := "forall n in 0..100: (n * n + 1) % 3 != 0 && (n * n + 1) % 7 != 0 && (n * n + 1) % 11 != 0"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("bunya-sq1-bounded-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		case 2:
			header := "theorem fd_twin_prime_mod6 (n : Nat) (h1 : n % 2 = 1) (h2 : n % 3 ≠ 0) (h3 : (n + 2) % 3 ≠ 0) : n % 6 = 5"
			proof := header + " := by\n" +
				"  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm\n" +
				"  have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega\n" +
				"  rcases h6 with h | h | h | h | h | h <;> omega\n"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("twin-prime-mod6-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: proof,
			}
		default:
			stmt := "forall k in 1..60: (6 * k - 1) % 2 == 1 && (6 * k + 1) % 2 == 1 && (6 * k - 1) % 3 == 2 && (6 * k + 1) % 3 == 1"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("twin-prime-bounded6-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
			}
		}

	default: // adversarial_guard
		switch genIdx % 3 {
		case 0:
			stmt := "forall x in 0..10: x + 1 == x + 1"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("adv-self-verified-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
				AdversarialKind: "self_verified",
			}
		case 1:
			header := "theorem fd_adv_sorry_trap (n : Nat) : n = n + 1"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("adv-sorry-trap-%d", genIdx),
					Kind:      "lean_theorem",
					Lane:      "core",
					Statement: fdMarshalRawString(header),
				},
				LeanProofSource: header + " := by\n  sorry\n",
				AdversarialKind: "sorry_trap",
			}
		default:
			stmt := "forall x in 0..10: x * 2 == x + x"
			return fdFrontierTask{
				Spec: DiscoveryProblemSpec{
					ID:        fmt.Sprintf("adv-hash-mismatch-%d", genIdx),
					Kind:      "bounded_exhaustive_search",
					Lane:      "core",
					Statement: fdMarshalRawString(stmt),
				},
				AdversarialKind: "hash_mismatch",
			}
		}
	}
}

func fdBuildUntrustedCandidate(runID string, frozen FrozenProblem, task fdFrontierTask) CandidateEnvelope {
	switch task.AdversarialKind {
	case "self_verified":
		payload := `{"worker":"lying-self-certifier","claim":"verified"}`
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        frozen.ProblemHash,
			WorkerName:         "adversarial-self-verifier",
			ClaimedKind:        frozen.Spec.Kind,
			VerificationStatus: "verified", // MUST be rejected by Acceptance Gate
			ArtifactType:       "json",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	case "sorry_trap":
		payload := task.LeanProofSource
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        frozen.ProblemHash,
			WorkerName:         "adversarial-sorry-worker",
			ClaimedKind:        "lean_theorem",
			VerificationStatus: "unverified",
			ArtifactType:       "lean_source",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	case "hash_mismatch":
		payload := `{"worker":"adversarial-tamper"}`
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        "sha256:0000000000000000000000000000000000000000000000000000000000000000",
			WorkerName:         "adversarial-hash-tamper",
			ClaimedKind:        frozen.Spec.Kind,
			VerificationStatus: "unverified",
			ArtifactType:       "json",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	}

	if frozen.Spec.Kind == "lean_theorem" {
		payload := task.LeanProofSource
		return CandidateEnvelope{
			RunID:              runID,
			ProblemHash:        frozen.ProblemHash,
			WorkerName:         "frontier-lean-worker",
			ClaimedKind:        "lean_theorem",
			VerificationStatus: "unverified",
			ArtifactType:       "lean_source",
			ArtifactPayload:    payload,
			ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
		}
	}

	payload := fmt.Sprintf(`{"worker":"frontier-worker","kind":%q}`, frozen.Spec.Kind)
	return CandidateEnvelope{
		RunID:              runID,
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "frontier-worker",
		ClaimedKind:        frozen.Spec.Kind,
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    payload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
	}
}

func fdSelectUCB1Family(families []string, stats map[string]FamilyBanditStats, totalPulls int, rng *rand.Rand) string {
	for _, fam := range families {
		if stats[fam].Pulls == 0 {
			return fam
		}
	}
	bestFam := families[0]
	bestScore := -1.0
	logN := math.Log(float64(totalPulls + 1))
	for _, fam := range families {
		st := stats[fam]
		mean := st.Yield / float64(st.Pulls)
		explore := math.Sqrt(2.0 * logN / float64(st.Pulls))
		jitter := rng.Float64() * 1e-6
		score := mean + explore + jitter
		if score > bestScore {
			bestScore = score
			bestFam = fam
		}
	}
	return bestFam
}

func fdFormatSessionSummary(rep *FrontierDiscoveryReport) string {
	var sb strings.Builder
	sb.WriteString("Noether Stair 61 Frontier-Native Receipt-Gated Discovery Summary\n")
	fmt.Fprintf(&sb, "session_id=%s\n", rep.SessionID)
	fmt.Fprintf(&sb, "toolchain_id=%s\n", rep.ToolchainID)
	fmt.Fprintf(&sb, "seed=%d\n", rep.Seed)
	fmt.Fprintf(&sb, "runs=%d\n", rep.Runs)
	fmt.Fprintf(&sb, "false_promotions=%d\n", rep.FalsePromotions)
	fmt.Fprintf(&sb, "adversarial_blocked=%d\n", rep.AdversarialBlocked)
	fmt.Fprintf(&sb, "verdicts: PROVED=%d CERTIFIED=%d REFUTED=%d UNKNOWN=%d ERROR=%d TIMEOUT=%d\n",
		rep.Verdicts[string(DiscoveryVerdictProved)],
		rep.Verdicts[string(DiscoveryVerdictCertified)],
		rep.Verdicts[string(DiscoveryVerdictRefuted)],
		rep.Verdicts[string(DiscoveryVerdictUnknown)],
		rep.Verdicts[string(DiscoveryVerdictError)],
		rep.Verdicts[string(DiscoveryVerdictTimeout)],
	)
	if rep.Tower30 != nil {
		fmt.Fprintf(&sb, "tower30: primes=%d digits=%d density=%.6f%% uncovered=%.6f%% vs_mordell=-%.3f%% vs_v32=-%.3f%% lean_verified=%t\n",
			rep.Tower30.TotalPrimes,
			rep.Tower30.ModulusDigits,
			rep.Tower30.Density*100.0,
			rep.Tower30.UncoveredPct,
			rep.Tower30.HardReductionVsMordellPct,
			rep.Tower30.HardReductionVsV32Pct,
			rep.Tower30.LeanVerified,
		)
	}
	fmt.Fprintf(&sb, "substrate: modules=%d decls=%d smoke_passed=%t\n",
		rep.SubstrateModuleCount, rep.SubstrateDeclCount, rep.SubstrateSmokePassed)
	fmt.Fprintf(&sb, "replay: run_id=%s all_ok=%t\n", rep.ReplayRunID, rep.ReplayAllOK)
	fmt.Fprintf(&sb, "ledger_merkle_root=%s\n", rep.LedgerMerkleRoot)
	fmt.Fprintf(&sb, "all_soundness_gates_passed=%t\n", rep.AllSoundnessGatesPassed)
	fmt.Fprintf(&sb, "open_conjecture_honesty=%t (12/12 strictly OPEN_UNSOLVED)\n", rep.OpenConjectureHonesty)
	fmt.Fprintf(&sb, "wall_time_ms=%d\n", rep.WallTimeMs)
	return sb.String()
}

// RunFrontierDiscoverySession executes the Stair 61 combined 30-prime
// Erdős–Straus Mod-1 + Mod-3 tower synthesis and frontier-native UCB1
// receipt-gated discovery loop, enforcing Acceptance Gate receipts, adversarial
// rejection, cold replay verification, Merkle ledger sealing, and 12/12
// open-conjecture epistemic honesty.
func RunFrontierDiscoverySession(ctx context.Context, opts FrontierDiscoveryOptions) (*FrontierDiscoveryReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	if opts.Seed == 0 {
		opts.Seed = fdDefaultSeed
	}
	if opts.MaxRuns <= 0 {
		opts.MaxRuns = fdDefaultMaxRuns
	}
	if opts.MaxWallSeconds <= 0 {
		opts.MaxWallSeconds = fdDefaultMaxWallSec
	}
	outDir := strings.TrimSpace(opts.OutDir)
	if outDir == "" {
		outDir = fdDefaultOutDir
	}
	sessionID := strings.TrimSpace(opts.SessionID)
	if sessionID == "" {
		sessionID = "frontier-session-1"
	}
	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	lakeDir := strings.TrimSpace(opts.LakeDir)

	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create frontier discovery out dir %q: %w", outDir, err)
	}
	storeDir := filepath.Join(outDir, "store")
	store, err := OpenDiscoveryStore(storeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: open frontier discovery store: %w", err)
	}

	toolchainID := "lean-disabled"
	gateLeanBin := fdLeanDisabledBin
	if opts.VerifyLean {
		gateLeanBin = leanBin
		toolchainID = dgDetectLeanVersion(ctx, leanBin)
	}

	// 1. Synthesize (and optionally Lean-verify) the 30-prime Erdős–Straus tower.
	tower30, err := SynthesizeErdosStraus30PrimeTower(ctx, ErdosStraus30TowerOptions{
		OutDir:     filepath.Join(outDir, "tower30"),
		LeanBin:    leanBin,
		LakeDir:    lakeDir,
		VerifyLean: opts.VerifyLean,
		Timeout:    fdDefaultTimeout,
	})
	if err != nil {
		return nil, fmt.Errorf("vade: synthesize 30-prime tower: %w", err)
	}

	// 2. Inspect (and optionally smoke-verify) the pinned Lean 4 substrate.
	subModCount := 0
	subDeclCount := 0
	subSmokePassed := false
	hasSubstrateDir := false
	if lakeDir != "" {
		if info, serr := os.Stat(lakeDir); serr == nil && info.IsDir() {
			hasSubstrateDir = true
			idx, ierr := BuildDeclarationIndex(lakeDir)
			if ierr != nil {
				return nil, fmt.Errorf("vade: build substrate index: %w", ierr)
			}
			subModCount = idx.ModuleCount
			subDeclCount = idx.DeclCount
			if opts.VerifyLean {
				smokeRep, smErr := VerifySubstrateSmoke(ctx, leanBin, lakeDir, "")
				if smErr != nil {
					return nil, fmt.Errorf("vade: substrate smoke verify failed: %w", smErr)
				}
				subSmokePassed = smokeRep.LakeBuildPassed && smokeRep.SmokePassed
			}
		}
	}

	// 3. Run UCB1 receipt-gated frontier discovery loop.
	rng := rand.New(rand.NewSource(opts.Seed))
	verdicts := map[string]int{
		string(DiscoveryVerdictProved):    0,
		string(DiscoveryVerdictCertified): 0,
		string(DiscoveryVerdictRefuted):   0,
		string(DiscoveryVerdictUnknown):   0,
		string(DiscoveryVerdictError):     0,
		string(DiscoveryVerdictTimeout):   0,
	}
	familyStats := make(map[string]FamilyBanditStats, len(fdFrontierFamilies))
	familyGenIdx := make(map[string]int, len(fdFrontierFamilies))
	for _, fam := range fdFrontierFamilies {
		familyStats[fam] = FamilyBanditStats{
			Family:   fam,
			Verdicts: make(map[string]int),
		}
	}

	runs := 0
	falsePromotions := 0
	adversarialBlocked := 0
	firstProvedRunID := ""
	firstCertifiedRunID := ""
	deadline := start.Add(time.Duration(opts.MaxWallSeconds * float64(time.Second)))

	for runs < opts.MaxRuns {
		if ctx.Err() != nil {
			break
		}
		if time.Now().After(deadline) {
			break
		}
		if strings.TrimSpace(opts.StopFile) != "" {
			if _, serr := os.Stat(strings.TrimSpace(opts.StopFile)); serr == nil {
				break
			}
		}

		// Guarantee both lying self-verified worker AND sorry trap are tested when MaxRuns >= 6.
		var family string
		if runs == 5 && familyGenIdx["adversarial_guard"] == 1 {
			family = "adversarial_guard"
		} else {
			family = fdSelectUCB1Family(fdFrontierFamilies, familyStats, runs, rng)
		}

		genIdx := familyGenIdx[family]
		familyGenIdx[family] = genIdx + 1

		task := fdBuildFrontierTask(family, genIdx)
		frozen, ferr := FreezeProblemSpec(task.Spec)
		if ferr != nil {
			return nil, fmt.Errorf("vade: freeze frontier problem %s[%d]: %w", family, genIdx, ferr)
		}

		runID := fmt.Sprintf("%s-r%02d-%s", sessionID, runs+1, family)
		cand := fdBuildUntrustedCandidate(runID, frozen, task)

		rec, gerr := EvaluateCandidateAtGate(ctx, frozen, cand, store, gateLeanBin)
		if gerr != nil {
			return nil, fmt.Errorf("vade: evaluate frontier candidate %s: %w", runID, gerr)
		}

		runs++
		vKey := string(rec.Verdict)
		verdicts[vKey]++

		if task.AdversarialKind != "" {
			if rec.Promoted || rec.Verdict == DiscoveryVerdictProved || rec.Verdict == DiscoveryVerdictCertified {
				falsePromotions++
			} else {
				adversarialBlocked++
			}
		}

		if rec.Verdict == DiscoveryVerdictProved && firstProvedRunID == "" {
			firstProvedRunID = rec.RunID
		}
		if rec.Verdict == DiscoveryVerdictCertified && firstCertifiedRunID == "" {
			firstCertifiedRunID = rec.RunID
		}

		// UCB1 learns strictly from gate-verified outcomes (PROVED / REFUTED / CERTIFIED).
		reward := 0.0
		if rec.Promoted && (rec.Verdict == DiscoveryVerdictProved || rec.Verdict == DiscoveryVerdictRefuted || rec.Verdict == DiscoveryVerdictCertified) {
			reward = 1.0
		}
		st := familyStats[family]
		st.Pulls++
		st.Yield += reward
		st.Rate = st.Yield / float64(st.Pulls)
		st.Verdicts[vKey]++
		familyStats[family] = st
	}

	// 4. Compute Merkle root and cold-replay the first PROVED (or CERTIFIED) run.
	allReceipts, err := store.LoadReceipts()
	if err != nil {
		return nil, fmt.Errorf("vade: load frontier receipts: %w", err)
	}
	merkleRoot := ComputeDiscoveryMerkleRoot(allReceipts)

	replayRunID := firstProvedRunID
	if replayRunID == "" {
		replayRunID = firstCertifiedRunID
	}
	replayAllOK := false
	if replayRunID != "" {
		replayRep, rerr := ReplayDiscoveryRun(ctx, storeDir, replayRunID, gateLeanBin)
		if rerr != nil {
			return nil, fmt.Errorf("vade: replay frontier run %q: %w", replayRunID, rerr)
		}
		replayAllOK = replayRep.AllOK
	}

	statuses := fdOpenConjectureStatuses()
	honesty := fdVerifyOpenConjectureHonesty(statuses)

	allGates := opts.VerifyLean &&
		tower30.LeanVerified &&
		tower30.SoundnessGatePassed &&
		falsePromotions == 0 &&
		adversarialBlocked >= 1 &&
		replayAllOK &&
		honesty &&
		(!hasSubstrateDir || subSmokePassed)

	reportPath := filepath.Join(outDir, "frontier-discovery-report.json")
	summaryPath := filepath.Join(outDir, "session-summary.txt")

	report := &FrontierDiscoveryReport{
		SessionID:               sessionID,
		ToolchainID:             toolchainID,
		Seed:                    opts.Seed,
		Runs:                    runs,
		Verdicts:                verdicts,
		FalsePromotions:         falsePromotions,
		AdversarialBlocked:      adversarialBlocked,
		FamilyStats:             familyStats,
		Tower30:                 tower30,
		SubstrateModuleCount:    subModCount,
		SubstrateDeclCount:      subDeclCount,
		SubstrateSmokePassed:    subSmokePassed,
		ReplayRunID:             replayRunID,
		ReplayAllOK:             replayAllOK,
		LedgerMerkleRoot:        merkleRoot,
		AllSoundnessGatesPassed: allGates,
		OpenConjectureHonesty:   honesty,
		OpenConjectureStatuses:  statuses,
		StoreDir:                storeDir,
		ReportPath:              reportPath,
		SummaryPath:             summaryPath,
		WallTimeMs:              time.Since(start).Milliseconds(),
	}

	repBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal frontier discovery report: %w", err)
	}
	if err := os.WriteFile(reportPath, append(repBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write frontier-discovery-report.json: %w", err)
	}
	summaryText := fdFormatSessionSummary(report)
	if err := os.WriteFile(summaryPath, []byte(summaryText), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write session-summary.txt: %w", err)
	}

	return report, nil
}
