package vade

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"
)

// ---------------------------------------------------------------- Type-II Salez–Mordell (7p + 1 = 4B, n mod 7 ∈ {1,2,4})

// ESTypeIIDivisor stores a Type-II Mordell factorization B = D * E (where 7*p + 1 = 4*B)
// with (TargetMod7 + D) ≡ 0 (mod 7), covering n ≡ Residue (mod p) for n ≡ TargetMod7 (mod 7).
type ESTypeIIDivisor struct {
	D          int `json:"d"`
	E          int `json:"e"`
	Residue    int `json:"residue"`
	TargetMod7 int `json:"target_mod7"` // 1, 2, or 4
}

// ESTypeIIPrimeSpec holds the discovered Type-II Salez–Mordell witness for a prime p ≡ 1 (mod 4),
// unlocking primes skipped by Type-I Mordell-mod-1 (such as p = 137 where 3p+1 = 4*103).
type ESTypeIIPrimeSpec struct {
	Prime          int               `json:"prime"`
	B              int               `json:"b"`
	WitnessX       int               `json:"witness_x"`
	WitnessY       int               `json:"witness_y"`
	WitnessZ       int               `json:"witness_z"`
	Divisors       []ESTypeIIDivisor `json:"divisors"`
	CoveredMod7_1  int               `json:"covered_mod7_1"` // includes 0 mod p
	CoveredMod7_2  int               `json:"covered_mod7_2"` // includes 0 mod p
	CoveredMod7_4  int               `json:"covered_mod7_4"` // includes 0 mod p
}

// EmitMordellTypeIILeanModule emits the pure-core Lean 4.37.1 module MordellTypeII
// into $NOETHER_HOME/library/ (leaving pinned substrate/ completely untouched).
func EmitMordellTypeIILeanModule() (string, string) {
	src := `import NoetherSubstrate.MordellErdosStraus
import NoetherSubstrate.MordellExtended

open NoetherSubstrate.MordellErdosStraus
open NoetherSubstrate.MordellExtended

theorem erdos_straus_mordell_type2_mod7 (p B d e n : Nat)
    (hp : 7 * p + 1 = 4 * B) (hp7 : p % 7 ≠ 0)
    (hB : B = d * e) (hd : d ≥ 1) (he : e ≥ 1)
    (hnd7 : (n + d) % 7 = 0) (hnp : (n + d) % p = 0)
    (hn : n ≥ 2) :
    ErdosStraus n := by
  let k := (n + d) / p
  have hpk_eq : n + d = p * k := by
    have hdiv := Nat.div_add_mod (n + d) p
    rw [hnp, Nat.add_zero] at hdiv
    exact hdiv.symm
  have hpk7 : (p * k) % 7 = 0 := by
    rw [← hpk_eq]
    exact hnd7
  have hk7 : k % 7 = 0 := by
    rw [Nat.mul_mod] at hpk7
    have hpm : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by omega
    rcases hpm with h1 | h2 | h3 | h4 | h5 | h6
    · rw [h1] at hpk7; omega
    · rw [h2] at hpk7; omega
    · rw [h3] at hpk7; omega
    · rw [h4] at hpk7; omega
    · rw [h5] at hpk7; omega
    · rw [h6] at hpk7; omega
  let q := k / 7
  have hk_eq : k = 7 * q := by omega
  have hnd_eq : n + d = (4 * B - 1) * q := by
    have h7p : 7 * p = 4 * B - 1 := by omega
    calc n + d = p * k := hpk_eq
      _ = p * (7 * q) := by rw [hk_eq]
      _ = (7 * p) * q := by rw [← Nat.mul_assoc, Nat.mul_comm p 7]
      _ = (4 * B - 1) * q := by rw [h7p]
  have hge : (4 * B - 1) * q ≥ d + 1 := by omega
  have hq : q ≥ 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hge
      omega
    · omega
  have hn_eq : n = (4 * B - 1) * q - d := by omega
  rw [hn_eq]
  exact erdos_straus_mordell_family B d e q hB hd he hq hge
`
	return "MordellTypeII", src
}

// SynthesizeESTypeIIPrime computes the Type-II Salez–Mordell proof witness for
// a prime p >= 11 with p ≡ 1 (mod 4) and p % 7 != 0 (including p = 137).
func SynthesizeESTypeIIPrime(p int) (ESTypeIIPrimeSpec, error) {
	if p < 11 || p%4 != 1 || p%7 == 0 || !ptIsPrime(p) {
		return ESTypeIIPrimeSpec{}, fmt.Errorf("vade: invalid Type-II ES prime %d (need prime >= 11, p≡1 mod 4, p%%7≠0)", p)
	}
	b := (7*p + 1) / 4
	divs := ptDivisors(b)
	seen := map[[2]int]bool{}
	chosen := make([]ESTypeIIDivisor, 0)
	cnt := map[int]int{1: 1, 2: 1, 4: 1} // residue 0 mod p always covered

	for _, r7 := range []int{1, 2, 4} {
		for _, d := range divs {
			if d <= 0 || b%d != 0 || (d+r7)%7 != 0 {
				continue
			}
			res := (p - (d % p)) % p
			if res == 0 {
				continue
			}
			key := [2]int{r7, res}
			if seen[key] {
				continue
			}
			seen[key] = true
			chosen = append(chosen, ESTypeIIDivisor{
				D:          d,
				E:          b / d,
				Residue:    res,
				TargetMod7: r7,
			})
			cnt[r7]++
		}
	}
	if len(chosen) == 0 {
		return ESTypeIIPrimeSpec{}, fmt.Errorf("vade: no Type-II divisors found for p=%d (B=%d)", p, b)
	}
	sort.Slice(chosen, func(i, j int) bool {
		if chosen[i].TargetMod7 != chosen[j].TargetMod7 {
			return chosen[i].TargetMod7 < chosen[j].TargetMod7
		}
		return chosen[i].Residue < chosen[j].Residue
	})
	x, y, z, err := fsFindESWitness(p)
	if err != nil {
		return ESTypeIIPrimeSpec{}, err
	}
	if !ptVerifyESWitness(p, x, y, z) {
		return ESTypeIIPrimeSpec{}, fmt.Errorf("vade: ES witness verification failed for Type-II p=%d", p)
	}
	return ESTypeIIPrimeSpec{
		Prime:         p,
		B:             b,
		WitnessX:      x,
		WitnessY:      y,
		WitnessZ:      z,
		Divisors:      chosen,
		CoveredMod7_1: cnt[1],
		CoveredMod7_2: cnt[2],
		CoveredMod7_4: cnt[4],
	}, nil
}

// DiscoverESTypeIIPrimes discovers count primes >= minPrime solvable via Type-II Salez–Mordell.
func DiscoverESTypeIIPrimes(minPrime, count int) ([]ESTypeIIPrimeSpec, error) {
	if minPrime < 11 {
		minPrime = 11
	}
	if count <= 0 {
		return nil, fmt.Errorf("vade: type2 count must be >= 1")
	}
	out := make([]ESTypeIIPrimeSpec, 0, count)
	for p := minPrime; len(out) < count; p++ {
		if p > minPrime+200000 {
			return nil, fmt.Errorf("vade: exceeded search bound for Type-II ES primes from %d", minPrime)
		}
		if p%4 != 1 || p%7 == 0 || !ptIsPrime(p) {
			continue
		}
		sp, err := SynthesizeESTypeIIPrime(p)
		if err != nil {
			continue
		}
		out = append(out, sp)
	}
	return out, nil
}

// EmitESTypeIILeanModule emits a zero-warning pure-core Lean 4.37.1 module SynthESTypeIIMod<p>
// importing NoetherLib.MordellTypeII.
func EmitESTypeIILeanModule(spec ESTypeIIPrimeSpec) (string, string) {
	p := spec.Prime
	modName := fmt.Sprintf("SynthESTypeIIMod%d", p)
	var sb strings.Builder
	sb.WriteString("import NoetherSubstrate.MordellErdosStraus\n")
	sb.WriteString("import NoetherSubstrate.MordellExtended\n")
	sb.WriteString("import NoetherLib.MordellTypeII\n\n")
	sb.WriteString("open NoetherSubstrate.MordellErdosStraus\n")
	sb.WriteString("open NoetherSubstrate.MordellExtended\n\n")

	fmt.Fprintf(&sb, "theorem es_type2_mod%d_0 (n : Nat) (hn : n ≥ 2) (h : n %% %d = 0) : ErdosStraus n := by\n", p, p)
	fmt.Fprintf(&sb, "  have hp : ErdosStraus %d := ⟨%d, %d, %d, by omega, by omega, by omega, rfl⟩\n",
		p, spec.WitnessX, spec.WitnessY, spec.WitnessZ)
	fmt.Fprintf(&sb, "  have heq : n = %d * (n / %d) := by omega\n", p, p)
	sb.WriteString("  rw [heq]\n")
	fmt.Fprintf(&sb, "  exact erdos_straus_mul %d (n / %d) (by omega) hp\n\n", p, p)

	for _, dv := range spec.Divisors {
		fmt.Fprintf(&sb, "theorem es_type2_mod%d_m7_%d_r%d (n : Nat) (hn : n ≥ 2) (hn7 : n %% 7 = %d) (h : n %% %d = %d) : ErdosStraus n :=\n",
			p, dv.TargetMod7, dv.Residue, dv.TargetMod7, p, dv.Residue)
		fmt.Fprintf(&sb, "  erdos_straus_mordell_type2_mod7 %d %d %d %d n rfl (by omega) rfl (by omega) (by omega) (by omega) (by omega) hn\n\n",
			p, spec.B, dv.D, dv.E)
	}
	return modName, sb.String()
}

// ComputeExactESCombinedWithTypeII computes exact CRT math/big.Rat covering density
// across the 30-prime base tower, Type-I primes, and Type-II primes (partitioned across
// the 3 disjoint n mod 7 ∈ {1, 2, 4} branches of the 6 Mordell exceptional classes mod 840).
func ComputeExactESCombinedWithTypeII(typeI []ESMod1PrimeSpec, typeII []ESTypeIIPrimeSpec) ExactCoverageRatio {
	baseRat, baseMod := ComputeBase30TowerUncoveredRat()
	u1 := new(big.Rat).Set(baseRat)
	u2 := new(big.Rat).Set(baseRat)
	u4 := new(big.Rat).Set(baseRat)
	modProd := new(big.Int).Set(baseMod)

	seenPrime := map[int]bool{}
	for _, sp := range typeI {
		if seenPrime[sp.Prime] {
			continue
		}
		seenPrime[sp.Prime] = true
		rem := int64(sp.Prime - sp.CoveredClasses)
		if rem < 0 {
			rem = 0
		}
		f := big.NewRat(rem, int64(sp.Prime))
		u1.Mul(u1, f)
		u2.Mul(u2, f)
		u4.Mul(u4, f)
		modProd.Mul(modProd, big.NewInt(int64(sp.Prime)))
	}
	for _, sp := range typeII {
		if seenPrime[sp.Prime] {
			continue
		}
		seenPrime[sp.Prime] = true
		p64 := int64(sp.Prime)
		r1 := p64 - int64(sp.CoveredMod7_1)
		r2 := p64 - int64(sp.CoveredMod7_2)
		r4 := p64 - int64(sp.CoveredMod7_4)
		if r1 < 0 {
			r1 = 0
		}
		if r2 < 0 {
			r2 = 0
		}
		if r4 < 0 {
			r4 = 0
		}
		u1.Mul(u1, big.NewRat(r1, p64))
		u2.Mul(u2, big.NewRat(r2, p64))
		u4.Mul(u4, big.NewRat(r4, p64))
		modProd.Mul(modProd, big.NewInt(p64))
	}

	avgUnc := new(big.Rat).Add(u1, u2)
	avgUnc.Add(avgUnc, u4)
	avgUnc.Mul(avgUnc, big.NewRat(1, 3))
	cov := new(big.Rat).Sub(big.NewRat(1, 1), avgUnc)
	pct, _ := new(big.Rat).Mul(cov, big.NewRat(100, 1)).Float64()

	return ExactCoverageRatio{
		UncoveredRat:  avgUnc.RatString(),
		CoveredRat:    cov.RatString(),
		CoveredPct:    math.Round(pct*1e6) / 1e6,
		ModulusDigits: len(modProd.String()),
	}
}

// ---------------------------------------------------------------- Third Frontier: Modular Prime-Sieve

// SieveFrontierSpec holds exact rational composite density covered by the first k primes.
type SieveFrontierSpec struct {
	Primes        []int  `json:"primes"`
	CoveredRat    string `json:"covered_rat"`
	UncoveredRat  string `json:"uncovered_rat"`
	CoveredPct    float64 `json:"covered_pct"`
	ModulusDigits int    `json:"modulus_digits"`
}

// DefaultSievePrimes returns the first count prime numbers (2, 3, 5, 7, 11, 13, ...).
func DefaultSievePrimes(count int) []int {
	if count <= 0 {
		return nil
	}
	primes := make([]int, 0, count)
	for n := 2; len(primes) < count; n++ {
		if ptIsPrime(n) {
			primes = append(primes, n)
		}
	}
	return primes
}

// ComputeExactSieveCoverage computes exact composite density 1 - ∏ (p_i - 1)/p_i via math/big.Rat.
func ComputeExactSieveCoverage(primes []int) SieveFrontierSpec {
	unc := big.NewRat(1, 1)
	mod := big.NewInt(1)
	seen := map[int]bool{}
	clean := make([]int, 0, len(primes))
	for _, p := range primes {
		if p < 2 || !ptIsPrime(p) || seen[p] {
			continue
		}
		seen[p] = true
		clean = append(clean, p)
		unc.Mul(unc, big.NewRat(int64(p-1), int64(p)))
		mod.Mul(mod, big.NewInt(int64(p)))
	}
	cov := new(big.Rat).Sub(big.NewRat(1, 1), unc)
	pct, _ := new(big.Rat).Mul(cov, big.NewRat(100, 1)).Float64()
	return SieveFrontierSpec{
		Primes:        clean,
		CoveredRat:    cov.RatString(),
		UncoveredRat:  unc.RatString(),
		CoveredPct:    math.Round(pct*1e6) / 1e6,
		ModulusDigits: len(mod.String()),
	}
}

// EmitSieveBaseLeanModule emits SynthSieveBase defining IsComposite.
func EmitSieveBaseLeanModule() (string, string) {
	return "SynthSieveBase", "def IsComposite (n : Nat) : Prop := ∃ a b, a ≥ 2 ∧ b ≥ 2 ∧ a * b = n\n"
}

// EmitSievePrimeLeanModule emits SynthSieveMod<p> proving every multiple n ≥ 2p is composite.
func EmitSievePrimeLeanModule(p int) (string, string) {
	modName := fmt.Sprintf("SynthSieveMod%d", p)
	src := fmt.Sprintf(`import NoetherLib.SynthSieveBase

theorem sieve_composite_mod%d (n : Nat) (hn : n ≥ %d) (h : n %% %d = 0) : IsComposite n :=
  ⟨%d, n / %d, by omega, by omega, by omega⟩
`, p, 2*p, p, p, p)
	return modName, src
}
