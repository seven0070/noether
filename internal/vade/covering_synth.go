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
	csOpenUnsolvedStatus    = "OPEN_UNSOLVED"
	csBaselineBits8Density  = 237.0 / 256.0
	csDefaultESModulus      = 840
	csDefaultCollatzBits    = 10
	csDefaultCoveringOutDir = "discoveries/lean_covering"
	csDefaultTimeout        = 90 * time.Second
)

// CoveringSynthOptions configures the Erdős–Straus and Collatz Terras covering synthesizers.
type CoveringSynthOptions struct {
	Target             string        `json:"target"`
	ErdosStrausModulus int           `json:"erdos_straus_modulus"`
	CollatzBits        int           `json:"collatz_bits"`
	VerifyLean         bool          `json:"verify_lean"`
	OutDir             string        `json:"out_dir"`
	LeanBin            string        `json:"lean_bin"`
	LakeDir            string        `json:"lake_dir"`
	Timeout            time.Duration `json:"timeout"`
}

// ErdosStrausIdentity records a single symbolically verified parametric Erdős–Straus identity
// covering all n ≡ Residue (mod Modulus) with n >= MinN.
type ErdosStrausIdentity struct {
	Modulus          int    `json:"modulus"`
	Residue          int    `json:"residue"`
	MinN             int    `json:"min_n"`
	XExpr            string `json:"x_expr"`
	YExpr            string `json:"y_expr"`
	ZExpr            string `json:"z_expr"`
	SymbolicVerified bool   `json:"symbolic_verified"`
	CoversCount      int    `json:"covers_count"`
}

// ErdosStrausCoveringReport summarizes a synthesized Erdős–Straus modular covering system.
type ErdosStrausCoveringReport struct {
	Modulus             int                   `json:"modulus"`
	CoveredCount        int                   `json:"covered_count"`
	TotalClasses        int                   `json:"total_classes"`
	Density             float64               `json:"density"`
	UncoveredResidues   []int                 `json:"uncovered_residues"`
	Identities          []ErdosStrausIdentity `json:"identities"`
	LeanModulePath      string                `json:"lean_module_path"`
	LeanVerified        bool                  `json:"lean_verified"`
	SoundnessGatePassed bool                  `json:"soundness_gate_passed"`
	Axioms              []string              `json:"axioms"`
	ConjectureStatus    string                `json:"conjecture_status"`
	WallTimeMs          int64                 `json:"wall_time_ms"`
}

// CollatzTerrasClass records the exact symbolic affine Terras step trace for n = 2^b * k + Residue.
type CollatzTerrasClass struct {
	Residue   int    `json:"residue"`
	Modulus   int    `json:"modulus"`
	Steps     int    `json:"steps"`
	MulFactor uint64 `json:"mul_factor"`
	AddOffset uint64 `json:"add_offset"`
	MinK      uint64 `json:"min_k"`
	Contracts bool   `json:"contracts"`
}

// CollatzTerrasCoveringReport summarizes a synthesized Collatz Terras mod-2^b covering system.
type CollatzTerrasCoveringReport struct {
	Bits                 int      `json:"bits"`
	Modulus              int      `json:"modulus"`
	ContractingCount     int      `json:"contracting_count"`
	TotalClasses         int      `json:"total_classes"`
	Density              float64  `json:"density"`
	BaselineBits8Density float64  `json:"baseline_bits8_density"`
	DensityGain          float64  `json:"density_gain"`
	MaxDepth             int      `json:"max_depth"`
	RemainingHardCount   int      `json:"remaining_hard_count"`
	LeanModulePath       string   `json:"lean_module_path"`
	LeanVerified         bool     `json:"lean_verified"`
	SoundnessGatePassed  bool     `json:"soundness_gate_passed"`
	Axioms               []string `json:"axioms"`
	ConjectureStatus     string   `json:"conjecture_status"`
	WallTimeMs           int64    `json:"wall_time_ms"`
}

// CoveringCampaignReport aggregates results of a covering synthesis research campaign.
type CoveringCampaignReport struct {
	ToolchainID             string                       `json:"toolchain_id"`
	ErdosStraus             *ErdosStrausCoveringReport   `json:"erdos_straus,omitempty"`
	Collatz                 *CollatzTerrasCoveringReport `json:"collatz,omitempty"`
	AllSoundnessGatesPassed bool                         `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty   bool                         `json:"open_conjecture_honesty"`
	ManifestPath            string                       `json:"manifest_path"`
	ManifestSHA256          string                       `json:"manifest_sha256"`
	ReportMDPath            string                       `json:"report_md_path"`
	WallTimeMs              int64                        `json:"wall_time_ms"`
}

// csPoly represents a univariate polynomial over Z in indeterminate k (coeffs[i] is coeff of k^i).
type csPoly []*big.Int

func csPolyFromInts(coeffs ...int64) csPoly {
	p := make(csPoly, len(coeffs))
	for i, c := range coeffs {
		p[i] = big.NewInt(c)
	}
	return csPolyTrim(p)
}

func csPolyTrim(p csPoly) csPoly {
	n := len(p)
	for n > 0 && p[n-1].Sign() == 0 {
		n--
	}
	if n == 0 {
		return csPoly{big.NewInt(0)}
	}
	return p[:n]
}

func csPolyAdd(a, b csPoly) csPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(csPoly, n)
	for i := 0; i < n; i++ {
		s := big.NewInt(0)
		if i < len(a) {
			s.Add(s, a[i])
		}
		if i < len(b) {
			s.Add(s, b[i])
		}
		out[i] = s
	}
	return csPolyTrim(out)
}

func csPolySub(a, b csPoly) csPoly {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make(csPoly, n)
	for i := 0; i < n; i++ {
		s := big.NewInt(0)
		if i < len(a) {
			s.Add(s, a[i])
		}
		if i < len(b) {
			s.Sub(s, b[i])
		}
		out[i] = s
	}
	return csPolyTrim(out)
}

func csPolyMul(a, b csPoly) csPoly {
	out := make(csPoly, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	tmp := new(big.Int)
	for i := range a {
		for j := range b {
			tmp.Mul(a[i], b[j])
			out[i+j].Add(out[i+j], tmp)
		}
	}
	return csPolyTrim(out)
}

func csPolyIsZero(p csPoly) bool {
	for _, c := range p {
		if c.Sign() != 0 {
			return false
		}
	}
	return true
}

func csPolyEval(p csPoly, k int64) *big.Int {
	res := big.NewInt(0)
	bk := big.NewInt(k)
	for i := len(p) - 1; i >= 0; i-- {
		res.Mul(res, bk)
		res.Add(res, p[i])
	}
	return res
}

type csESIdentitySpec struct {
	name    string
	modulus int
	residue int
	minN    int // smallest valid n = modulus*0 + base
	base    int // n = modulus*k + base for k >= 0
	xExpr   string
	yExpr   string
	zExpr   string
	nPoly   csPoly
	xPoly   csPoly
	yPoly   csPoly
	zPoly   csPoly
}

func csCandidateESIdentities() []csESIdentitySpec {
	p := csPolyFromInts
	mul := csPolyMul

	// 1. n = 2*k + 2 (0 mod 2): x = k+1, y = 2k+2, z = 2k+2
	idMod2 := csESIdentitySpec{
		name:    "es_cover_mod2_r0",
		modulus: 2,
		residue: 0,
		minN:    2,
		base:    2,
		xExpr:   "k + 1",
		yExpr:   "2 * k + 2",
		zExpr:   "2 * k + 2",
		nPoly:   p(2, 2),
		xPoly:   p(1, 1),
		yPoly:   p(2, 2),
		zPoly:   p(2, 2),
	}

	// 2. n = 3*k + 3 (0 mod 3): x = k+1, y = 6k+6, z = 6k+6
	idMod3R0 := csESIdentitySpec{
		name:    "es_cover_mod3_r0",
		modulus: 3,
		residue: 0,
		minN:    3,
		base:    3,
		xExpr:   "k + 1",
		yExpr:   "6 * k + 6",
		zExpr:   "6 * k + 6",
		nPoly:   p(3, 3),
		xPoly:   p(1, 1),
		yPoly:   p(6, 6),
		zPoly:   p(6, 6),
	}

	// 3. n = 3*k + 2 (2 mod 3): x = k+1, y = 3k+2, z = (k+1)*(3k+2)
	idMod3R2 := csESIdentitySpec{
		name:    "es_cover_mod3_r2",
		modulus: 3,
		residue: 2,
		minN:    2,
		base:    2,
		xExpr:   "k + 1",
		yExpr:   "3 * k + 2",
		zExpr:   "(k + 1) * (3 * k + 2)",
		nPoly:   p(2, 3),
		xPoly:   p(1, 1),
		yPoly:   p(2, 3),
		zPoly:   mul(p(1, 1), p(2, 3)),
	}

	// 4. n = 4*k + 3 (3 mod 4): x = k+1, y = 2*(k+1)*(4k+3), z = 2*(k+1)*(4k+3)
	idMod4R3 := csESIdentitySpec{
		name:    "es_cover_mod4_r3",
		modulus: 4,
		residue: 3,
		minN:    3,
		base:    3,
		xExpr:   "k + 1",
		yExpr:   "2 * (k + 1) * (4 * k + 3)",
		zExpr:   "2 * (k + 1) * (4 * k + 3)",
		nPoly:   p(3, 4),
		xPoly:   p(1, 1),
		yPoly:   mul(p(2), mul(p(1, 1), p(3, 4))),
		zPoly:   mul(p(2), mul(p(1, 1), p(3, 4))),
	}

	// 5. n = 8*k + 5 (5 mod 8): x = 2k+2, y = (k+1)*(8k+5), z = 2*(k+1)*(8k+5)
	idMod8R5 := csESIdentitySpec{
		name:    "es_cover_mod8_r5",
		modulus: 8,
		residue: 5,
		minN:    5,
		base:    5,
		xExpr:   "2 * k + 2",
		yExpr:   "(k + 1) * (8 * k + 5)",
		zExpr:   "2 * (k + 1) * (8 * k + 5)",
		nPoly:   p(5, 8),
		xPoly:   p(2, 2),
		yPoly:   mul(p(1, 1), p(5, 8)),
		zPoly:   mul(p(2), mul(p(1, 1), p(5, 8))),
	}

	// 6. n = 5*k + 5 (0 mod 5): x = 2k+2, y = 4k+4, z = 20k+20
	idMod5R0 := csESIdentitySpec{
		name:    "es_cover_mod5_r0",
		modulus: 5,
		residue: 0,
		minN:    5,
		base:    5,
		xExpr:   "2 * k + 2",
		yExpr:   "4 * k + 4",
		zExpr:   "20 * k + 20",
		nPoly:   p(5, 5),
		xPoly:   p(2, 2),
		yPoly:   p(4, 4),
		zPoly:   p(20, 20),
	}

	// 7. n = 7*k + 7 (0 mod 7): x = 2k+2, y = 28k+28, z = 28k+28
	idMod7R0 := csESIdentitySpec{
		name:    "es_cover_mod7_r0",
		modulus: 7,
		residue: 0,
		minN:    7,
		base:    7,
		xExpr:   "2 * k + 2",
		yExpr:   "28 * k + 28",
		zExpr:   "28 * k + 28",
		nPoly:   p(7, 7),
		xPoly:   p(2, 2),
		yPoly:   p(28, 28),
		zPoly:   p(28, 28),
	}

	// 8. n = 28*k + 13 (13 mod 28): x = 7k+5, y = (7k+5)*(4k+2), z = (28k+13)*(7k+5)*(4k+2)
	idMod28R13 := csESIdentitySpec{
		name:    "es_cover_mod28_r13",
		modulus: 28,
		residue: 13,
		minN:    13,
		base:    13,
		xExpr:   "7 * k + 5",
		yExpr:   "(7 * k + 5) * (4 * k + 2)",
		zExpr:   "(28 * k + 13) * (7 * k + 5) * (4 * k + 2)",
		nPoly:   p(13, 28),
		xPoly:   p(5, 7),
		yPoly:   mul(p(5, 7), p(2, 4)),
		zPoly:   mul(p(13, 28), mul(p(5, 7), p(2, 4))),
	}

	// 9. n = 28*k + 17 (17 mod 28): x = 7k+6, y = (k+1)*(28k+17), z = (7k+6)*(k+1)*(28k+17)
	idMod28R17 := csESIdentitySpec{
		name:    "es_cover_mod28_r17",
		modulus: 28,
		residue: 17,
		minN:    17,
		base:    17,
		xExpr:   "7 * k + 6",
		yExpr:   "(k + 1) * (28 * k + 17)",
		zExpr:   "(7 * k + 6) * (k + 1) * (28 * k + 17)",
		nPoly:   p(17, 28),
		xPoly:   p(6, 7),
		yPoly:   mul(p(1, 1), p(17, 28)),
		zPoly:   mul(p(6, 7), mul(p(1, 1), p(17, 28))),
	}

	// 10. n = 56*k + 33 (33 mod 56): x = 2*(7k+5), y = 2*(7k+5)*(8k+5), z = (56k+33)*(7k+5)*(8k+5)
	idMod56R33 := csESIdentitySpec{
		name:    "es_cover_mod56_r33",
		modulus: 56,
		residue: 33,
		minN:    33,
		base:    33,
		xExpr:   "2 * (7 * k + 5)",
		yExpr:   "2 * (7 * k + 5) * (8 * k + 5)",
		zExpr:   "(56 * k + 33) * (7 * k + 5) * (8 * k + 5)",
		nPoly:   p(33, 56),
		xPoly:   mul(p(2), p(5, 7)),
		yPoly:   mul(p(2), mul(p(5, 7), p(5, 8))),
		zPoly:   mul(p(33, 56), mul(p(5, 7), p(5, 8))),
	}

	// 11. n = 120*k + 73 (73 mod 120): x = 2*(15k+11), y = 2*(15k+11)*(8k+5), z = (120k+73)*(15k+11)*(8k+5)
	idMod120R73 := csESIdentitySpec{
		name:    "es_cover_mod120_r73",
		modulus: 120,
		residue: 73,
		minN:    73,
		base:    73,
		xExpr:   "2 * (15 * k + 11)",
		yExpr:   "2 * (15 * k + 11) * (8 * k + 5)",
		zExpr:   "(120 * k + 73) * (15 * k + 11) * (8 * k + 5)",
		nPoly:   p(73, 120),
		xPoly:   mul(p(2), p(11, 15)),
		yPoly:   mul(p(2), mul(p(11, 15), p(5, 8))),
		zPoly:   mul(p(73, 120), mul(p(11, 15), p(5, 8))),
	}

	// 12. n = 120*k + 97 (97 mod 120):
	// x = 5*(6k+5), y = 5*(240*k*k + 394*k + 162), z = (6k+5)*(120k+97)*5*(240*k*k + 394*k + 162)
	q97 := p(162, 394, 240)
	y97 := mul(p(5), q97)
	idMod120R97 := csESIdentitySpec{
		name:    "es_cover_mod120_r97",
		modulus: 120,
		residue: 97,
		minN:    97,
		base:    97,
		xExpr:   "5 * (6 * k + 5)",
		yExpr:   "5 * (240 * k * k + 394 * k + 162)",
		zExpr:   "(6 * k + 5) * (120 * k + 97) * (5 * (240 * k * k + 394 * k + 162))",
		nPoly:   p(97, 120),
		xPoly:   mul(p(5), p(5, 6)),
		yPoly:   y97,
		zPoly:   mul(mul(p(5, 6), p(97, 120)), y97),
	}

	return []csESIdentitySpec{
		idMod2,
		idMod3R0,
		idMod3R2,
		idMod4R3,
		idMod8R5,
		idMod5R0,
		idMod7R0,
		idMod28R13,
		idMod28R17,
		idMod56R33,
		idMod120R73,
		idMod120R97,
	}
}

// csVerifyESIdentitySymbolic performs both exact polynomial ring verification over Z[k]
// and multi-point big.Int evaluation (k = 0..15) ensuring x(k), y(k), z(k) >= 1 and
// 4*x*y*z == n*(y*z + x*z + x*y).
func csVerifyESIdentitySymbolic(spec csESIdentitySpec) bool {
	lhs := csPolyMul(csPolyFromInts(4), csPolyMul(spec.xPoly, csPolyMul(spec.yPoly, spec.zPoly)))
	yz := csPolyMul(spec.yPoly, spec.zPoly)
	xz := csPolyMul(spec.xPoly, spec.zPoly)
	xy := csPolyMul(spec.xPoly, spec.yPoly)
	rhs := csPolyMul(spec.nPoly, csPolyAdd(yz, csPolyAdd(xz, xy)))
	if !csPolyIsZero(csPolySub(lhs, rhs)) {
		return false
	}

	four := big.NewInt(4)
	one := big.NewInt(1)
	for k := int64(0); k <= 15; k++ {
		nVal := csPolyEval(spec.nPoly, k)
		xVal := csPolyEval(spec.xPoly, k)
		yVal := csPolyEval(spec.yPoly, k)
		zVal := csPolyEval(spec.zPoly, k)
		if nVal.Cmp(big.NewInt(2)) < 0 || xVal.Cmp(one) < 0 || yVal.Cmp(one) < 0 || zVal.Cmp(one) < 0 {
			return false
		}
		lhsVal := new(big.Int).Mul(four, xVal)
		lhsVal.Mul(lhsVal, yVal)
		lhsVal.Mul(lhsVal, zVal)

		t1 := new(big.Int).Mul(yVal, zVal)
		t2 := new(big.Int).Mul(xVal, zVal)
		t3 := new(big.Int).Mul(xVal, yVal)
		sum := new(big.Int).Add(t1, t2)
		sum.Add(sum, t3)
		rhsVal := new(big.Int).Mul(nVal, sum)
		if lhsVal.Cmp(rhsVal) != 0 {
			return false
		}
	}
	return true
}

func csEmitErdosStrausLean(modulus int, selected []csESIdentitySpec, uncovered []int) (string, string) {
	var b strings.Builder
	b.WriteString("namespace NoetherCovering.ErdosStraus\n\n")
	b.WriteString("def ErdosStraus (n : Nat) : Prop :=\n")
	b.WriteString("  ∃ x y z : Nat, x ≥ 1 ∧ y ≥ 1 ∧ z ≥ 1 ∧\n")
	b.WriteString("    4 * x * y * z = n * (y * z + x * z + x * y)\n\n")

	for _, spec := range selected {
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

	boolParts := make([]string, 0, len(selected)+len(uncovered))
	for _, spec := range selected {
		boolParts = append(boolParts, fmt.Sprintf("(r %% %d == %d)", spec.modulus, spec.residue))
	}
	for _, r := range uncovered {
		boolParts = append(boolParts, fmt.Sprintf("(r == %d)", r))
	}
	if len(boolParts) == 0 {
		boolParts = append(boolParts, "false")
	}
	depth := 1
	for (1 << depth) < modulus {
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
	fmt.Fprintf(&b, "def esCoveredOrOOB (r : Nat) : Bool :=\n  (r >= %d) || esCoveredOrHard r\n\n", modulus)
	fmt.Fprintf(&b, "theorem esCoveredOrOOB_all : checkTree esCoveredOrOOB %d 0 = true := by\n  decide\n\n", depth)

	var hresCond string
	if len(uncovered) == 0 {
		hresCond = "True"
	} else {
		parts := make([]string, len(uncovered))
		for i, r := range uncovered {
			parts[i] = fmt.Sprintf("n %% %d ≠ %d", modulus, r)
		}
		hresCond = strings.Join(parts, " ∧ ")
	}

	fmt.Fprintf(&b, "theorem erdos_straus_covering_theorem (n : Nat) (hn : n ≥ 2)\n")
	fmt.Fprintf(&b, "    (hres : %s) : ErdosStraus n := by\n", hresCond)

	distinctMods := make([]int, 0, len(selected))
	seenMod := make(map[int]bool, len(selected))
	for _, spec := range selected {
		if !seenMod[spec.modulus] {
			seenMod[spec.modulus] = true
			distinctMods = append(distinctMods, spec.modulus)
		}
	}

	var body strings.Builder
	for _, spec := range selected {
		fmt.Fprintf(&body, "  if h_%s : n %% %d = %d then\n", spec.name, spec.modulus, spec.residue)
		fmt.Fprintf(&body, "    exact %s n (by omega) h_%s\n", spec.name, spec.name)
		fmt.Fprintf(&body, "  else\n")
	}
	body.WriteString("    exfalso\n")
	fmt.Fprintf(&body, "    have hcheck := checkTree_sound esCoveredOrOOB %d 0 (n %% %d) esCoveredOrOOB_all (Nat.zero_le _) (by omega)\n", depth, modulus)
	for _, m := range distinctMods {
		fmt.Fprintf(&body, "    have hd_mod%d : (n %% %d) %% %d = n %% %d := Nat.mod_mod_of_dvd n (by decide)\n",
			m, modulus, m, m)
	}
	body.WriteString("    simp only [esCoveredOrOOB, esCoveredOrHard, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq")
	for _, m := range distinctMods {
		fmt.Fprintf(&body, ", hd_mod%d", m)
	}
	body.WriteString("] at hcheck\n")
	body.WriteString("    omega\n")

	b.WriteString(body.String())
	b.WriteString("\nend NoetherCovering.ErdosStraus\n\n")
	b.WriteString("#print axioms NoetherCovering.ErdosStraus.erdos_straus_covering_theorem\n")

	return b.String(), strings.TrimSpace(body.String())
}

// SynthesizeErdosStrausCovering synthesizes and symbolically verifies a minimal covering set
// of parametric Erdős–Straus identities modulo opts.ErdosStrausModulus (default 840) and
// optionally verifies the generated pure-core Lean 4.37.1 proof module.
func SynthesizeErdosStrausCovering(ctx context.Context, opts CoveringSynthOptions) (*ErdosStrausCoveringReport, error) {
	start := time.Now()
	modulus := opts.ErdosStrausModulus
	if modulus == 0 {
		modulus = csDefaultESModulus
	}
	if modulus < 2 {
		return nil, fmt.Errorf("vade: erdos_straus_modulus must be >= 2, got %d", modulus)
	}

	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}

	candidates := csCandidateESIdentities()
	covered := make([]bool, modulus)
	selected := make([]csESIdentitySpec, 0, len(candidates))
	identities := make([]ErdosStrausIdentity, 0, len(candidates))

	for _, spec := range candidates {
		if modulus%spec.modulus != 0 {
			continue
		}
		if !csVerifyESIdentitySymbolic(spec) {
			return nil, fmt.Errorf("vade: internal symbolic verification failed for %s", spec.name)
		}
		newlyCovered := 0
		for r := 0; r < modulus; r++ {
			if r%spec.modulus == spec.residue && !covered[r] {
				newlyCovered++
			}
		}
		if newlyCovered == 0 {
			continue
		}
		for r := 0; r < modulus; r++ {
			if r%spec.modulus == spec.residue {
				covered[r] = true
			}
		}
		selected = append(selected, spec)
		identities = append(identities, ErdosStrausIdentity{
			Modulus:          spec.modulus,
			Residue:          spec.residue,
			MinN:             spec.minN,
			XExpr:            spec.xExpr,
			YExpr:            spec.yExpr,
			ZExpr:            spec.zExpr,
			SymbolicVerified: true,
			CoversCount:      newlyCovered,
		})
	}

	coveredCount := 0
	uncovered := make([]int, 0)
	for r := 0; r < modulus; r++ {
		if covered[r] {
			coveredCount++
		} else {
			uncovered = append(uncovered, r)
		}
	}

	leanSrc, proofBody := csEmitErdosStrausLean(modulus, selected, uncovered)
	leanPath := filepath.Join(outDir, fmt.Sprintf("erdos_straus_covering_%d.lean", modulus))
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write erdos-straus lean module: %w", err)
	}

	report := &ErdosStrausCoveringReport{
		Modulus:           modulus,
		CoveredCount:      coveredCount,
		TotalClasses:      modulus,
		Density:           float64(coveredCount) / float64(modulus),
		UncoveredResidues: uncovered,
		Identities:        identities,
		LeanModulePath:    leanPath,
		Axioms:            []string{},
		ConjectureStatus:  csOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		axiomSym := "NoetherCovering.ErdosStraus.erdos_straus_covering_theorem"
		verified, gatePassed, axioms, err := csVerifyLeanModule(ctx, opts, outDir, leanPath, axiomSym, proofBody)
		if err != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, err
		}
		report.LeanVerified = verified
		report.SoundnessGatePassed = gatePassed
		report.Axioms = axioms
	}

	report.WallTimeMs = time.Since(start).Milliseconds()
	return report, nil
}

type csCollatzStepRec struct {
	aBefore uint64
	bBefore uint64
	aAfter  uint64
	bAfter  uint64
	parity  uint64
}

type csCollatzPrefix struct {
	depth   int
	residue int
	modulus int // 2^depth
	mul     uint64
	offset  uint64
	minK    uint64
	steps   []csCollatzStepRec
}

func csPow3(a int) uint64 {
	res := uint64(1)
	for i := 0; i < a; i++ {
		res *= 3
	}
	return res
}

// csTraceCollatzClass traces the exact symbolic affine Terras map for n = 2^bits * k + r.
func csTraceCollatzClass(bits, r int) (CollatzTerrasClass, *csCollatzPrefix) {
	mod := 1 << bits
	off := uint64(r)
	a := 0
	for s := 1; s <= bits; s++ {
		if off%2 == 0 {
			off /= 2
		} else {
			off = (3*off + 1) / 2
			a++
		}
		pow3 := csPow3(a)
		pow2 := uint64(1) << s
		if pow3 < pow2 {
			mulFactor := pow3 << (bits - s)
			delta := uint64(mod) - mulFactor
			var minK uint64
			if off >= uint64(r) {
				minK = (off-uint64(r))/delta + 1
			}
			cls := CollatzTerrasClass{
				Residue:   r,
				Modulus:   mod,
				Steps:     s,
				MulFactor: mulFactor,
				AddOffset: off,
				MinK:      minK,
				Contracts: true,
			}
			// Build minimal prefix representation at depth s (modulus 2^s).
			prefMod := 1 << s
			prefRes := r & (prefMod - 1)
			pref := csBuildCollatzPrefix(s, prefRes)
			return cls, &pref
		}
	}
	pow3 := csPow3(a)
	return CollatzTerrasClass{
		Residue:   r,
		Modulus:   mod,
		Steps:     bits,
		MulFactor: pow3,
		AddOffset: off,
		MinK:      0,
		Contracts: false,
	}, nil
}

func csBuildCollatzPrefix(depth, prefRes int) csCollatzPrefix {
	curA := uint64(1) << depth
	curB := uint64(prefRes)
	steps := make([]csCollatzStepRec, 0, depth)
	for i := 0; i < depth; i++ {
		par := curB % 2
		var nextA, nextB uint64
		if par == 0 {
			nextA = curA / 2
			nextB = curB / 2
		} else {
			nextA = 3 * (curA / 2)
			nextB = (3*curB + 1) / 2
		}
		steps = append(steps, csCollatzStepRec{
			aBefore: curA,
			bBefore: curB,
			aAfter:  nextA,
			bAfter:  nextB,
			parity:  par,
		})
		curA = nextA
		curB = nextB
	}
	mod := uint64(1) << depth
	delta := mod - curA
	var minK uint64
	if curB >= uint64(prefRes) {
		minK = (curB-uint64(prefRes))/delta + 1
	}
	return csCollatzPrefix{
		depth:   depth,
		residue: prefRes,
		modulus: int(mod),
		mul:     curA,
		offset:  curB,
		minK:    minK,
		steps:   steps,
	}
}

func csEmitCollatzTerrasLean(prefixes []csCollatzPrefix) (string, string) {
	var b strings.Builder
	b.WriteString("namespace NoetherCovering.CollatzTerras\n\n")
	b.WriteString("def terrasStep (n : Nat) : Nat :=\n")
	b.WriteString("  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2\n\n")
	b.WriteString("def terrasIter : Nat → Nat → Nat\n")
	b.WriteString("  | 0, n => n\n")
	b.WriteString("  | s + 1, n => terrasIter s (terrasStep n)\n\n")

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
			fmt.Fprintf(&b, "  have %s : terrasStep (%d * k + %d) = %d * k + %d := by\n",
				hName, st.aBefore, st.bBefore, st.aAfter, st.bAfter)
			b.WriteString("    unfold terrasStep\n")
			b.WriteString("    split <;> omega\n")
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

// SynthesizeCollatzTerrasCovering traces the exact symbolic affine Terras step map for all
// 2^bits residue classes (default bits=10, mod 1024), extracts the minimal contracting parity
// prefix tree, emits a pure-core Lean 4.37.1 proof module, and optionally verifies it in Lean.
func SynthesizeCollatzTerrasCovering(ctx context.Context, opts CoveringSynthOptions) (*CollatzTerrasCoveringReport, error) {
	start := time.Now()
	bits := opts.CollatzBits
	if bits == 0 {
		bits = csDefaultCollatzBits
	}
	if bits < 1 || bits > 12 {
		return nil, fmt.Errorf("vade: collatz_bits must be between 1 and 12, got %d", bits)
	}

	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}

	modulus := 1 << bits
	contractingCount := 0
	maxDepth := 0

	type csPrefKey struct {
		depth   int
		residue int
	}
	prefixMap := make(map[csPrefKey]csCollatzPrefix)
	classes := make([]CollatzTerrasClass, modulus)

	for r := 0; r < modulus; r++ {
		cls, pref := csTraceCollatzClass(bits, r)
		classes[r] = cls
		if cls.Contracts {
			contractingCount++
			if cls.Steps > maxDepth {
				maxDepth = cls.Steps
			}
			key := csPrefKey{depth: pref.depth, residue: pref.residue}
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

	leanSrc, proofBody := csEmitCollatzTerrasLean(prefixes)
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
		ConjectureStatus:     csOpenUnsolvedStatus,
	}

	if opts.VerifyLean {
		axiomSym := "NoetherCovering.CollatzTerras.collatz_terras_covering_theorem"
		verified, gatePassed, axioms, err := csVerifyLeanModule(ctx, opts, outDir, leanPath, axiomSym, proofBody)
		if err != nil {
			report.WallTimeMs = time.Since(start).Milliseconds()
			return report, err
		}
		report.LeanVerified = verified
		report.SoundnessGatePassed = gatePassed
		report.Axioms = axioms
	}

	report.WallTimeMs = time.Since(start).Milliseconds()
	return report, nil
}

// RunCoveringResearchCampaign executes the requested covering synthesis targets, audits all
// Lean soundness gates, enforces strict OPEN_UNSOLVED epistemic honesty, and writes
// covering_manifest.json (with SHA-256) and covering_report.md into opts.OutDir.
func RunCoveringResearchCampaign(ctx context.Context, opts CoveringSynthOptions) (*CoveringCampaignReport, error) {
	start := time.Now()
	target := strings.ToLower(strings.TrimSpace(opts.Target))
	if target == "" {
		target = "all"
	}
	if target != "all" && target != "erdos_straus" && target != "collatz" {
		return nil, fmt.Errorf("vade: invalid covering target %q (want all|erdos_straus|collatz)", opts.Target)
	}
	if opts.ErdosStrausModulus == 0 {
		opts.ErdosStrausModulus = csDefaultESModulus
	}
	if opts.CollatzBits == 0 {
		opts.CollatzBits = csDefaultCollatzBits
	}
	if strings.TrimSpace(opts.OutDir) == "" {
		opts.OutDir = csDefaultCoveringOutDir
	}
	if opts.Timeout <= 0 {
		opts.Timeout = csDefaultTimeout
	}

	outDir, err := csEnsureOutDir(opts.OutDir)
	if err != nil {
		return nil, err
	}
	opts.OutDir = outDir

	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	opts.LeanBin = leanBin

	toolchainID := csDetectToolchainID(ctx, leanBin)
	report := &CoveringCampaignReport{
		ToolchainID:           toolchainID,
		OpenConjectureHonesty: true,
	}

	allGates := opts.VerifyLean
	if target == "all" || target == "erdos_straus" {
		esRep, err := SynthesizeErdosStrausCovering(ctx, opts)
		if err != nil {
			return nil, fmt.Errorf("vade: erdos_straus covering failed: %w", err)
		}
		report.ErdosStraus = esRep
		if esRep.ConjectureStatus != csOpenUnsolvedStatus {
			report.OpenConjectureHonesty = false
		}
		if opts.VerifyLean && (!esRep.LeanVerified || !esRep.SoundnessGatePassed) {
			allGates = false
		}
	}

	if target == "all" || target == "collatz" {
		colRep, err := SynthesizeCollatzTerrasCovering(ctx, opts)
		if err != nil {
			return nil, fmt.Errorf("vade: collatz covering failed: %w", err)
		}
		report.Collatz = colRep
		if colRep.ConjectureStatus != csOpenUnsolvedStatus {
			report.OpenConjectureHonesty = false
		}
		if opts.VerifyLean && (!colRep.LeanVerified || !colRep.SoundnessGatePassed) {
			allGates = false
		}
	}

	if !report.OpenConjectureHonesty {
		return nil, errors.New("vade: epistemic honesty invariant violated: open conjectures must remain OPEN_UNSOLVED")
	}

	report.AllSoundnessGatesPassed = allGates
	report.ManifestPath = filepath.Join(outDir, "covering_manifest.json")
	report.ReportMDPath = filepath.Join(outDir, "covering_report.md")
	report.WallTimeMs = time.Since(start).Milliseconds()

	// Write Markdown report first.
	md := csRenderCoveringMarkdown(report)
	if err := os.WriteFile(report.ReportMDPath, []byte(md), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write covering_report.md: %w", err)
	}

	// Compute deterministic SHA-256 over canonical JSON with ManifestSHA256 blank.
	report.ManifestSHA256 = ""
	canonicalBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal covering manifest: %w", err)
	}
	sum := sha256.Sum256(canonicalBytes)
	report.ManifestSHA256 = hex.EncodeToString(sum[:])

	finalBytes, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal final covering manifest: %w", err)
	}
	if err := os.WriteFile(report.ManifestPath, finalBytes, 0o644); err != nil {
		return nil, fmt.Errorf("vade: write covering_manifest.json: %w", err)
	}

	return report, nil
}

func csEnsureOutDir(dir string) (string, error) {
	trimmed := strings.TrimSpace(dir)
	if trimmed == "" {
		tmp, err := os.MkdirTemp("", "noether-covering-*")
		if err != nil {
			return "", fmt.Errorf("vade: create temp covering dir: %w", err)
		}
		return tmp, nil
	}
	if err := os.MkdirAll(trimmed, 0o755); err != nil {
		return "", fmt.Errorf("vade: create covering dir %q: %w", trimmed, err)
	}
	return trimmed, nil
}

func csDetectToolchainID(ctx context.Context, leanBin string) string {
	id := cdDetectToolchainID(ctx, leanBin)
	if strings.TrimSpace(id) == "" {
		return "lean-unknown"
	}
	return id
}

func csResolveLeanPathDir(lakeDir string) string {
	trimmed := strings.TrimSpace(lakeDir)
	if trimmed == "" {
		return ""
	}
	candidate := filepath.Join(trimmed, ".lake", "build", "lib", "lean")
	if st, err := os.Stat(candidate); err == nil && st.IsDir() {
		return candidate
	}
	return ""
}

func csParseAxiomsList(canonicalLine string) []string {
	idx := strings.Index(canonicalLine, "[")
	end := strings.LastIndex(canonicalLine, "]")
	if idx < 0 || end <= idx+1 {
		return []string{}
	}
	parts := strings.Split(canonicalLine[idx+1:end], ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		ax := strings.TrimSpace(p)
		if ax != "" {
			out = append(out, ax)
		}
	}
	return out
}

func csVerifyLeanModule(ctx context.Context, opts CoveringSynthOptions, outDir, leanPath, axiomSym, proofBody string) (bool, bool, []string, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = csDefaultTimeout
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	leanPathDir := csResolveLeanPathDir(opts.LakeDir)

	callStart := time.Now()
	out, err := RunLeanCheckWithLeanPathContext(runCtx, leanBin, leanPath, "", leanPathDir)
	callElapsed := time.Since(callStart).Milliseconds()
	if err != nil {
		return false, false, nil, fmt.Errorf("vade: lean check failed for %s: %w", filepath.Base(leanPath), err)
	}

	canonicalAxiomLine, err := VerifyLeanAxiomOutput(out, axiomSym)
	if err != nil {
		return false, false, nil, fmt.Errorf("vade: lean axiom audit failed for %s: %w", axiomSym, err)
	}

	toolchainID := csDetectToolchainID(runCtx, leanBin)
	trajPath := filepath.Join(outDir, fmt.Sprintf("%s.trajectory.jsonl", strings.TrimSuffix(filepath.Base(leanPath), ".lean")))
	store, err := OpenTrajectoryStore(trajPath)
	if err != nil {
		return false, false, nil, fmt.Errorf("vade: init trajectory store: %w", err)
	}
	if _, err := store.Append(TrajectoryEntry{
		RecordType:      TrajRecordLemmaVerified,
		SearchID:        "covering-synth",
		GoalName:        axiomSym,
		Statement:       axiomSym,
		ProofBody:       proofBody,
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		Axioms:          canonicalAxiomLine,
		ElapsedMs:       callElapsed,
		ToolchainID:     toolchainID,
	}); err != nil {
		return false, false, nil, fmt.Errorf("vade: append trajectory entry: %w", err)
	}

	outcome := &LeanProofOutcome{
		Name:            axiomSym,
		Statement:       axiomSym,
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		Axioms:          canonicalAxiomLine,
		LeanPath:        leanPath,
		ElapsedMs:       callElapsed,
	}
	gate := ValidateSoundnessGate(outcome, proofBody, toolchainID, store)
	if !gate.Passed {
		return true, false, csParseAxiomsList(canonicalAxiomLine), fmt.Errorf("vade: soundness gate failed for %s: %s",
			axiomSym, strings.Join(gate.FailureReasons, "; "))
	}

	return true, true, csParseAxiomsList(canonicalAxiomLine), nil
}

func csRenderCoveringMarkdown(rep *CoveringCampaignReport) string {
	var b strings.Builder
	b.WriteString("# Noether Live Research Covering Synthesis Report\n\n")
	fmt.Fprintf(&b, "- **Toolchain ID**: `%s`\n", rep.ToolchainID)
	fmt.Fprintf(&b, "- **All Soundness Gates Passed**: `%t`\n", rep.AllSoundnessGatesPassed)
	fmt.Fprintf(&b, "- **Open Conjecture Honesty**: `%t` (both Erdős–Straus and Collatz remain strictly `OPEN_UNSOLVED`)\n", rep.OpenConjectureHonesty)
	fmt.Fprintf(&b, "- **Wall Time**: `%dms`\n\n", rep.WallTimeMs)

	if rep.ErdosStraus != nil {
		es := rep.ErdosStraus
		b.WriteString("## 1. Erdős–Straus Modular Covering System\n\n")
		fmt.Fprintf(&b, "- **Conjecture Status**: `%s`\n", es.ConjectureStatus)
		fmt.Fprintf(&b, "- **Modulus**: `%d`\n", es.Modulus)
		fmt.Fprintf(&b, "- **Covered Classes**: `%d / %d` (`%.4f%%`)\n", es.CoveredCount, es.TotalClasses, es.Density*100.0)
		fmt.Fprintf(&b, "- **Uncovered Hard Residues**: `%v`\n", es.UncoveredResidues)
		fmt.Fprintf(&b, "- **Identities Synthesized**: `%d`\n", len(es.Identities))
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t`\n", es.LeanVerified, es.SoundnessGatePassed)
		fmt.Fprintf(&b, "- **Axioms**: `%v`\n", es.Axioms)
		fmt.Fprintf(&b, "- **Lean Module**: `%s`\n\n", es.LeanModulePath)
	}

	if rep.Collatz != nil {
		col := rep.Collatz
		b.WriteString("## 2. Collatz Terras Mod-2^b Covering System\n\n")
		fmt.Fprintf(&b, "- **Conjecture Status**: `%s`\n", col.ConjectureStatus)
		fmt.Fprintf(&b, "- **Bits / Modulus**: `bits=%d` (`mod %d`)\n", col.Bits, col.Modulus)
		fmt.Fprintf(&b, "- **Contracting Classes**: `%d / %d` (`%.4f%%`)\n", col.ContractingCount, col.TotalClasses, col.Density*100.0)
		fmt.Fprintf(&b, "- **Baseline (bits=8, mod 256)**: `237 / 256` (`%.4f%%`)\n", col.BaselineBits8Density*100.0)
		fmt.Fprintf(&b, "- **Density Gain**: `%+.4f%%`\n", col.DensityGain*100.0)
		fmt.Fprintf(&b, "- **Max Stopping Depth**: `%d`\n", col.MaxDepth)
		fmt.Fprintf(&b, "- **Remaining Hard Classes**: `%d`\n", col.RemainingHardCount)
		fmt.Fprintf(&b, "- **Lean Verified**: `%t` | **Soundness Gate**: `%t`\n", col.LeanVerified, col.SoundnessGatePassed)
		fmt.Fprintf(&b, "- **Axioms**: `%v`\n", col.Axioms)
		fmt.Fprintf(&b, "- **Lean Module**: `%s`\n\n", col.LeanModulePath)
	}

	return b.String()
}
