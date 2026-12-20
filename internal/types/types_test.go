package types

import (
	"encoding/json"
	"math/big"
	"testing"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/parser"
)

func checkSource(t *testing.T, src string, opts Options) (*TypedProgram, *diag.Bag) {
	t.Helper()
	file, parseBag := parser.Parse("test.noe", src)
	if parseBag.HasErrors() {
		t.Fatalf("unexpected parse errors:\n%s", parseBag.Render(map[string]string{"test.noe": src}))
	}
	g := &loader.Graph{
		Entry:   "test.noe",
		Order:   []string{"test.noe"},
		Modules: map[string]*loader.Module{"test.noe": {Path: "test.noe", File: file, Source: src}},
		Sources: map[string]string{"test.noe": src},
	}
	return CheckProgram(g, opts)
}

func hasDiagCode(bag *diag.Bag, code string) (diag.Diagnostic, bool) {
	for _, d := range bag.Items {
		if d.Code == code {
			return d, true
		}
	}
	return diag.Diagnostic{}, false
}

// --- Dimension checker tests ---

func TestKeplerUnitMismatch(t *testing.T) {
	// Kepler mechanical energy dropping mass factor m from potential term:
	// 0.5 * m * v^2 [M*L^2*T^-2] - G * M / r [L^2*T^-2] => dim_diff: {"M": "+1"}
	src := `
let m: Qty[M] = 1.0 [kg]
let v: Qty[L/T] = 10.0 [m/s]
let G: Qty[L^3/(M*T^2)] = 6.674e-11 [m^3/(kg*s^2)]
let M: Qty[M] = 5.972e24 [kg]
let r: Qty[L] = 6.371e6 [m]
let E = 0.5 * m * v^2 - G * M / r
`
	_, bag := checkSource(t, src, Options{})
	d, ok := hasDiagCode(bag, "E_DIM_MISMATCH")
	if !ok {
		t.Fatalf("expected E_DIM_MISMATCH, got: %v", bag.Items)
	}
	if d.DimDiff["M"] != "+1" {
		t.Fatalf("expected dim_diff M: +1, got %v", d.DimDiff)
	}
	if d.Hint == "" {
		t.Fatalf("expected helpful hint on E_DIM_MISMATCH")
	}
}

func TestTranscendentalWithUnitRejected(t *testing.T) {
	src := `let y = sin(3.0 [m])`
	_, bag := checkSource(t, src, Options{})
	if _, ok := hasDiagCode(bag, "E_DIM_NOT_DIMENSIONLESS"); !ok {
		t.Fatalf("expected E_DIM_NOT_DIMENSIONLESS, got: %v", bag.Items)
	}
}

func TestNonConstExpOnDimensionfulQty(t *testing.T) {
	src := `
let x: Qty[L] = 2.0 [m]
let n: Int = 3
let y = x^n
`
	_, bag := checkSource(t, src, Options{})
	if _, ok := hasDiagCode(bag, "E_DIM_NONCONST_EXP"); !ok {
		t.Fatalf("expected E_DIM_NONCONST_EXP, got: %v", bag.Items)
	}
}

func TestSqrtHalvesDimensionAndUnitConversion(t *testing.T) {
	src := `
dimension Energy = M * L^2 / T^2
unit Erg = 1 / 10000000 * J
let m: Qty[M] = 2.0 [kg]
let v: Qty[L/T] = 3.0 [m/s]
let ke: Qty[Energy] = 0.5 * m * v^2
let ke_j = ke to [J]
let ke_erg = ke to [Erg]
let area: Qty[L^2] = 9.0 [m^2]
let side: Qty[L] = sqrt(area)
`
	_, bag := checkSource(t, src, Options{})
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %v", bag.Items)
	}
}

func TestPoissonDimRules(t *testing.T) {
	env := NewDimEnv()
	qDim, _ := env.ParseDimExprString("L")
	pDim, _ := env.ParseDimExprString("M*L/T")
	hDim, _ := env.ParseDimExprString("M*L^2/T^2")
	// {H, p} has dim D_H + D_p - (D_q + D_p) = D_H - D_q = M*L/T^2 (Force!)
	res, err := CheckPoissonDims(hDim, pDim, []dim.Vec{qDim}, []dim.Vec{pDim})
	if err != nil {
		t.Fatalf("unexpected poisson dim error: %v", err)
	}
	wantForce, _ := env.ParseDimExprString("M*L*T^-2")
	if !DimEqual(res, wantForce) {
		t.Fatalf("expected {H,p} dim %s, got %s", DimString(wantForce, env), DimString(res, env))
	}

	// Mismatched canonical action pairs must fail.
	badP := dimBasis(dim.M)
	if _, err := CheckPoissonDims(hDim, pDim, []dim.Vec{qDim, qDim}, []dim.Vec{pDim, badP}); err == nil || err.Code != "E_DIM_MISMATCH" {
		t.Fatalf("expected E_DIM_MISMATCH on mismatched action pairs, got %v", err)
	}
}

// --- Strict numeric promotion tests ---

func TestSilentFloatToRatAndIntervalFloatRejected(t *testing.T) {
	src := `
let r: Rat = 3.14f
let iv: Interval = interval(1, 2)
let bad = iv + 3.14f
`
	_, bag := checkSource(t, src, Options{})
	if _, ok := hasDiagCode(bag, "E_TYPE_MISMATCH"); !ok {
		t.Fatalf("expected E_TYPE_MISMATCH for silent Float -> Rat, got: %v", bag.Items)
	}
	if _, ok := hasDiagCode(bag, "E_PROMO_UNCERTIFIED"); !ok {
		t.Fatalf("expected E_PROMO_UNCERTIFIED for Interval + Float, got: %v", bag.Items)
	}
}

func TestOverlappingIntervalCmpAsBoolRejected(t *testing.T) {
	src := `
if interval(0, 2) == interval(1, 3) {
    println("bad")
}
`
	_, bag := checkSource(t, src, Options{})
	if _, ok := hasDiagCode(bag, "E_INTERVAL_COERCE"); !ok {
		t.Fatalf("expected E_INTERVAL_COERCE for TriBool in if condition, got: %v", bag.Items)
	}
}

func TestValidWideningIntToRatAndInterval(t *testing.T) {
	src := `
let a: Rat = 3
let b: Rat = a + 1
let iv: Interval = interval(1, 2)
let iv2: Interval = iv + 3
let iv3: Interval = iv + 0.5
`
	_, bag := checkSource(t, src, Options{})
	if bag.HasErrors() {
		t.Fatalf("unexpected errors on valid lossless widenings: %v", bag.Items)
	}
}

func TestImmutabilityArityAndExhaustiveMatch(t *testing.T) {
	src := `
let x = 1
x = 2
type Color = Red | Green | Blue
let c = Red
let n = match c {
    Red => 1,
    Green => 2,
}
let g = gcd(12)
`
	_, bag := checkSource(t, src, Options{})
	if _, ok := hasDiagCode(bag, "E_IMMUTABLE"); !ok {
		t.Fatalf("expected E_IMMUTABLE, got: %v", bag.Items)
	}
	if _, ok := hasDiagCode(bag, "E_MATCH_NONEXHAUSTIVE"); !ok {
		t.Fatalf("expected E_MATCH_NONEXHAUSTIVE, got: %v", bag.Items)
	}
	if _, ok := hasDiagCode(bag, "E_ARITY"); !ok {
		t.Fatalf("expected E_ARITY, got: %v", bag.Items)
	}
}

// --- Simplex + Farkas & VC Discharge tests ---

func TestSimplexFarkasProofAndCounterexample(t *testing.T) {
	// Infeasible system: x <= -1 AND x >= 2 (-x <= -2)
	rows := []LinConstraint{
		{Coeffs: map[string]*big.Rat{"x": big.NewRat(1, 1)}, RHS: big.NewRat(-1, 1)},
		{Coeffs: map[string]*big.Rat{"x": big.NewRat(-1, 1)}, RHS: big.NewRat(-2, 1)},
	}
	res := SolveLRA(rows, 1000)
	if res.Err != nil {
		t.Fatalf("unexpected solver error: %v", res.Err)
	}
	if res.Feasible {
		t.Fatalf("expected infeasible system, got model %v", res.Model)
	}
	if err := res.Farkas.Verify(); err != nil {
		t.Fatalf("Farkas certificate failed verification: %v", err)
	}

	// Verify strict infeasibility: x < 0 AND x >= 0 (-x <= 0)
	strictRows := []LinConstraint{
		{Coeffs: map[string]*big.Rat{"x": big.NewRat(1, 1)}, RHS: big.NewRat(0, 1), Strict: true},
		{Coeffs: map[string]*big.Rat{"x": big.NewRat(-1, 1)}, RHS: big.NewRat(0, 1), Strict: false},
	}
	sres := SolveLRA(strictRows, 1000)
	if sres.Err != nil || sres.Feasible {
		t.Fatalf("expected strict system infeasible, got feasible=%v err=%v", sres.Feasible, sres.Err)
	}
	if err := sres.Farkas.Verify(); err != nil {
		t.Fatalf("strict Farkas certificate failed verification: %v", err)
	}

	// Feasible system: x >= 1 AND x <= 3
	feasRows := []LinConstraint{
		{Coeffs: map[string]*big.Rat{"x": big.NewRat(-1, 1)}, RHS: big.NewRat(-1, 1)},
		{Coeffs: map[string]*big.Rat{"x": big.NewRat(1, 1)}, RHS: big.NewRat(3, 1)},
	}
	fres := SolveLRA(feasRows, 1000)
	if fres.Err != nil || !fres.Feasible {
		t.Fatalf("expected feasible system, got feasible=%v err=%v", fres.Feasible, fres.Err)
	}
	xv := fres.Model["x"]
	if xv.Cmp(big.NewRat(1, 1)) < 0 || xv.Cmp(big.NewRat(3, 1)) > 0 {
		t.Fatalf("model x=%s violates 1 <= x <= 3", xv.RatString())
	}
}

func TestDischargeVC_FarkasPolyAndUnknown(t *testing.T) {
	// 1. Linear arithmetic VC proved by Farkas: x >= 5 => x >= 2
	vc1 := VC{
		ID:          "vc_lra",
		Kind:        VCTheorem,
		Assumptions: []PropExpr{&PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(5, 1)}}},
		Goal:        &PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(2, 1)}},
		Strict:      true,
	}
	r1 := DischargeVC(vc1)
	if !r1.Discharged || r1.Obligation.Status != kernel.StatusProved || r1.Obligation.Rule != kernel.RuleLinArith {
		t.Fatalf("expected LinArith PROVED, got %+v", r1.Obligation)
	}
	var ev kernel.LinArithEvidence
	if err := json.Unmarshal(r1.Obligation.Evidence, &ev); err != nil || len(ev.FarkasY) == 0 {
		t.Fatalf("expected valid FarkasY evidence, got %s err=%v", string(r1.Obligation.Evidence), err)
	}

	// 2. Polynomial identity proved by PolyEq: (x + y)^2 == x^2 + 2*x*y + y^2
	lhs := &ArithBin{Op: "^", LHS: &ArithBin{Op: "+", LHS: &ArithVar{"x"}, RHS: &ArithVar{"y"}}, RHS: &ArithConst{big.NewRat(2, 1)}}
	rhs := &ArithBin{
		Op: "+",
		LHS: &ArithBin{
			Op:  "+",
			LHS: &ArithBin{Op: "^", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(2, 1)}},
			RHS: &ArithBin{Op: "*", LHS: &ArithBin{Op: "*", LHS: &ArithConst{big.NewRat(2, 1)}, RHS: &ArithVar{"x"}}, RHS: &ArithVar{"y"}},
		},
		RHS: &ArithBin{Op: "^", LHS: &ArithVar{"y"}, RHS: &ArithConst{big.NewRat(2, 1)}},
	}
	vc2 := VC{ID: "vc_poly", Kind: VCTheorem, Goal: &PropCmp{Op: "==", LHS: lhs, RHS: rhs}, Strict: true}
	r2 := DischargeVC(vc2)
	if !r2.Discharged || r2.Obligation.Rule != kernel.RulePolyEq {
		t.Fatalf("expected PolyEq PROVED, got %+v", r2.Obligation)
	}

	// 3. Unsound theorem x >= 0 with no hypothesis is REFUTED with counterexample.
	vc3 := VC{ID: "vc_bad", Kind: VCTheorem, Goal: &PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(0, 1)}}, Strict: true}
	r3 := DischargeVC(vc3)
	if !r3.Refuted || r3.Obligation.Status != kernel.StatusRefuted || len(r3.Counterexample) == 0 {
		t.Fatalf("expected REFUTED with counterexample, got %+v ce=%v", r3.Obligation, r3.Counterexample)
	}

	// 4. Nonlinear / opaque theorem MUST remain honestly UNKNOWN.
	vc4 := VC{ID: "vc_unk", Kind: VCTheorem, Goal: &PropOpaque{Text: "sin(x)^2 + cos(x)^2 == 1"}, Strict: true}
	r4 := DischargeVC(vc4)
	if !r4.Unknown || r4.Obligation.Status != kernel.StatusUnknown {
		t.Fatalf("expected UNKNOWN, got %+v", r4.Obligation)
	}
}

func TestTheoremUnprovedRejectedUnderStrict(t *testing.T) {
	// Nonlinear unprovable theorem -> E_VC_UNPROVED under --strict!
	src := `theorem opaque_claim(x: Int) { x * x * x == 2 * x } by auto`
	_, bag := checkSource(t, src, Options{Strict: true})
	d, ok := hasDiagCode(bag, "E_VC_UNPROVED")
	if !ok {
		t.Fatalf("expected E_VC_UNPROVED under --strict, got: %v", bag.Items)
	}
	if d.ProofStatus != string(kernel.StatusUnknown) {
		t.Fatalf("expected proof_status UNKNOWN, got %q", d.ProofStatus)
	}

	// Refuted linear theorem -> E_VC_REFUTED with counterexample!
	srcBad := `theorem bad(x: Int) { x >= 0 } by auto`
	_, bagBad := checkSource(t, srcBad, Options{Strict: true})
	db, ok := hasDiagCode(bagBad, "E_VC_REFUTED")
	if !ok {
		t.Fatalf("expected E_VC_REFUTED for bad theorem, got: %v", bagBad.Items)
	}
	if len(db.Counterexample) == 0 {
		t.Fatalf("expected counterexample on E_VC_REFUTED")
	}

	// Proved theorem passes with zero errors!
	srcGood := `theorem good(x: Int) requires x >= 5 { x >= 2 } by farkas`
	prog, bagGood := checkSource(t, srcGood, Options{Strict: true})
	if bagGood.HasErrors() {
		t.Fatalf("expected good theorem to pass, got: %v", bagGood.Items)
	}
	if len(prog.Obligations) == 0 || prog.Obligations[0].Status != kernel.StatusProved {
		t.Fatalf("expected PROVED obligation, got: %+v", prog.Obligations)
	}
}

func TestMapKeyValidation(t *testing.T) {
	src := `let m = #{ 1.5f: 10 }`
	_, bag := checkSource(t, src, Options{})
	if _, ok := hasDiagCode(bag, "E_TYPE_MISMATCH"); !ok {
		t.Fatalf("expected E_TYPE_MISMATCH for Float map key, got: %v", bag.Items)
	}
}

func TestLoopHavocDropsMutatedAssumption(t *testing.T) {
	ctx := NewPathContext()
	ctx.Assume(&PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(0, 1)}})
	ctx.Assume(&PropCmp{Op: ">=", LHS: &ArithVar{"y"}, RHS: &ArithConst{big.NewRat(10, 1)}})
	ctx.Havoc(map[string]bool{"x": true})
	if len(ctx.Assumptions) != 1 {
		t.Fatalf("expected only unmodified assumption y >= 10 to survive havoc, got %v", ctx.Assumptions)
	}
	if ctx.Assumptions[0].FreeVars()["x"] {
		t.Fatalf("assumption mentioning mutated var x should have been dropped")
	}
}

// Keep ast import used in case needed for direct node tests.
var _ ast.Node
