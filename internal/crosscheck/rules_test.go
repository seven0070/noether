package crosscheck

// Cross-check coverage for the rules the Python verifier now re-implements independently.
//
// For every rule: a valid certificate must be AGREED_VALID (both verifiers independently accept it),
// and each tampered variant - mutated evidence with a recomputed digest, mutated evidence with a STALE
// digest, wrong/promoted obligation status with a recomputed digest, and an overall_status promotion
// with a recomputed digest - must be AGREED_INVALID. Any DISAGREEMENT fails the test immediately
// (CrossCheckCert returns an error). The harness also counts every verdict pair it observes.

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sat/rup"
)

var (
	tallyAgreedValid, tallyAgreedInvalid, tallyPartial int64
)

const fxSrc = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"

func ob(t testing.TB, id string, st kernel.Status, rule kernel.Rule, goal string, ev any, subs ...kernel.Obligation) kernel.Obligation {
	t.Helper()
	o, err := kernel.NewObligation(id, diag.Span{File: "fx.noe", Line: 1, Col: 1, EndCol: 5}, st, rule, goal, ev, subs...)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func mkCert(v2 bool, obs ...kernel.Obligation) *kernel.Cert {
	if v2 {
		return kernel.FinalizeCertV2(fxSrc, obs)
	}
	return kernel.FinalizeCert(fxSrc, obs)
}

type fixture struct {
	name        string
	v2          bool
	valid       func(t testing.TB) kernel.Obligation
	bad         map[string]func(t testing.TB) kernel.Obligation // mutated evidence/goal, digest recomputed
	wrongStatus kernel.Status                                   // a status this rule must not accept
}

func runCert(t *testing.T, dir, name string, c *kernel.Cert) Report {
	t.Helper()
	rep, err := CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, name+".cert.json"), c))
	if err != nil {
		t.Fatalf("%s: %v\n%+v", name, err, rep)
	}
	switch rep.Status {
	case StatusAgreedValid:
		atomic.AddInt64(&tallyAgreedValid, 1)
	case StatusAgreedInvalid:
		atomic.AddInt64(&tallyAgreedInvalid, 1)
	case StatusPartialUnsupported:
		atomic.AddInt64(&tallyPartial, 1)
	}
	return rep
}

func riskFree(t *testing.T, f fixture) {
	needPython(t)
	dir := t.TempDir()
	valid := f.valid(t)
	c := mkCert(f.v2, valid)
	if err := kernel.Verify(c); err != nil {
		t.Fatalf("%s: fixture must be accepted by the in-process kernel: %v", f.name, err)
	}
	mustAgree(t, runCertNoFatal(t, dir, f.name+"-valid", c), nil, StatusAgreedValid)

	first := ""
	for name, mk := range f.bad {
		bc := mkCert(f.v2, mk(t))
		rep := runCert(t, dir, f.name+"-"+name, bc)
		if rep.Status != StatusAgreedInvalid {
			t.Errorf("%s/%s: want AGREED_INVALID, got %s (go=%s py=%s)\n go: %s\n py: %s", f.name, name,
				rep.Status, rep.Go.Outcome, rep.Python.Outcome, rep.Go.Output, rep.Python.Output)
		}
		if first == "" {
			first = name
		}
	}
	if first != "" { // mutated evidence under the ORIGINAL (now stale) digest
		stale := mkCert(f.v2, f.bad[first](t))
		stale.KernelDigestSHA256 = c.KernelDigestSHA256
		rep := runCert(t, dir, f.name+"-stale", stale)
		if rep.Status != StatusAgreedInvalid {
			t.Errorf("%s/stale-digest: want AGREED_INVALID, got %s", f.name, rep.Status)
		}
	}
	if f.wrongStatus != "" { // status promotion / wrong status, digest recomputed
		w := f.valid(t)
		w.Status = f.wrongStatus
		rep := runCert(t, dir, f.name+"-status", mkCert(f.v2, w))
		if rep.Status != StatusAgreedInvalid {
			t.Errorf("%s/status=%s: want AGREED_INVALID, got %s (go=%s py=%s)", f.name, f.wrongStatus, rep.Status, rep.Go.Output, rep.Python.Output)
		}
	}
	if valid.Status != kernel.StatusProved { // overall_status promoted above its weakest obligation
		oc := mkCert(f.v2, f.valid(t))
		oc.OverallStatus = kernel.StatusProved
		oc.KernelDigestSHA256 = kernel.ComputeDigest(oc)
		rep := runCert(t, dir, f.name+"-overall", oc)
		if rep.Status != StatusAgreedInvalid {
			t.Errorf("%s/overall-promoted: want AGREED_INVALID, got %s", f.name, rep.Status)
		}
	}
}

func runCertNoFatal(t *testing.T, dir, name string, c *kernel.Cert) Report {
	t.Helper()
	rep, err := CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, name+".cert.json"), c))
	if err != nil {
		t.Fatalf("%s: %v\n%+v", name, err, rep)
	}
	if rep.Status == StatusAgreedValid {
		atomic.AddInt64(&tallyAgreedValid, 1)
	}
	return rep
}

func rcl(c ...int32) rup.Clause { return rup.Clause(c) }

func fixtures() []fixture {
	P, C, B, R, U, K := kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded, kernel.StatusRefuted, kernel.StatusUnknown, kernel.StatusChecked
	_ = U
	ibOK := func(t testing.TB) kernel.Obligation {
		return ob(t, "ib1", C, kernel.RuleIntervalBound, "x*x + 1 > 0 on [-1, 1]", kernel.IntervalBoundEvidence{
			Expr: "x*x + 1", Vars: []string{"x"}, Op: ">",
			Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"-1", "0"}}}, {Bounds: map[string][2]string{"x": {"0", "1"}}}}})
	}
	ibRef := func(w string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "ib2", R, kernel.RuleIntervalBound, "x - 1 >= 0 on [0, 2]", kernel.IntervalBoundEvidence{
				Expr: "x - 1", Vars: []string{"x"}, Op: ">=", Witness: map[string]string{"x": w}})
		}
	}
	ibBox := func(expr, op string, boxes ...[2]string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			bs := []kernel.IntervalBox{}
			for _, b := range boxes {
				bs = append(bs, kernel.IntervalBox{Bounds: map[string][2]string{"x": b}})
			}
			return ob(t, "ib1", C, kernel.RuleIntervalBound, "x*x + 1 > 0 on [-1, 1]",
				kernel.IntervalBoundEvidence{Expr: expr, Vars: []string{"x"}, Op: op, Boxes: bs})
		}
	}
	// 2-D cover: boxes tile [0,2]x[0,1].
	ib2d := func(gap bool) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			mb := func(a, b, c, d string) kernel.IntervalBox {
				return kernel.IntervalBox{Bounds: map[string][2]string{"x": {a, b}, "y": {c, d}}}
			}
			bs := []kernel.IntervalBox{mb("0", "1", "0", "1"), mb("1", "2", "0", "1")}
			if gap {
				bs = []kernel.IntervalBox{mb("0", "1", "0", "1"), mb("3/2", "2", "0", "1")}
			}
			return ob(t, "ib3", C, kernel.RuleIntervalBound, "x*x + y*y + 1 > 0", kernel.IntervalBoundEvidence{
				Expr: "x*x + y*y + 1", Vars: []string{"x", "y"}, Op: ">", Boxes: bs})
		}
	}
	indBase := func(l, r string) kernel.Obligation {
		return kernel.Obligation{}
	}
	_ = indBase
	ind := func(baseR, stepL, stepR, baseGoal string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			base := ob(t, "base", P, kernel.RulePolyEq, "P(0)", kernel.PolyEqEvidence{LHS: "0", RHS: baseR})
			step := ob(t, "step", P, kernel.RulePolyEq, "P(k)=>P(k+1)", kernel.PolyEqEvidence{LHS: stepL, RHS: stepR})
			return ob(t, "ind", P, kernel.RuleInduction1D, "forall n: P(n)",
				kernel.Induction1DEvidence{BaseGoal: baseGoal, StepGoal: "P(k)=>P(k+1)"}, base, step)
		}
	}
	prime := func(n, kind, st string, cert any) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			var raw json.RawMessage
			if cert != nil {
				raw, _ = json.Marshal(cert)
			}
			status := P
			if kind == "composite" {
				status = R
			}
			if kind == "bpsw" {
				status = kernel.StatusUnknown
			}
			return ob(t, "pc", status, kernel.RulePrimeCert, "is_prime("+n+")", kernel.PrimeCertEvidence{N: n, Kind: kind, Status: st, Cert: raw})
		}
	}
	type pf = kernel.PrattFactor
	pratt101 := func(g string) kernel.PrattCert {
		return kernel.PrattCert{N: "101", G: g, Factors: []pf{{P: "2"}, {P: "5"}}}
	}
	pock := func(f []kernel.PocklingtonFactor) kernel.PocklingtonCert {
		return kernel.PocklingtonCert{N: "2147483647", A: "7", Factors: f}
	}
	sos := func(lb, c string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "sos", P, kernel.RuleSOS, "x^2 + 2*x + 3 >= "+lb, kernel.SOSEvidence{
				Poly: "x^2 + 2*x + 3", LowerBound: lb, Terms: []kernel.SOSTerm{{Coeff: c, Poly: "x + 1"}}, Vars: []string{"x"}})
		}
	}
	bpi := func(vec ...string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "bpi", P, kernel.RuleBuckinghamPi, "pi group", kernel.BuckinghamPiEvidence{
				Names: []string{"v", "L", "g"}, Dims: []string{"L*T^-1", "L", "L*T^-2"}, Vectors: [][]string{vec}})
		}
	}
	sieve := func(mut func(*kernel.CollatzSieveEvidence)) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			rules, err := num.CollatzSieve(4)
			if err != nil {
				t.Fatal(err)
			}
			ev := kernel.CollatzSieveEvidence{K: 4, Total: 16}
			for _, r := range rules {
				ev.Rules = append(ev.Rules, kernel.CollatzRuleEvidence{Residue: r.Residue.String(), Steps: r.Steps, A: r.A.String(), B: r.B.String()})
			}
			if mut != nil {
				mut(&ev)
			}
			return ob(t, "cs", B, kernel.RuleCollatzSieve, "collatz sieve mod 16", ev)
		}
	}
	crange := func(mut func(*kernel.CollatzRangeEvidence)) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			res, err := num.CollatzRange(num.NewInt(1), num.NewInt(500))
			if err != nil {
				t.Fatal(err)
			}
			ev := kernel.CollatzRangeEvidence{Lo: "1", Hi: "500", Limit: 1000, MaxSteps: res.MaxSteps,
				MaxStepN: res.MaxStepN.String(), MaxPeak: res.MaxPeak.String(), MaxPeakN: res.MaxPeakN.String()}
			if mut != nil {
				mut(&ev)
			}
			return ob(t, "cr", B, kernel.RuleCollatzRange, "collatz range", ev)
		}
	}
	grob := func(cof, goal string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "g1", P, kernel.RuleGrobnerIdeal, goal, kernel.GrobnerIdealEvidence{
				Target: "x^2*y - x*y^2", Gens: []string{"x - y", "y"}, Cofactors: []string{cof, "0"}, Vars: []string{"x", "y"}})
		}
	}
	null := func(c1, goal string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "n1", P, kernel.RuleNullstellensatz, goal, kernel.NullstellensatzEvidence{
				Gens: []string{"x", "1 - x"}, Cofactors: []string{c1, "1"}, Vars: []string{"x"}})
		}
	}
	smtm := func(y string, model []bool) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "sm", P, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
				NumVars: 3, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}, {rup.Lit(2, true)}},
				Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lia", Expr: "x + y == 5"}, {Var: 1, Kind: "eq", Expr: "x == 2"}, {Var: 2, Kind: "lra", Expr: "x > y"}},
				Model: model, RatEnv: map[string]string{"x": "2", "y": y}, IntVars: []string{"x", "y"}})
		}
	}
	mat := func(ev kernel.MatCertEvidence, st kernel.Status) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation { return ob(t, "mc", st, kernel.RuleMatCert, "mat "+ev.Op, ev) }
	}
	invA := [][]string{{"2", "1"}, {"1", "1"}}
	detLU := func(u00 string) *kernel.MatLUWitness {
		return &kernel.MatLUWitness{P: []int{1, 0}, L: [][]string{{"1", "0"}, {"0", "1"}}, U: [][]string{{u00, "4"}, {"0", "2"}}}
	}
	charEv := func(c0 string) kernel.MatCertEvidence {
		return kernel.MatCertEvidence{Op: "charpoly", A: [][]string{{"2", "1"}, {"1", "2"}}, Coeffs: []string{c0, "-4", "1"},
			CharEvals: []kernel.CharPolyEvalWitness{
				{Lambda: "0", Value: "3", LU: kernel.MatLUWitness{P: []int{0, 1}, L: [][]string{{"1", "0"}, {"1/2", "1"}}, U: [][]string{{"-2", "-1"}, {"0", "-3/2"}}}},
				{Lambda: "1", Value: "0", LU: kernel.MatLUWitness{P: []int{0, 1}, L: [][]string{{"1", "0"}, {"1", "1"}}, U: [][]string{{"-1", "-1"}, {"0", "0"}}}},
				{Lambda: "2", Value: "-1", LU: kernel.MatLUWitness{P: []int{1, 0}, L: [][]string{{"1", "0"}, {"0", "1"}}, U: [][]string{{"-1", "0"}, {"0", "-1"}}}}}}
	}
	kr := func(box [2]string) kernel.MatCertEvidence {
		return kernel.MatCertEvidence{Op: "krawczyk", AIv: [][][2]string{{{"2", "2"}, {"0", "0"}}, {{"0", "0"}, {"3", "3"}}},
			BIv: [][2]string{{"4", "4"}, {"9", "9"}}, XBox: [][2]string{{"19/10", "21/10"}, box}}
	}
	type ce = kernel.ComplexRatEntry
	pX := [][]ce{{{"0", "0"}, {"1", "0"}}, {{"1", "0"}, {"0", "0"}}}
	pY := [][]ce{{{"0", "0"}, {"0", "-1"}}, {{"0", "1"}, {"0", "0"}}}
	pZ := [][]ce{{{"1", "0"}, {"0", "0"}}, {{"0", "0"}, {"-1", "0"}}}
	twoIZ := [][]ce{{{"0", "2"}, {"0", "0"}}, {{"0", "0"}, {"0", "-2"}}}
	ket0 := []ce{{"1", "0"}, {"0", "0"}}
	qr := func(st kernel.Status, ev kernel.QuantumCertEvidence) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "q", st, kernel.RuleQuantumCert, "quantum "+ev.Kind, ev)
		}
	}
	civ := func(rl, rh, il, ih string) kernel.ComplexIVEntry {
		return kernel.ComplexIVEntry{Re: [2]string{rl, rh}, Im: [2]string{il, ih}}
	}
	ivX := func(off string) [][]kernel.ComplexIVEntry {
		return [][]kernel.ComplexIVEntry{{civ("0", "0", "0", "0"), civ("1", "1", "0", "0")}, {civ("1", off, "0", "0"), civ("0", "0", "0", "0")}}
	}
	ivY := [][]kernel.ComplexIVEntry{{civ("0", "0", "0", "0"), civ("0", "0", "-1", "-1")}, {civ("0", "0", "1", "1"), civ("0", "0", "0", "0")}}
	ivTwoIZ := [][]kernel.ComplexIVEntry{{civ("0", "0", "2", "2"), civ("0", "0", "0", "0")}, {civ("0", "0", "0", "0"), civ("0", "0", "-2", "-2")}}
	ivPsi := []kernel.ComplexIVEntry{civ("1", "1", "0", "0"), civ("0", "0", "0", "0")}
	pde := func(cfl float64, tol float64) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "pde", K, kernel.RulePdeMonitor, "ns2d monitor", kernel.PdeMonitorEvidence{
				Scheme: "ns2d-rk4-fft", CFL: cfl, CFLLimit: 0.5, MaxDiv: 1e-13, EnergyRatio: 0.992, NormErr: 1e-14, Tol: tol})
		}
	}
	bmc := func(x2, safe string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "bmc", R, kernel.RuleBmcCert, "counter reaches bad state", kernel.BmcCertEvidence{
				Mode: "refuted", K: 2, Init: "x == 0", Trans: "x_next == x + 1", Safe: safe,
				Trace: []kernel.BmcStep{{Step: 0, State: map[string]string{"x": "0"}}, {Step: 1, State: map[string]string{"x": "1"}}, {Step: 2, State: map[string]string{"x": x2}}}})
		}
	}
	synth := func(cand string) func(t testing.TB) kernel.Obligation {
		return func(t testing.TB) kernel.Obligation {
			return ob(t, "sy", B, kernel.RuleSynthCert, "double(x)", kernel.SynthCertEvidence{
				Spec: "res == x + x", Candidate: cand, Mode: "bounded", Inputs: []map[string]string{{"x": "0"}, {"x": "3"}, {"x": "-5"}}})
		}
	}
	return []fixture{
		{name: "IntervalBound-certified", valid: ibOK, wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"wrong-op": ibBox("x*x + 1", "<", [2]string{"-1", "0"}, [2]string{"0", "1"}),
			"gap":      ibBox("x*x + 1", ">", [2]string{"-1", "0"}),
			"false":    ibBox("x*x - 1", ">", [2]string{"-1", "0"}, [2]string{"0", "1"}),
			"div0":     ibBox("1/x", ">", [2]string{"-1", "0"}, [2]string{"0", "1"})}},
		{name: "IntervalBound-refuted", valid: ibRef("0"), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"witness-outside-domain": ibRef("3"), "witness-holds": ibRef("2")}},
		{name: "IntervalBound-2D-cover", valid: ib2d(false), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{"gap": ib2d(true)}},
		{name: "Induction1D", valid: ind("0", "(k+1)^2", "k^2 + 2*k + 1", "P(0)"), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"false-step": ind("0", "(k+1)^2", "k^2 + 2*k", "P(0)"), "false-base": ind("1", "(k+1)^2", "k^2 + 2*k + 1", "P(0)"),
			"wrong-base-goal": ind("0", "(k+1)^2", "k^2 + 2*k + 1", "P(1)")}},
		{name: "PrimeCert-det_mr", valid: prime("1000000007", "det_mr", "PROVED_PRIME", nil), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"composite": prime("91", "det_mr", "PROVED_PRIME", nil), "wrong-status-field": prime("1000000007", "det_mr", "COMPOSITE", nil)}},
		{name: "PrimeCert-pratt", valid: prime("101", "pratt", "PROVED_PRIME", pratt101("2")), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"bad-witness":    prime("101", "pratt", "PROVED_PRIME", pratt101("10")),
			"missing-factor": prime("101", "pratt", "PROVED_PRIME", kernel.PrattCert{N: "101", G: "2", Factors: []pf{{P: "2"}}}),
			"n-mismatch":     prime("103", "pratt", "PROVED_PRIME", pratt101("2"))}},
		{name: "PrimeCert-pocklington", valid: prime("2147483647", "pocklington", "PROVED_PRIME", pock([]kernel.PocklingtonFactor{{P: "31", Exp: 1}, {P: "151", Exp: 1}, {P: "331", Exp: 1}})), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"F-too-small": prime("2147483647", "pocklington", "PROVED_PRIME", pock([]kernel.PocklingtonFactor{{P: "31", Exp: 1}, {P: "151", Exp: 1}})),
			"bad-base":    prime("2147483647", "pocklington", "PROVED_PRIME", kernel.PocklingtonCert{N: "2147483647", A: "2", Factors: []kernel.PocklingtonFactor{{P: "31", Exp: 1}, {P: "151", Exp: 1}, {P: "331", Exp: 1}}})}},
		{name: "PrimeCert-composite", valid: prime("91", "composite", "COMPOSITE", kernel.CompositeCert{Factor: "7"}), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"not-a-factor": prime("91", "composite", "COMPOSITE", kernel.CompositeCert{Factor: "5"}), "trivial-factor": prime("91", "composite", "COMPOSITE", kernel.CompositeCert{Factor: "91"})}},
		{name: "PrimeCert-bpsw", valid: prime("618970019642690137449562111", "bpsw", "PROBABILISTIC_PRIME", nil), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"composite": prime("618970019642690137449562113", "bpsw", "PROBABILISTIC_PRIME", nil)}},
		{name: "SOS", valid: sos("2", "1"), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{"wrong-bound": sos("3", "1"), "negative-coeff": sos("2", "-1")}},
		{name: "BuckinghamPi", valid: bpi("2", "-1", "-1"), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"not-dimensionless": bpi("1", "-1", "-1"), "zero-vector": bpi("0", "0", "0")}},
		{name: "CollatzSieve", valid: sieve(nil), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"tampered-b":  sieve(func(e *kernel.CollatzSieveEvidence) { e.Rules[0].B = e.Rules[0].B + "0" }),
			"wrong-total": sieve(func(e *kernel.CollatzSieveEvidence) { e.Total = 8 }),
			"dup-residue": sieve(func(e *kernel.CollatzSieveEvidence) { e.Rules = append(e.Rules, e.Rules[0]) }),
			"wrong-steps": sieve(func(e *kernel.CollatzSieveEvidence) { e.Rules[0].Steps++ })}},
		{name: "CollatzRange", valid: crange(nil), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"max-steps":  crange(func(e *kernel.CollatzRangeEvidence) { e.MaxSteps++ }),
			"peak":       crange(func(e *kernel.CollatzRangeEvidence) { e.MaxPeak = e.MaxPeak + "1" }),
			"peak-n":     crange(func(e *kernel.CollatzRangeEvidence) { e.MaxPeakN = "1" }),
			"over-limit": crange(func(e *kernel.CollatzRangeEvidence) { e.Limit = 10 })}},
		{name: "GrobnerIdeal", v2: true, valid: grob("x*y", "x^2*y - x*y^2 in <x - y, y>"), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"wrong-cofactor": grob("x*y + 1", "x^2*y - x*y^2 in <x - y, y>"), "goal-gens": grob("x*y", "x^2*y - x*y^2 in <x + y, y>")}},
		{name: "Nullstellensatz", v2: true, valid: null("1", "1 in <x, 1 - x>"), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"wrong-cofactor": null("2", "1 in <x, 1 - x>"), "goal-gens": null("1", "1 in <x, 1 + x>")}},
		{name: "SmtModel", v2: true, valid: smtm("3", []bool{true, true, false}), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"env-breaks-atom": smtm("4", []bool{true, true, false}), "model-breaks-clause": smtm("3", []bool{false, true, false}),
			"fractional-int-var": smtm("5/2", []bool{false, true, false})}},
		{name: "MatCert-inv", v2: true, valid: mat(kernel.MatCertEvidence{Op: "inv", A: invA, B: [][]string{{"1", "-1"}, {"-1", "2"}}}, P), wrongStatus: C,
			bad: map[string]func(testing.TB) kernel.Obligation{"wrong-inverse": mat(kernel.MatCertEvidence{Op: "inv", A: invA, B: [][]string{{"1", "0"}, {"0", "1"}}}, P)}},
		{name: "MatCert-solve", v2: true, valid: mat(kernel.MatCertEvidence{Op: "solve", A: [][]string{{"2", "1"}, {"1", "3"}}, RHS: []string{"5", "5"}, X: []string{"2", "1"}}, P), wrongStatus: C,
			bad: map[string]func(testing.TB) kernel.Obligation{"wrong-x": mat(kernel.MatCertEvidence{Op: "solve", A: [][]string{{"2", "1"}, {"1", "3"}}, RHS: []string{"5", "5"}, X: []string{"2", "2"}}, P)}},
		{name: "MatCert-nullspace", v2: true, valid: mat(kernel.MatCertEvidence{Op: "nullspace", A: [][]string{{"1", "2", "3"}, {"2", "4", "6"}}, N: [][]string{{"-2", "-3"}, {"1", "0"}, {"0", "1"}}, Pivots: []int{1, 2}}, P), wrongStatus: C,
			bad: map[string]func(testing.TB) kernel.Obligation{
				"not-in-kernel":   mat(kernel.MatCertEvidence{Op: "nullspace", A: [][]string{{"1", "2", "3"}, {"2", "4", "6"}}, N: [][]string{{"-2", "-3"}, {"1", "1"}, {"0", "1"}}, Pivots: []int{1, 2}}, P),
				"dup-pivot":       mat(kernel.MatCertEvidence{Op: "nullspace", A: [][]string{{"1", "2", "3"}, {"2", "4", "6"}}, N: [][]string{{"-2", "-3"}, {"1", "0"}, {"0", "1"}}, Pivots: []int{1, 1}}, P),
				"too-few-columns": mat(kernel.MatCertEvidence{Op: "nullspace", A: [][]string{{"1", "2", "3"}, {"2", "4", "6"}}, N: [][]string{{"-2"}, {"1"}, {"0"}}, Pivots: []int{1}}, P)}},
		{name: "MatCert-det", v2: true, valid: mat(kernel.MatCertEvidence{Op: "det", A: [][]string{{"0", "2"}, {"3", "4"}}, Det: "-6", LU: detLU("3")}, P), wrongStatus: C,
			bad: map[string]func(testing.TB) kernel.Obligation{
				"wrong-det": mat(kernel.MatCertEvidence{Op: "det", A: [][]string{{"0", "2"}, {"3", "4"}}, Det: "6", LU: detLU("3")}, P),
				"bad-lu":    mat(kernel.MatCertEvidence{Op: "det", A: [][]string{{"0", "2"}, {"3", "4"}}, Det: "-6", LU: detLU("5")}, P)}},
		{name: "MatCert-rref", v2: true, valid: mat(kernel.MatCertEvidence{Op: "rref", A: [][]string{{"2", "0"}, {"1", "1"}}, E: [][]string{{"1/2", "0"}, {"-1/2", "1"}}, EInv: [][]string{{"2", "0"}, {"1", "1"}}, R: [][]string{{"1", "0"}, {"0", "1"}}}, P), wrongStatus: C,
			bad: map[string]func(testing.TB) kernel.Obligation{"wrong-r": mat(kernel.MatCertEvidence{Op: "rref", A: [][]string{{"2", "0"}, {"1", "1"}}, E: [][]string{{"1/2", "0"}, {"-1/2", "1"}}, EInv: [][]string{{"2", "0"}, {"1", "1"}}, R: [][]string{{"1", "0"}, {"0", "2"}}}, P)}},
		{name: "MatCert-charpoly", v2: true, valid: mat(charEv("3"), P), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{"wrong-coeff": mat(charEv("4"), P)}},
		{name: "MatCert-krawczyk", v2: true, valid: mat(kr([2]string{"29/10", "31/10"}), C), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"box-misses-solution": mat(kr([2]string{"0", "1"}), C)}},
		{name: "QuantumCert-hermitian", v2: true, valid: qr(P, kernel.QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexRat", A: pX}), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"refuted-but-holds": qr(R, kernel.QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexRat", A: pX}),
			"not-hermitian":     qr(P, kernel.QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexRat", A: [][]ce{{{"0", "0"}, {"1", "0"}}, {{"2", "0"}, {"0", "0"}}}})}},
		{name: "QuantumCert-unitary", v2: true, valid: qr(P, kernel.QuantumCertEvidence{Kind: "unitary", Mode: "ComplexRat", A: pY}), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"not-unitary": qr(P, kernel.QuantumCertEvidence{Kind: "unitary", Mode: "ComplexRat", A: [][]ce{{{"1", "0"}, {"1", "0"}}, {{"0", "0"}, {"1", "0"}}}})}},
		{name: "QuantumCert-commutator", v2: true, valid: qr(P, kernel.QuantumCertEvidence{Kind: "commutator", Mode: "ComplexRat", A: pX, B: pY, C: twoIZ}), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"wrong-c": qr(P, kernel.QuantumCertEvidence{Kind: "commutator", Mode: "ComplexRat", A: pX, B: pY, C: pZ})}},
		{name: "QuantumCert-heisenberg", v2: true, valid: qr(P, kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexRat", A: pX, B: pY, Psi: ket0}), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"unnormalised":  qr(P, kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexRat", A: pX, B: pY, Psi: []ce{{"2", "0"}, {"0", "0"}}}),
			"not-hermitian": qr(P, kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexRat", A: pX, B: [][]ce{{{"0", "0"}, {"1", "0"}}, {{"3", "0"}, {"0", "0"}}}, Psi: ket0})}},
		{name: "QuantumCert-IV-hermitian", v2: true, valid: qr(C, kernel.QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexIV", AIv: ivX("1")}), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"not-symmetric": qr(C, kernel.QuantumCertEvidence{Kind: "hermitian", Mode: "ComplexIV", AIv: ivX("2")})}},
		{name: "QuantumCert-IV-unitary", v2: true, valid: qr(C, kernel.QuantumCertEvidence{Kind: "unitary", Mode: "ComplexIV", AIv: ivX("1")}), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"not-unitary": qr(C, kernel.QuantumCertEvidence{Kind: "unitary", Mode: "ComplexIV", AIv: [][]kernel.ComplexIVEntry{{civ("1", "1", "0", "0"), civ("1", "1", "0", "0")}, {civ("0", "0", "0", "0"), civ("1", "1", "0", "0")}}})}},
		{name: "QuantumCert-IV-commutator", v2: true, valid: qr(C, kernel.QuantumCertEvidence{Kind: "commutator", Mode: "ComplexIV", AIv: ivX("1"), BIv: ivY, CIv: ivTwoIZ}), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"wrong-c": qr(C, kernel.QuantumCertEvidence{Kind: "commutator", Mode: "ComplexIV", AIv: ivX("1"), BIv: ivY, CIv: ivY})}},
		{name: "QuantumCert-IV-heisenberg", v2: true, valid: qr(C, kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexIV", AIv: ivX("1"), BIv: ivY, PsiIv: ivPsi}), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"unnormalised": qr(C, kernel.QuantumCertEvidence{Kind: "heisenberg", Mode: "ComplexIV", AIv: ivX("1"), BIv: ivY, PsiIv: []kernel.ComplexIVEntry{civ("2", "2", "0", "0"), civ("0", "0", "0", "0")}})}},
		{name: "PdeMonitor", v2: true, valid: pde(0.22, 1e-6), wrongStatus: C, bad: map[string]func(testing.TB) kernel.Obligation{
			"cfl-violation": pde(0.75, 1e-6), "tol-too-big": pde(0.22, 2)}},
		{name: "BmcCert-refuted", v2: true, valid: bmc("2", "x < 2"), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"trace-breaks-trans": bmc("5", "x < 2"), "final-state-safe": bmc("2", "x < 5")}},
		{name: "SynthCert-bounded", v2: true, valid: synth("2 * x"), wrongStatus: P, bad: map[string]func(testing.TB) kernel.Obligation{
			"candidate-falsified": synth("2 * x + 1")}},
	}
}

func TestNewRulesCrossCheck(t *testing.T) {
	needPython(t)
	fx := fixtures()
	for _, f := range fx {
		f := f
		t.Run(f.name, func(t *testing.T) { riskFree(t, f) })
	}
	t.Logf("verdict tally over new-rule fixtures: AGREED_VALID=%d AGREED_INVALID=%d PARTIAL_UNSUPPORTED=%d DISAGREEMENT=0",
		atomic.LoadInt64(&tallyAgreedValid), atomic.LoadInt64(&tallyAgreedInvalid), atomic.LoadInt64(&tallyPartial))
}

// TestNewRulesAbstentionsStayHonest: every rule/mode the Python verifier still does NOT check must
// produce PARTIAL_UNSUPPORTED (Go valid, Python exit 3, reason named), never an agreement claim, and a
// tampered digest on such a certificate is still rejected by both.
func TestNewRulesAbstentionsStayHonest(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	P, C, B, K := kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded, kernel.StatusChecked
	l0 := rup.Lit(0, false)
	rup2 := []rup.Clause{{rup.Lit(0, false), rup.Lit(1, false)}, {rup.Lit(0, true)}, {rup.Lit(1, true)}}
	smtUnsat := func(id string) kernel.Obligation {
		return ob(t, id, P, kernel.RuleSmtUnsat, "UNSAT (x + x != 2*x)", kernel.SmtUnsatEvidence{
			NumVars: 1, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(0, true)}},
			Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x + x == 2*x"}}, Trace: []rup.Clause{{}}})
	}
	cases := []struct {
		name string
		rule string
		ob   kernel.Obligation
	}{
		{"IntervalBound-transcendental", "IntervalBound", ob(t, "ibs", C, kernel.RuleIntervalBound, "sin(x) <= 1 on [0, 1]", kernel.IntervalBoundEvidence{
			Expr: "1 - sin(x)", Vars: []string{"x"}, Op: ">=", Boxes: []kernel.IntervalBox{{Bounds: map[string][2]string{"x": {"0", "1"}}}}})},
		{"SmtModel-EUF", "SmtModel", ob(t, "smf", P, kernel.RuleSmtModel, "SAT", kernel.SmtModelEvidence{
			NumVars: 3, Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}, {rup.Lit(2, true)}},
			Atoms: []kernel.SmtAtom{{Var: 0, Kind: "lia", Expr: "x + y == 5"}, {Var: 1, Kind: "eq", Expr: "f(a) == f(b)"}, {Var: 2, Kind: "eq", Expr: "a == c"}},
			Model: []bool{true, true, false}, RatEnv: map[string]string{"x": "2", "y": "3"}, IntVars: []string{"x", "y"},
			EufClasses: [][]string{{"a", "b"}, {"f(a)", "f(b)"}, {"c"}}})},
		{"QuantumCert-float64", "QuantumCert", ob(t, "qf", K, kernel.RuleQuantumCert, "Z hermitian f64", kernel.QuantumCertEvidence{
			Kind: "hermitian", Mode: "float64", Tol: 1e-12, A: [][]kernel.ComplexRatEntry{{{"1", "0"}, {"0", "0"}}, {{"0", "0"}, {"-1", "0"}}}})},
		{"BmcCert-bounded", "BmcCert", ob(t, "bb", B, kernel.RuleBmcCert, "bounded safe bmc k=1", kernel.BmcCertEvidence{Mode: "bounded", K: 1, Init: "x == 0", Trans: "x_next == x", Safe: "x == 0"},
			ob(t, "rs", P, kernel.RuleSatUnsatRup, "bmc unroll k=1 x == 0 x_next == x", kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: rup2, Trace: []rup.Clause{{}}}))},
		{"SynthCert-smt", "SynthCert", ob(t, "ss", P, kernel.RuleSynthCert, "double(x)", kernel.SynthCertEvidence{Spec: "res == 2*x", Candidate: "x + x", Mode: "smt"}, smtUnsat("su2"))},
	}
	_ = l0
	for _, c := range cases {
		cert := mkCert(true, c.ob)
		if err := kernel.Verify(cert); err != nil {
			t.Fatalf("%s: fixture must be kernel-valid: %v", c.name, err)
		}
		rep, err := CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, c.name+".json"), cert))
		mustPartial(t, rep, err, OutcomeValid)
		if !strings.Contains(rep.Python.Output, c.rule) {
			t.Errorf("%s: python should name %s: %q", c.name, c.rule, rep.Python.Output)
		}
		bad := mkCert(true, c.ob)
		bad.KernelDigestSHA256 = strings.Repeat("0", 64)
		rep, err = CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, c.name+"-baddigest.json"), bad))
		mustAgree(t, rep, err, StatusAgreedInvalid)
	}
}

// TestNewRulesExamplesAgree: real certificates produced by the freshly built noether binary for the
// shipped examples, now checked end-to-end by both verifiers.
func TestNewRulesExamplesAgree(t *testing.T) {
	needPython(t)
	if noetherEx == "" {
		t.Skip("cmd/noether did not build in this tree (parallel edits); example certificates unavailable")
	}
	dir := t.TempDir()
	for _, ex := range []string{"01_collatz_sieve", "02_sos_and_quintic_root", "03_prime_cert_gaps", "05_noether_buckingham",
		"08_grobner_geometry_proof", "14_ai_conjecture_verify_loop"} {
		cert := genCert(t, "run", "examples/"+ex+".noe", filepath.Join(dir, ex+".cert.json"))
		rep, err := CrossCheckCert(goVerify, pyScript, cert)
		mustAgree(t, rep, err, StatusAgreedValid)
	}
}

// ---------------------------------------------------------------- differential mutation sweep

func cloneJSON(v any) any {
	b, _ := json.Marshal(v)
	d := json.NewDecoder(strings.NewReader(string(b)))
	d.UseNumber()
	var out any
	_ = d.Decode(&out)
	return out
}

func leafPaths(v any, path []any, out *[][]any) {
	switch x := v.(type) {
	case map[string]any:
		keys := make([]string, 0, len(x))
		for k := range x {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			leafPaths(x[k], append(append([]any{}, path...), k), out)
		}
	case []any:
		for i, e := range x {
			leafPaths(e, append(append([]any{}, path...), i), out)
		}
	case nil:
	default:
		*out = append(*out, append([]any{}, path...))
	}
}

func getAt(v any, path []any) any {
	for _, p := range path {
		switch k := p.(type) {
		case string:
			v = v.(map[string]any)[k]
		case int:
			v = v.([]any)[k]
		}
	}
	return v
}

func setAt(root any, path []any, nv any) {
	parent := getAt(root, path[:len(path)-1])
	switch k := path[len(path)-1].(type) {
	case string:
		parent.(map[string]any)[k] = nv
	case int:
		parent.([]any)[k] = nv
	}
}

var numLike = regexp.MustCompile(`^-?[0-9]+(/[0-9]+)?$`)

func leafVariants(v any) []any {
	switch x := v.(type) {
	case string:
		if numLike.MatchString(x) {
			neg := "-" + x
			if strings.HasPrefix(x, "-") {
				neg = x[1:]
			}
			return []any{x + "1", neg}
		}
		return []any{x + " + 1", ""}
	case json.Number:
		if i, err := x.Int64(); err == nil {
			return []any{json.Number(strconv.FormatInt(i+1, 10)), json.Number(strconv.FormatInt(-i-1, 10))}
		}
		f, _ := x.Float64()
		return []any{json.Number(strconv.FormatFloat(f*2+1, 'g', -1, 64)), json.Number(strconv.FormatFloat(-f, 'g', -1, 64))}
	case bool:
		return []any{!x}
	}
	return nil
}

// TestNewRulesMutationSweep flips individual evidence leaves of every valid fixture and demands that the two
// independent verifiers never disagree (each mutant may legitimately stay valid or become invalid).
func TestNewRulesMutationSweep(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	type job struct {
		name string
		c    *kernel.Cert
	}
	var jobs []job
	for _, f := range fixtures() {
		valid := f.valid(t)
		var tree any
		d := json.NewDecoder(strings.NewReader(string(valid.Evidence)))
		d.UseNumber()
		if err := d.Decode(&tree); err != nil {
			t.Fatal(err)
		}
		var paths [][]any
		leafPaths(tree, nil, &paths)
		var muts []job
		for _, p := range paths {
			for vi, nv := range leafVariants(getAt(tree, p)) {
				cp := cloneJSON(tree)
				setAt(cp, p, nv)
				raw, err := json.Marshal(cp)
				if err != nil {
					t.Fatal(err)
				}
				m := f.valid(t)
				m.Evidence = raw
				muts = append(muts, job{fmt.Sprintf("%s-%v-%d", f.name, p, vi), mkCert(f.v2, m)})
			}
		}
		step := 1
		if len(muts) > 60 {
			step = (len(muts) + 59) / 60
		}
		for i := 0; i < len(muts); i += step {
			jobs = append(jobs, muts[i])
		}
	}
	var wg sync.WaitGroup
	sem := make(chan struct{}, 8)
	var mu sync.Mutex
	counts := map[string]int{}
	var failures []string
	for i, j := range jobs {
		wg.Add(1)
		sem <- struct{}{}
		go func(i int, j job) {
			defer wg.Done()
			defer func() { <-sem }()
			b, err := kernel.MarshalCert(j.c)
			if err != nil {
				mu.Lock()
				failures = append(failures, j.name+": marshal: "+err.Error())
				mu.Unlock()
				return
			}
			p := filepath.Join(dir, fmt.Sprintf("m%d.json", i))
			if err := os.WriteFile(p, b, 0o644); err != nil {
				mu.Lock()
				failures = append(failures, j.name+": write: "+err.Error())
				mu.Unlock()
				return
			}
			rep, err := CrossCheckCert(goVerify, pyScript, p)
			mu.Lock()
			defer mu.Unlock()
			counts[rep.Status]++
			if err != nil || rep.Disagreement || rep.Status == StatusError {
				failures = append(failures, fmt.Sprintf("%s: %s go=%d[%s] py=%d[%s]", j.name, rep.Status, rep.Go.Exit, rep.Go.Output, rep.Python.Exit, rep.Python.Output))
			}
		}(i, j)
	}
	wg.Wait()
	sort.Strings(failures)
	for _, f := range failures {
		t.Errorf("%s", f)
	}
	t.Logf("mutation sweep: %d mutants: %v", len(jobs), counts)
	if counts[StatusAgreedInvalid] == 0 || counts[StatusAgreedValid]+counts[StatusAgreedInvalid] < len(jobs)/2 {
		t.Fatalf("sweep is vacuous: %v", counts)
	}
}

func TestPythonChecksSmtUnsatOdeAndLoopInvariant(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	P, C := kernel.StatusProved, kernel.StatusCertified
	rup2 := []rup.Clause{{rup.Lit(0, false), rup.Lit(1, false)}, {rup.Lit(0, true)}, {rup.Lit(1, true)}}
	rup3 := []rup.Clause{{rup.Lit(0, false), rup.Lit(1, false), rup.Lit(2, false)}, {rup.Lit(0, true)}, {rup.Lit(1, true)}, {rup.Lit(2, true)}}

	// 1. SmtUnsat: valid (pure + Farkas LRA lemma) and tampered (bad RUP trace, bad Farkas multiplier)
	validSmt := ob(t, "smt-ok", P, kernel.RuleSmtUnsat, "UNSAT (x <= 0 && x >= 1)", kernel.SmtUnsatEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
		Atoms: []kernel.SmtAtom{
			{Var: 0, Kind: "lra", Expr: "x <= 0"},
			{Var: 1, Kind: "lra", Expr: "x >= 1"},
		},
		Lemmas: []kernel.TLemma{{
			Theory:  "farkas",
			Clause:  rup.Clause{rup.Lit(0, true), rup.Lit(1, true)},
			Vars:    []string{"x"},
			RowLits: []int32{rup.Lit(0, true), rup.Lit(1, true)},
			Farkas: &kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "-1"},
				Strict:  []bool{false, false},
				FarkasY: []string{"1", "1"},
			},
		}},
		Trace: []rup.Clause{{}},
	})
	badSmtTrace := ob(t, "smt-bad-trace", P, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
		NumVars: 1,
		Clauses: []rup.Clause{{rup.Lit(0, false)}},
		Atoms:   []kernel.SmtAtom{{Var: 0, Kind: "lra", Expr: "x <= 0"}},
		Trace:   []rup.Clause{{}}, // not RUP!
	})
	badSmtFarkas := ob(t, "smt-bad-farkas", P, kernel.RuleSmtUnsat, "UNSAT", kernel.SmtUnsatEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{rup.Lit(0, false)}, {rup.Lit(1, false)}},
		Atoms: []kernel.SmtAtom{
			{Var: 0, Kind: "lra", Expr: "x <= 0"},
			{Var: 1, Kind: "lra", Expr: "x >= 1"},
		},
		Lemmas: []kernel.TLemma{{
			Theory:  "farkas",
			Clause:  rup.Clause{rup.Lit(0, true), rup.Lit(1, true)},
			Vars:    []string{"x"},
			RowLits: []int32{rup.Lit(0, true), rup.Lit(1, true)},
			Farkas: &kernel.LinArithEvidence{
				A:       [][]string{{"1"}, {"-1"}},
				B:       []string{"0", "-1"},
				Strict:  []bool{false, false},
				FarkasY: []string{"1", "2"}, // tampered multiplier: y^T A = -1 != 0
			},
		}},
		Trace: []rup.Clause{{}},
	})

	// 2. OdeEnclosure: valid (y' = y) and tampered (shrunk y_out, shrunk y_hull, promoted PROVED)
	validOde := ob(t, "ode-ok", C, kernel.RuleOdeEnclosure, "y' = y", kernel.OdeEnclosureEvidence{
		Vars: []string{"y"}, RHS: []string{"y"},
		Steps: []kernel.OdeStepEvidence{{
			T0: [2]string{"0", "0"}, T1: [2]string{"1/4", "1/4"},
			YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "3/2"}}, YOut: [][2]string{{"1284/1000", "1285/1000"}}, Order: 4,
		}},
	})
	badOdeOut := ob(t, "ode-bad-out", C, kernel.RuleOdeEnclosure, "y' = y", kernel.OdeEnclosureEvidence{
		Vars: []string{"y"}, RHS: []string{"y"},
		Steps: []kernel.OdeStepEvidence{{
			T0: [2]string{"0", "0"}, T1: [2]string{"1/4", "1/4"},
			YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "3/2"}}, YOut: [][2]string{{"1", "11/10"}}, Order: 4, // tampered y_out!
		}},
	})
	badOdeHull := ob(t, "ode-bad-hull", C, kernel.RuleOdeEnclosure, "y' = y", kernel.OdeEnclosureEvidence{
		Vars: []string{"y"}, RHS: []string{"y"},
		Steps: []kernel.OdeStepEvidence{{
			T0: [2]string{"0", "0"}, T1: [2]string{"1/4", "1/4"},
			YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "11/10"}}, YOut: [][2]string{{"1284/1000", "1285/1000"}}, Order: 4, // fails Picard-Lindelof!
		}},
	})
	badOdeStatus := ob(t, "ode-bad-status", P, kernel.RuleOdeEnclosure, "y' = y", kernel.OdeEnclosureEvidence{
		Vars: []string{"y"}, RHS: []string{"y"},
		Steps: []kernel.OdeStepEvidence{{
			T0: [2]string{"0", "0"}, T1: [2]string{"1/4", "1/4"},
			YIn: [][2]string{{"1", "1"}}, YHull: [][2]string{{"1", "3/2"}}, YOut: [][2]string{{"1284/1000", "1285/1000"}}, Order: 4,
		}},
	})

	// 3. LoopInvariant: valid and tampered (unbound goal, promoted status, tampered sub-proof)
	bSub := ob(t, "base", P, kernel.RuleSatUnsatRup, "base: i == 0 => inv", kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: rup2, Trace: []rup.Clause{{}}})
	sSub := ob(t, "step", P, kernel.RuleSatUnsatRup, "step: inv && cond => inv_next", kernel.SatUnsatRupEvidence{NumVars: 3, Clauses: rup3, Trace: []rup.Clause{{}}})
	pSub := ob(t, "post", P, kernel.RuleSatUnsatRup, "post: inv && !cond => i == n", kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: rup2, Trace: []rup.Clause{{}}})
	validLoop := ob(t, "loop-ok", P, kernel.RuleLoopInvariant, "loop ok", kernel.LoopInvariantEvidence{
		Pre: "i == 0", Cond: "i < n", Trans: "i_next == i + 1", Inv: "0 <= i && i <= n", Post: "i == n",
		BaseID: "base", StepID: "step", PostID: "post",
	}, bSub, sSub, pSub)
	badLoopGoal := ob(t, "loop-bad-goal", P, kernel.RuleLoopInvariant, "loop bad", kernel.LoopInvariantEvidence{
		Pre: "i == 0", Cond: "i < n", Trans: "i_next == i + 1", Inv: "0 <= i && i <= n", Post: "i == n",
		BaseID: "base", StepID: "step", PostID: "post",
	}, ob(t, "base", P, kernel.RuleSatUnsatRup, "unrelated_goal", kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: rup2, Trace: []rup.Clause{{}}}), sSub, pSub)
	badLoopSub := ob(t, "loop-bad-sub", P, kernel.RuleLoopInvariant, "loop bad sub", kernel.LoopInvariantEvidence{
		Pre: "i == 0", Cond: "i < n", Trans: "i_next == i + 1", Inv: "0 <= i && i <= n", Post: "i == n",
		BaseID: "base", StepID: "step", PostID: "post",
	}, ob(t, "base", P, kernel.RuleSatUnsatRup, "base: i == 0 => inv", kernel.SatUnsatRupEvidence{NumVars: 2, Clauses: []rup.Clause{{rup.Lit(0, false)}}, Trace: []rup.Clause{{}}}), sSub, pSub)

	for _, tc := range []struct {
		name string
		ob   kernel.Obligation
		want string
	}{
		{"SmtUnsat-valid", validSmt, StatusAgreedValid},
		{"SmtUnsat-bad-trace", badSmtTrace, StatusAgreedInvalid},
		{"SmtUnsat-bad-farkas", badSmtFarkas, StatusAgreedInvalid},
		{"OdeEnclosure-valid", validOde, StatusAgreedValid},
		{"OdeEnclosure-bad-out", badOdeOut, StatusAgreedInvalid},
		{"OdeEnclosure-bad-hull", badOdeHull, StatusAgreedInvalid},
		{"OdeEnclosure-bad-status", badOdeStatus, StatusAgreedInvalid},
		{"LoopInvariant-valid", validLoop, StatusAgreedValid},
		{"LoopInvariant-bad-goal", badLoopGoal, StatusAgreedInvalid},
		{"LoopInvariant-bad-sub", badLoopSub, StatusAgreedInvalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cert := mkCert(true, tc.ob)
			rep, err := CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, tc.name+".json"), cert))
			mustAgree(t, rep, err, tc.want)
		})
	}
}
