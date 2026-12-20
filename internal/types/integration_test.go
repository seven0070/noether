package types

import (
	"os"
	"path/filepath"
	"testing"

	"math/big"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/parser"
)

func TestKernelVerificationOfDischargedVCs(t *testing.T) {
	// 1. Tier A: Linear arithmetic Farkas proof verified by real kernel.VerifyObligation!
	vcLRA := VC{
		ID:          "k_lra",
		Kind:        VCTheorem,
		Assumptions: []PropExpr{&PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(5, 1)}}},
		Goal:        &PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(2, 1)}},
		Strict:      true,
	}
	rLRA := DischargeVC(vcLRA)
	if !rLRA.Discharged {
		t.Fatalf("expected Tier A PROVED, got %+v", rLRA.Obligation)
	}
	if err := kernel.VerifyObligation(&rLRA.Obligation); err != nil {
		t.Fatalf("kernel rejected Tier A Farkas obligation: %v\nevidence: %s", err, string(rLRA.Obligation.Evidence))
	}

	// 2. Tier A strict Farkas proof verified by real kernel.VerifyObligation!
	vcStrict := VC{
		ID:          "k_lra_strict",
		Kind:        VCTheorem,
		Assumptions: []PropExpr{&PropCmp{Op: ">", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(0, 1)}}},
		Goal:        &PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(0, 1)}},
		Strict:      true,
	}
	rStrict := DischargeVC(vcStrict)
	if !rStrict.Discharged {
		t.Fatalf("expected strict Tier A PROVED, got %+v", rStrict.Obligation)
	}
	if err := kernel.VerifyObligation(&rStrict.Obligation); err != nil {
		t.Fatalf("kernel rejected strict Tier A Farkas obligation: %v\nevidence: %s", err, string(rStrict.Obligation.Evidence))
	}

	// 3. Tier A refuted linear theorem verified by real kernel.VerifyObligation!
	vcBad := VC{
		ID:     "k_lra_bad",
		Kind:   VCTheorem,
		Goal:   &PropCmp{Op: ">=", LHS: &ArithVar{"x"}, RHS: &ArithConst{big.NewRat(0, 1)}},
		Strict: true,
	}
	rBad := DischargeVC(vcBad)
	if !rBad.Refuted {
		t.Fatalf("expected REFUTED, got %+v", rBad.Obligation)
	}
	if err := kernel.VerifyObligation(&rBad.Obligation); err != nil {
		t.Fatalf("kernel rejected Tier A counterexample obligation: %v\nevidence: %s", err, string(rBad.Obligation.Evidence))
	}

	// 4. Tier B: Propositional tautology (p && (p => q)) => q verified via real CDCL + RUP + kernel!
	vcProp := VC{
		ID:   "k_sat_taut",
		Kind: VCTheorem,
		Goal: &PropImplies{
			A: &PropAnd{A: &PropVar{"p"}, B: &PropImplies{A: &PropVar{"p"}, B: &PropVar{"q"}}},
			B: &PropVar{"q"},
		},
		Strict: true,
	}
	rProp := DischargeVC(vcProp)
	if !rProp.Discharged || rProp.Obligation.Rule != kernel.RuleSatUnsatRup {
		t.Fatalf("expected Tier B SatUnsatRup PROVED, got %+v", rProp.Obligation)
	}
	if err := kernel.VerifyObligation(&rProp.Obligation); err != nil {
		t.Fatalf("kernel rejected Tier B RUP obligation: %v", err)
	}

	// 5. Tier B: Propositional non-tautology p => q refuted via real CDCL model + kernel!
	vcPropBad := VC{
		ID:     "k_sat_bad",
		Kind:   VCTheorem,
		Goal:   &PropImplies{A: &PropVar{"p"}, B: &PropVar{"q"}},
		Strict: true,
	}
	rPropBad := DischargeVC(vcPropBad)
	if !rPropBad.Refuted || rPropBad.Obligation.Rule != kernel.RuleSatModel {
		t.Fatalf("expected Tier B SatModel REFUTED, got %+v", rPropBad.Obligation)
	}
	if err := kernel.VerifyObligation(&rPropBad.Obligation); err != nil {
		t.Fatalf("kernel rejected Tier B SatModel obligation: %v", err)
	}

	// 6. Tier C: PolyEq (x + y)^2 == x^2 + 2*x*y + y^2 verified by real kernel.VerifyObligation!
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
	vcPoly := VC{ID: "k_poly", Kind: VCTheorem, Goal: &PropCmp{Op: "==", LHS: lhs, RHS: rhs}, Strict: true}
	rPoly := DischargeVC(vcPoly)
	if !rPoly.Discharged || rPoly.Obligation.Rule != kernel.RulePolyEq {
		t.Fatalf("expected Tier C PolyEq PROVED, got %+v", rPoly.Obligation)
	}
	if err := kernel.VerifyObligation(&rPoly.Obligation); err != nil {
		t.Fatalf("kernel rejected Tier C PolyEq obligation: %v\nevidence: %s", err, string(rPoly.Obligation.Evidence))
	}
}

func TestAllExamplesAndPassFixturesTypecheck(t *testing.T) {
	globs := []string{
		filepath.Join("..", "..", "examples", "*.noe"),
		filepath.Join("..", "..", "testdata", "pass", "*.noe"),
	}
	var files []string
	for _, g := range globs {
		matches, err := filepath.Glob(g)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, matches...)
	}
	if len(files) == 0 {
		t.Skip("no example/pass files found")
	}
	for _, path := range files {
		t.Run(filepath.Base(path), func(t *testing.T) {
			data, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			src := string(data)
			file, parseBag := parser.Parse(path, src)
			if parseBag.HasErrors() {
				t.Fatalf("parse errors in %s:\n%s", path, parseBag.Render(map[string]string{path: src}))
			}
			g := &loader.Graph{
				Entry:   path,
				Order:   []string{path},
				Modules: map[string]*loader.Module{path: {Path: path, File: file, Source: src}},
				Sources: map[string]string{path: src},
			}
			_, bag := CheckProgram(g, Options{})
			if bag.HasErrors() {
				t.Errorf("unexpected type errors in %s:\n%s", path, bag.Render(map[string]string{path: src}))
			}
		})
	}
}

func TestFailFixturesDiagnosed(t *testing.T) {
	cases := []struct {
		file string
		want string
	}{
		{"01_unit_mismatch_kepler.noe", "E_DIM_MISMATCH"},
		{"02_transcendental_unit.noe", "E_DIM_NOT_DIMENSIONLESS"},
		{"03_silent_float_to_rat.noe", "E_PROMO_UNCERTIFIED"},
		{"03b_interval_bool_coerce.noe", "E_INTERVAL_COERCE"},
		{"04_refinement_unsound.noe", "E_VC_REFUTED"},
	}
	for _, tc := range cases {
		t.Run(tc.file, func(t *testing.T) {
			path := filepath.Join("..", "..", "testdata", "fail", tc.file)
			data, err := os.ReadFile(path)
			if err != nil {
				t.Fatal(err)
			}
			src := string(data)
			file, parseBag := parser.Parse(path, src)
			if parseBag.HasErrors() {
				t.Fatalf("parse errors in %s:\n%s", path, parseBag.Render(map[string]string{path: src}))
			}
			g := &loader.Graph{
				Entry:   path,
				Order:   []string{path},
				Modules: map[string]*loader.Module{path: {Path: path, File: file, Source: src}},
				Sources: map[string]string{path: src},
			}
			_, bag := CheckProgram(g, Options{Strict: true})
			d, ok := hasDiagCode(bag, tc.want)
			if !ok {
				t.Fatalf("expected diagnostic %s in %s, got:\n%s", tc.want, tc.file, bag.Render(map[string]string{path: src}))
			}
			if tc.file == "01_unit_mismatch_kepler.noe" && d.DimDiff["M"] != "+1" {
				t.Fatalf("expected dim_diff M: +1, got %v", d.DimDiff)
			}
		})
	}
}
