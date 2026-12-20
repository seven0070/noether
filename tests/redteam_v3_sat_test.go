package tests

import (
	"context"
	"fmt"
	"math/rand"
	"slices"
	"testing"
	"time"

	"noether/internal/drat"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

// bruteForceOracle evaluates every truth assignment on [0, numVars) and returns
// (true, model) if satisfiable or (false, nil) if unsatisfiable.
func bruteForceOracle(f sat.CNF) (bool, []bool) {
	if f.NumVars == 0 {
		for _, c := range f.Clauses {
			if len(c) == 0 {
				return false, nil
			}
		}
		return true, []bool{}
	}
	if f.NumVars > 16 {
		panic(fmt.Sprintf("bruteForceOracle: numVars=%d too large", f.NumVars))
	}
	total := uint32(1) << uint(f.NumVars)
	model := make([]bool, f.NumVars)
	for mask := uint32(0); mask < total; mask++ {
		for v := 0; v < f.NumVars; v++ {
			model[v] = ((mask >> uint(v)) & 1) == 1
		}
		allSat := true
		for _, c := range f.Clauses {
			clSat := false
			for _, lit := range c {
				val := model[rup.LitVar(lit)]
				if rup.LitNeg(lit) {
					val = !val
				}
				if val {
					clSat = true
					break
				}
			}
			if !clSat {
				allSat = false
				break
			}
		}
		if allSat {
			return true, model
		}
	}
	return false, nil
}

func toDRATClauses(cs []rup.Clause) [][]int32 {
	out := make([][]int32, len(cs))
	for i, c := range cs {
		out[i] = slices.Clone(c)
	}
	return out
}

func verifySATResult(t *testing.T, label string, f sat.CNF, res sat.Result) {
	t.Helper()
	if err := rup.VerifyModel(f.NumVars, f.Clauses, res.Model); err != nil {
		t.Fatalf("%s: SAT model failed rup.VerifyModel: %v", label, err)
	}
	if err := drat.VerifyModel(f.NumVars, toDRATClauses(f.Clauses), res.Model); err != nil {
		t.Fatalf("%s: SAT model failed drat.VerifyModel: %v", label, err)
	}
}

func verifyUNSATResult(t *testing.T, label string, f sat.CNF, res sat.Result, checkRUP, checkDRAT bool) {
	t.Helper()
	if checkRUP {
		if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
			t.Fatalf("%s: UNSAT trace failed rup.VerifyUNSAT: %v (trace_len=%d)", label, err, len(res.RUPTrace))
		}
	}
	if checkDRAT {
		vres, err := drat.Verify(f.NumVars, toDRATClauses(f.Clauses), res.DRATTrace, drat.Options{
			MaxPropSteps: 200_000_000,
			Deadline:     time.Now().Add(30 * time.Second),
		})
		if err != nil || !vres.Valid {
			t.Fatalf("%s: UNSAT trace failed drat.Verify: valid=%v err=%v (steps=%d)", label, vres.Valid, err, len(res.DRATTrace))
		}
	}
}

func cloneCNF(f sat.CNF) sat.CNF {
	cs := make([]rup.Clause, len(f.Clauses))
	for i, c := range f.Clauses {
		cs[i] = slices.Clone(c)
	}
	return sat.CNF{NumVars: f.NumVars, Clauses: cs}
}

func cnfEqual(a, b sat.CNF) bool {
	if a.NumVars != b.NumVars || len(a.Clauses) != len(b.Clauses) {
		return false
	}
	for i := range a.Clauses {
		if !slices.Equal(a.Clauses[i], b.Clauses[i]) {
			return false
		}
	}
	return true
}

func randCNF(rng *rand.Rand, numVars, numClauses, minWidth, maxWidth int, allowDupTaut bool) sat.CNF {
	clauses := make([]rup.Clause, 0, numClauses)
	for i := 0; i < numClauses; i++ {
		k := minWidth
		if maxWidth > minWidth {
			k += rng.Intn(maxWidth - minWidth + 1)
		}
		if !allowDupTaut && k > numVars {
			k = numVars
		}
		cl := make(rup.Clause, 0, k)
		used := make(map[int]bool, k)
		for len(cl) < k {
			v := rng.Intn(numVars)
			if !allowDupTaut && used[v] {
				continue
			}
			used[v] = true
			cl = append(cl, rup.Lit(v, rng.Intn(2) == 1))
		}
		clauses = append(clauses, cl)
	}
	return sat.CNF{NumVars: numVars, Clauses: clauses}
}

func runAllConfigsAgainstOracle(t *testing.T, name string, f sat.CNF) {
	t.Helper()
	wantSAT, _ := bruteForceOracle(f)
	want := "UNSAT"
	if wantSAT {
		want = "SAT"
	}

	origSnap := cloneCNF(f)

	// 1. Standard CDCL configurations.
	cdclConfigs := []struct {
		label string
		opts  sat.SolveOptions
	}{
		{"v2", sat.SolveOptions{Mode: "v2", EmitProof: true, EmitDRAT: true}},
		{"v3-glucose", sat.SolveOptions{Mode: "v3", Restart: "glucose", EmitProof: true, EmitDRAT: true}},
		{"v3-luby", sat.SolveOptions{Mode: "v3", Restart: "luby", EmitProof: true, EmitDRAT: true}},
	}
	for _, cfg := range cdclConfigs {
		label := fmt.Sprintf("%s/%s", name, cfg.label)
		res := sat.SolveWithOptions(f, nil, cfg.opts)
		if res.Status != want {
			t.Fatalf("%s: status=%s, want=%s (nv=%d nc=%d)", label, res.Status, want, f.NumVars, len(f.Clauses))
		}
		if wantSAT {
			verifySATResult(t, label, f, res)
		} else {
			verifyUNSATResult(t, label, f, res, true, true)
		}
		if !cnfEqual(f, origSnap) {
			t.Fatalf("%s: solver mutated caller CNF", label)
		}
	}

	// 2. Parallel Cube-and-Conquer configurations.
	for _, depth := range []int{1, 2, 3} {
		for _, workers := range []int{1, 2, 4} {
			label := fmt.Sprintf("%s/cnc-d%d-w%d", name, depth, workers)
			res := sat.SolveParallelCnC(f, sat.CnCOptions{
				Depth:     depth,
				Workers:   workers,
				ProofMode: sat.ProofModeRaw,
				Solve: sat.SolveOptions{
					Mode:      "v3",
					Restart:   "glucose",
					EmitProof: true,
					EmitDRAT:  true,
				},
			})
			if res.Status != want {
				t.Fatalf("%s: status=%s, want=%s (nv=%d nc=%d)", label, res.Status, want, f.NumVars, len(f.Clauses))
			}
			if wantSAT {
				verifySATResult(t, label, f, res)
			} else {
				verifyUNSATResult(t, label, f, res, true, true)
			}
			if !cnfEqual(f, origSnap) {
				t.Fatalf("%s: CnC mutated caller CNF", label)
			}
		}
	}
}

func TestRedTeamV3SAT_DifferentialFuzz(t *testing.T) {
	rng := rand.New(rand.NewSource(20261220))

	satCount := 0
	unsatCount := 0

	// 150 seeded random formulas: 3-SAT, 2-SAT, and mixed-width (with dup/taut literals).
	for i := 0; i < 150; i++ {
		var f sat.CNF
		var kind string
		switch {
		case i < 90:
			// Random 3-SAT around and across the phase transition (ratio ~2.5 to ~6.0).
			nv := 3 + rng.Intn(10) // [3, 12]
			ratios := []float64{2.5, 3.8, 4.26, 4.8, 6.0}
			r := ratios[i%len(ratios)]
			nc := int(float64(nv)*r + 0.5)
			if nc < 1 {
				nc = 1
			}
			f = randCNF(rng, nv, nc, 3, 3, i%5 == 0)
			kind = fmt.Sprintf("3sat_nv%d_nc%d", nv, nc)
		case i < 130:
			// Random 2-SAT around and across the phase transition (ratio ~0.8 to ~2.5).
			nv := 3 + rng.Intn(10) // [3, 12]
			ratios := []float64{0.8, 1.0, 1.5, 2.5}
			r := ratios[i%len(ratios)]
			nc := int(float64(nv)*r + 0.5)
			if nc < 1 {
				nc = 1
			}
			f = randCNF(rng, nv, nc, 2, 2, i%4 == 0)
			kind = fmt.Sprintf("2sat_nv%d_nc%d", nv, nc)
		default:
			// Mixed-width 1..5 with duplicate/tautological literals.
			nv := 3 + rng.Intn(8) // [3, 10]
			nc := nv + rng.Intn(nv*3+1)
			f = randCNF(rng, nv, nc, 1, 5, true)
			kind = fmt.Sprintf("mixed_nv%d_nc%d", nv, nc)
		}

		wantSAT, _ := bruteForceOracle(f)
		if wantSAT {
			satCount++
		} else {
			unsatCount++
		}
		runAllConfigsAgainstOracle(t, fmt.Sprintf("fuzz_%03d_%s", i, kind), f)
	}

	t.Logf("Differential fuzz passed: 150 formulas (SAT=%d, UNSAT=%d) x 12 configs = %d runs",
		satCount, unsatCount, 150*12)
}

func TestRedTeamV3SAT_DegenerateFormulas(t *testing.T) {
	v0p, v0n := rup.Lit(0, false), rup.Lit(0, true)
	v1p, v1n := rup.Lit(1, false), rup.Lit(1, true)
	v2p, v2n := rup.Lit(2, false), rup.Lit(2, true)
	v3p, v3n := rup.Lit(3, false), rup.Lit(3, true)

	cases := []struct {
		name string
		f    sat.CNF
	}{
		{"empty_0vars", sat.CNF{NumVars: 0, Clauses: nil}},
		{"empty_clause_0vars", sat.CNF{NumVars: 0, Clauses: []rup.Clause{{}}}},
		{"no_clauses_5vars", sat.CNF{NumVars: 5, Clauses: nil}},
		{"empty_clause_3vars", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{}}}},
		{"single_unit_pos", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v0p}}}},
		{"single_unit_neg", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v2n}}}},
		{"contra_units", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v1p}, {v1n}}}},
		{"only_tautology", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v0p, v0n}, {v1p, v2p, v1n}}}},
		{"dup_literals_sat", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v0p, v0p, v0p}, {v1n, v1n, v2p}}}},
		{"dup_literals_unsat", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v0p, v0p}, {v0n, v0n}}}},
		{"dup_clauses_unsat", sat.CNF{NumVars: 3, Clauses: []rup.Clause{{v0p, v1p}, {v0p, v1p}, {v0n}, {v0n}, {v1n}, {v1n}}}},
		{"taut_plus_empty", sat.CNF{NumVars: 4, Clauses: []rup.Clause{{v0p, v0n}, {v1p, v2p}, {}, {v3p, v3n}}}},
		{"chain_unit_sat", sat.CNF{NumVars: 4, Clauses: []rup.Clause{{v0p}, {v0n, v1p}, {v1n, v2p}, {v2n, v3p}}}},
		{"chain_unit_unsat", sat.CNF{NumVars: 4, Clauses: []rup.Clause{{v0p}, {v0n, v1p}, {v1n, v2p}, {v2n, v3p}, {v3n}}}},
		{"xor_unsat_2vars", sat.CNF{NumVars: 2, Clauses: []rup.Clause{{v0p, v1p}, {v0n, v1n}, {v0p, v1n}, {v0n, v1p}}}},
		{"wide_clause_sat", sat.CNF{NumVars: 10, Clauses: []rup.Clause{
			{rup.Lit(0, false), rup.Lit(1, false), rup.Lit(2, false), rup.Lit(3, false), rup.Lit(4, false),
				rup.Lit(5, false), rup.Lit(6, false), rup.Lit(7, false), rup.Lit(8, false), rup.Lit(9, false)},
			{rup.Lit(0, true)}, {rup.Lit(1, true)}, {rup.Lit(2, true)}, {rup.Lit(3, true)}, {rup.Lit(4, true)},
			{rup.Lit(5, true)}, {rup.Lit(6, true)}, {rup.Lit(7, true)}, {rup.Lit(8, true)},
		}}},
		{"wide_clause_unsat", sat.CNF{NumVars: 10, Clauses: []rup.Clause{
			{rup.Lit(0, false), rup.Lit(1, false), rup.Lit(2, false), rup.Lit(3, false), rup.Lit(4, false),
				rup.Lit(5, false), rup.Lit(6, false), rup.Lit(7, false), rup.Lit(8, false), rup.Lit(9, false)},
			{rup.Lit(0, true)}, {rup.Lit(1, true)}, {rup.Lit(2, true)}, {rup.Lit(3, true)}, {rup.Lit(4, true)},
			{rup.Lit(5, true)}, {rup.Lit(6, true)}, {rup.Lit(7, true)}, {rup.Lit(8, true)}, {rup.Lit(9, true)},
		}}},
		{"dup_and_taut_combo", sat.CNF{NumVars: 4, Clauses: []rup.Clause{
			{v0p, v1p, v1n}, // tautology
			{v0p, v0p, v2p}, // dup lit
			{v0n, v2p},
			{v2n, v3p},
			{v2n, v3n},
			{v0p, v2p}, // duplicate of normalized {v0p, v2p}
		}}},
	}

	for _, tc := range cases {
		runAllConfigsAgainstOracle(t, "degen_"+tc.name, tc.f)
	}
	t.Logf("Degenerate formula suite passed: %d formulas x 12 configs = %d runs", len(cases), len(cases)*12)
}

func TestRedTeamV3SAT_CnCEdgeCasesAndBudgets(t *testing.T) {
	// 1. Cube depth > numVars (and depth > maxCnCDepth=16) on both SAT and UNSAT.
	fUnsat := sat.CNF{NumVars: 3, Clauses: []rup.Clause{
		{rup.Lit(0, false), rup.Lit(1, false)},
		{rup.Lit(0, false), rup.Lit(1, true)},
		{rup.Lit(0, true), rup.Lit(2, false)},
		{rup.Lit(0, true), rup.Lit(2, true)},
	}}
	fSat := sat.CNF{NumVars: 3, Clauses: []rup.Clause{
		{rup.Lit(0, false), rup.Lit(1, false)},
		{rup.Lit(1, true), rup.Lit(2, false)},
	}}
	for _, depth := range []int{-1, 0, 3, 5, 16, 25} {
		for _, workers := range []int{-1, 0, 1, 2, 4, 8, 64} {
			resU := sat.SolveParallelCnC(fUnsat, sat.CnCOptions{
				Depth:     depth,
				Workers:   workers,
				ProofMode: sat.ProofModeRaw,
				Solve:     sat.SolveOptions{Mode: "v3", EmitProof: true, EmitDRAT: true},
			})
			if resU.Status != "UNSAT" {
				t.Fatalf("CnC UNSAT d=%d w=%d: got %s", depth, workers, resU.Status)
			}
			verifyUNSATResult(t, fmt.Sprintf("edge_unsat_d%d_w%d", depth, workers), fUnsat, resU, true, true)

			resS := sat.SolveParallelCnC(fSat, sat.CnCOptions{
				Depth:     depth,
				Workers:   workers,
				ProofMode: sat.ProofModeRaw,
				Solve:     sat.SolveOptions{Mode: "v3", EmitProof: true, EmitDRAT: true},
			})
			if resS.Status != "SAT" {
				t.Fatalf("CnC SAT d=%d w=%d: got %s", depth, workers, resS.Status)
			}
			verifySATResult(t, fmt.Sprintf("edge_sat_d%d_w%d", depth, workers), fSat, resS)
		}
	}

	// 2. Invalid inputs must return UNKNOWN honestly, never panic or lie.
	badInputs := []struct {
		name string
		f    sat.CNF
		opts sat.CnCOptions
	}{
		{"invalid_mode", fUnsat, sat.CnCOptions{ProofMode: "bogus"}},
		{"neg_numvars", sat.CNF{NumVars: -1}, sat.CnCOptions{}},
		{"oob_lit", sat.CNF{NumVars: 2, Clauses: []rup.Clause{{rup.Lit(5, false)}}}, sat.CnCOptions{}},
		{"neg_lit", sat.CNF{NumVars: 2, Clauses: []rup.Clause{{-1}}}, sat.CnCOptions{}},
		{"oob_sym_lit", fUnsat, sat.CnCOptions{
			ProofMode:  sat.ProofModeSymBrokenRAT,
			SymClauses: []rup.Clause{{rup.Lit(99, false)}},
		}},
	}
	for _, tc := range badInputs {
		res := sat.SolveParallelCnC(tc.f, tc.opts)
		if res.Status != "UNKNOWN" {
			t.Fatalf("bad input %s: got %s, want UNKNOWN", tc.name, res.Status)
		}
	}

	// 3. Pre-canceled context must return UNKNOWN immediately for v2, v3, and CnC.
	canceledCtx, cancel := context.WithCancel(context.Background())
	cancel()
	phpHard := sat.PHP(8, 7)
	for _, mode := range []string{"v2", "v3"} {
		res := sat.SolveWithOptions(phpHard, nil, sat.SolveOptions{
			Mode:      mode,
			EmitProof: true,
			EmitDRAT:  true,
			Ctx:       canceledCtx,
		})
		if res.Status != "UNKNOWN" {
			t.Fatalf("canceled %s: got %s, want UNKNOWN", mode, res.Status)
		}
	}
	resCnCCancel := sat.SolveParallelCnC(phpHard, sat.CnCOptions{
		Depth:   3,
		Workers: 4,
		Ctx:     canceledCtx,
		Solve:   sat.SolveOptions{Mode: "v3", EmitProof: true, EmitDRAT: true},
	})
	if resCnCCancel.Status != "UNKNOWN" {
		t.Fatalf("canceled CnC: got %s, want UNKNOWN", resCnCCancel.Status)
	}

	// 4. Tight timeout / conflict / decision budgets on PHP(8,7) must return UNKNOWN honestly.
	for _, budget := range []int64{1, 5, 25} {
		for _, mode := range []string{"v2", "v3"} {
			rC := sat.SolveWithOptions(phpHard, nil, sat.SolveOptions{Mode: mode, MaxConflicts: budget})
			if rC.Status != "UNKNOWN" {
				t.Fatalf("%s MaxConflicts=%d on PHP(8,7): got %s, want UNKNOWN", mode, budget, rC.Status)
			}
			rD := sat.SolveWithOptions(phpHard, nil, sat.SolveOptions{Mode: mode, MaxDecisions: budget})
			if rD.Status != "UNKNOWN" {
				t.Fatalf("%s MaxDecisions=%d on PHP(8,7): got %s, want UNKNOWN", mode, budget, rD.Status)
			}
		}
		rCnC := sat.SolveParallelCnC(phpHard, sat.CnCOptions{
			Depth:   2,
			Workers: 4,
			Solve:   sat.SolveOptions{Mode: "v3", MaxConflicts: budget},
		})
		if rCnC.Status != "UNKNOWN" {
			t.Fatalf("CnC MaxConflicts=%d on PHP(8,7): got %s, want UNKNOWN", budget, rCnC.Status)
		}
	}

	// Active deadline cancellation mid-solve.
	shortCtx, shortCancel := context.WithTimeout(context.Background(), 10*time.Millisecond)
	defer shortCancel()
	rTimeout := sat.SolveParallelCnC(sat.PHP(10, 9), sat.CnCOptions{
		Depth:   3,
		Workers: 4,
		Ctx:     shortCtx,
		Solve:   sat.SolveOptions{Mode: "v3", EmitProof: true},
	})
	if rTimeout.Status != "UNKNOWN" {
		t.Fatalf("timeout CnC on PHP(10,9): got %s, want UNKNOWN", rTimeout.Status)
	}

	// 5. SymBrokenRAT CnC:
	// (a) Verify a genuine single-step RAT clause passes drat.Verify (and fails pure RUP).
	base := sat.PHP(4, 3)
	v12, v13 := base.NumVars, base.NumVars+1
	fRAT := sat.CNF{
		NumVars: base.NumVars + 2,
		Clauses: append(slices.Clone(base.Clauses),
			rup.Clause{rup.Lit(v12, true), rup.Lit(v13, false)},
			rup.Clause{rup.Lit(v12, false), rup.Lit(v13, false)},
		),
	}
	symRAT := []rup.Clause{{rup.Lit(v12, false)}}
	resSym := sat.SolveParallelCnC(fRAT, sat.CnCOptions{
		Depth:      2,
		Workers:    4,
		ProofMode:  sat.ProofModeSymBrokenRAT,
		SymClauses: symRAT,
		Solve:      sat.SolveOptions{Mode: "v3", EmitDRAT: true},
	})
	if resSym.Status != "UNSAT" {
		t.Fatalf("CnC SymBrokenRAT PHP+RAT: got %s, want UNSAT", resSym.Status)
	}
	if len(resSym.RUPTrace) != 0 {
		t.Fatalf("CnC SymBrokenRAT must leave RUPTrace empty, got %d clauses", len(resSym.RUPTrace))
	}
	verifyUNSATResult(t, "cnc_sym_php_rat", fRAT, resSym, false, true)

	// (b) Confirm SchurSymClauses ([v_{1,0}]) is NOT single-step RAT and drat.Verify rejects it.
	schur14 := sat.SchurCNF(14, 3, false, false)
	resSchurSym := sat.SolveParallelCnC(schur14, sat.CnCOptions{
		Depth:      2,
		Workers:    2,
		ProofMode:  sat.ProofModeSymBrokenRAT,
		SymClauses: sat.SchurSymClauses(14, 3),
		Solve:      sat.SolveOptions{Mode: "v3", EmitDRAT: true},
	})
	if resSchurSym.Status != "UNSAT" {
		t.Fatalf("CnC SymBrokenRAT Schur(14,3): got %s, want UNSAT", resSchurSym.Status)
	}
	if vr, err := drat.Verify(schur14.NumVars, toDRATClauses(schur14.Clauses), resSchurSym.DRATTrace, drat.Options{}); err == nil && vr.Valid {
		t.Fatalf("expected non-RAT SchurSymClauses unit clause to be rejected by drat.Verify")
	}

	// 6. SymBrokenRAT fast-path when symClauses contains empty clause.
	resSymEmpty := sat.SolveParallelCnC(fSat, sat.CnCOptions{
		Depth:      2,
		Workers:    2,
		ProofMode:  sat.ProofModeSymBrokenRAT,
		SymClauses: []rup.Clause{{}},
		Solve:      sat.SolveOptions{Mode: "v3", EmitDRAT: true},
	})
	if resSymEmpty.Status != "UNSAT" {
		t.Fatalf("CnC SymBrokenRAT empty sym clause: got %s, want UNSAT", resSymEmpty.Status)
	}
	// Note: an empty sym clause is NOT RAT-valid on a SAT formula, so drat.Verify must reject it!
	vresEmpty, errEmpty := drat.Verify(fSat.NumVars, toDRATClauses(fSat.Clauses), resSymEmpty.DRATTrace, drat.Options{})
	if errEmpty == nil && vresEmpty.Valid {
		t.Fatalf("SECURITY BUG: drat.Verify accepted bogus empty sym clause on SAT formula!")
	}
}

func TestRedTeamV3SAT_HardReduceDBAndDRAT(t *testing.T) {
	// PHP(7,6), Schur(14,3), and WS(3) n=24 (which triggers >2000 conflicts -> reduceDB + DRAT deletes!).
	formulas := []struct {
		name string
		f    sat.CNF
	}{
		{"php_7_6", sat.PHP(7, 6)},
		{"schur_14_3", sat.SchurCNF(14, 3, false, false)},
		{"ws_3_24", sat.SchurCNF(24, 3, true, false)},
	}
	for _, tc := range formulas {
		for _, restart := range []string{"glucose", "luby"} {
			label := fmt.Sprintf("hard_%s_v3_%s", tc.name, restart)
			res := sat.SolveWithOptions(tc.f, nil, sat.SolveOptions{
				Mode:      "v3",
				Restart:   restart,
				EmitProof: true,
				EmitDRAT:  true,
			})
			if res.Status != "UNSAT" {
				t.Fatalf("%s: got %s, want UNSAT", label, res.Status)
			}
			verifyUNSATResult(t, label, tc.f, res, true, true)
			if tc.name == "ws_3_24" && res.DeletedClauses == 0 {
				t.Fatalf("%s: expected reduceDB to delete clauses (DeletedClauses > 0), got 0", label)
			}
			t.Logf("%s: conflicts=%d restarts=%d learned=%d deleted=%d glue=%d rup=%d drat=%d",
				label, res.Conflicts, res.Restarts, res.LearnedClauses, res.DeletedClauses,
				res.GlueClauses, len(res.RUPTrace), len(res.DRATTrace))
		}
	}

	// Parallel CnC on PHP(6,5) and Schur(14,3) across workers=1,2,4,8.
	for _, tc := range []struct {
		name string
		f    sat.CNF
	}{
		{"php_6_5", sat.PHP(6, 5)},
		{"schur_14_3", sat.SchurCNF(14, 3, false, false)},
	} {
		for _, workers := range []int{1, 2, 4, 8} {
			label := fmt.Sprintf("hard_cnc_%s_w%d", tc.name, workers)
			res := sat.SolveParallelCnC(tc.f, sat.CnCOptions{
				Depth:     3,
				Workers:   workers,
				ProofMode: sat.ProofModeRaw,
				Solve:     sat.SolveOptions{Mode: "v3", Restart: "glucose", EmitProof: true, EmitDRAT: true},
			})
			if res.Status != "UNSAT" {
				t.Fatalf("%s: got %s, want UNSAT", label, res.Status)
			}
			verifyUNSATResult(t, label, tc.f, res, true, true)
		}
	}
}
