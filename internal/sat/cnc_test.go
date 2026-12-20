package sat

import (
	"context"
	"fmt"
	"slices"
	"testing"
	"time"

	"noether/internal/drat"
	"noether/internal/sat/rup"
)

func clausesToRaw(cs []rup.Clause) [][]int32 {
	out := make([][]int32, len(cs))
	for i, c := range cs {
		out[i] = slices.Clone(c)
	}
	return out
}

func verifyBothRUPAndDRAT(t *testing.T, label string, f CNF, res Result) {
	t.Helper()
	if res.Status != "UNSAT" {
		t.Fatalf("%s: expected UNSAT, got %s (cubes=%d/%d)", label, res.Status, res.CubesSolved, res.CubesTotal)
	}
	if res.ProofMode != ProofModeRaw {
		t.Fatalf("%s: expected ProofMode=%q, got %q", label, ProofModeRaw, res.ProofMode)
	}
	if res.CubesTotal < 1 || res.CubesSolved != res.CubesTotal {
		t.Fatalf("%s: unexpected cube counts solved=%d total=%d", label, res.CubesSolved, res.CubesTotal)
	}
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("%s: rup.VerifyUNSAT failed: %v", label, err)
	}
	dr, err := drat.Verify(f.NumVars, clausesToRaw(f.Clauses), res.DRATTrace, drat.Options{})
	if err != nil {
		t.Fatalf("%s: drat.Verify failed: %v", label, err)
	}
	if !dr.Valid {
		t.Fatalf("%s: drat.Verify returned Valid=false", label)
	}
}

func TestCnCUNSATMatrix(t *testing.T) {
	r33k6, _ := RamseyCNF(6, 3, 3)
	cases := []struct {
		name   string
		f      CNF
		depths []int
	}{
		{"PHP43", phpCNF(4, 3), []int{0, 1, 2, 3}},
		{"PHP54", phpCNF(5, 4), []int{1, 2, 3}},
		{"R33_K6", r33k6, []int{1, 2, 3}},
	}
	workersList := []int{1, 2, 4}

	for _, tc := range cases {
		for _, depth := range tc.depths {
			for _, workers := range workersList {
				name := fmt.Sprintf("%s_d%d_w%d", tc.name, depth, workers)
				t.Run(name, func(t *testing.T) {
					res := SolveParallelCnC(tc.f, CnCOptions{
						Depth:     depth,
						Workers:   workers,
						ProofMode: ProofModeRaw,
						Solve: SolveOptions{
							Mode:      "v3",
							EmitProof: true,
							EmitDRAT:  true,
						},
					})
					verifyBothRUPAndDRAT(t, name, tc.f, res)
					if depth == 0 && res.CubesTotal != 1 {
						t.Fatalf("%s: expected 1 cube for depth=0, got %d", name, res.CubesTotal)
					}
					if res.CubesTotal > (1 << depth) {
						t.Fatalf("%s: cubes=%d exceeds 2^%d", name, res.CubesTotal, depth)
					}
				})
			}
		}
	}
}

func TestCnCRamseyR34K9Raw(t *testing.T) {
	f9, _ := RamseyCNF(9, 3, 4)

	for _, depth := range []int{1, 2, 3} {
		for _, workers := range []int{1, 2, 4} {
			name := fmt.Sprintf("R34_K9_d%d_w%d", depth, workers)
			t.Run(name, func(t *testing.T) {
				start := time.Now()
				res := SolveParallelCnC(f9, CnCOptions{
					Depth:     depth,
					Workers:   workers,
					ProofMode: ProofModeRaw,
					Solve: SolveOptions{
						Mode:      "v3",
						EmitProof: true,
						EmitDRAT:  true,
					},
				})
				elapsed := time.Since(start)
				verifyBothRUPAndDRAT(t, name, f9, res)
				t.Logf("%s: cubes=%d/%d conflicts=%d decisions=%d propagations=%d restarts=%d learned=%d glue=%d rup_clauses=%d drat_steps=%d elapsed=%v",
					name, res.CubesSolved, res.CubesTotal, res.Conflicts, res.Decisions, res.Propagates,
					res.Restarts, res.LearnedClauses, res.GlueClauses, len(res.RUPTrace), len(res.DRATTrace), elapsed)
			})
		}
	}

	// Tamper check on R(3,4) K_9 unified proof: deleting the penultimate clause
	// (an internal resolvent) or mutating a literal must fail rup.VerifyUNSAT.
	res := SolveParallelCnC(f9, CnCOptions{
		Depth:     2,
		Workers:   4,
		ProofMode: ProofModeRaw,
		Solve: SolveOptions{
			Mode:      "v3",
			EmitProof: true,
		},
	})
	verifyBothRUPAndDRAT(t, "R34_K9_tamper_base", f9, Result{
		Status:      res.Status,
		ProofMode:   res.ProofMode,
		CubesTotal:  res.CubesTotal,
		CubesSolved: res.CubesSolved,
		RUPTrace:    res.RUPTrace,
		DRATTrace:   buildDRATTrace(nil, res.RUPTrace),
	})
	if len(res.RUPTrace) >= 2 {
		// Truncating the terminal empty clause must fail.
		if err := rup.VerifyUNSAT(f9.NumVars, f9.Clauses, res.RUPTrace[:len(res.RUPTrace)-1]); err == nil {
			t.Fatal("R(3,4) K_9: truncating terminal [] unexpectedly passed rup.VerifyUNSAT")
		}
		// Deleting a load-bearing clause (e.g. a leaf conflict ¬c_i or learned clause) must fail.
		foundDelFail := false
		for idx := len(res.RUPTrace) - 2; idx >= 0; idx-- {
			if len(res.RUPTrace[idx]) == 0 {
				continue
			}
			del := slices.Concat(res.RUPTrace[:idx], res.RUPTrace[idx+1:])
			if err := rup.VerifyUNSAT(f9.NumVars, f9.Clauses, del); err != nil {
				foundDelFail = true
				break
			}
		}
		if !foundDelFail {
			t.Fatal("R(3,4) K_9: deleting clauses unexpectedly always passed rup.VerifyUNSAT")
		}
		// Mutating a literal in a derived clause must fail.
		foundMutFail := false
		for idx := len(res.RUPTrace) - 2; idx >= 0; idx-- {
			if len(res.RUPTrace[idx]) == 0 {
				continue
			}
			tampered := slices.Clone(res.RUPTrace)
			c := slices.Clone(res.RUPTrace[idx])
			c[0] = rup.Neg(c[0])
			tampered[idx] = c
			if err := rup.VerifyUNSAT(f9.NumVars, f9.Clauses, tampered); err != nil {
				foundMutFail = true
				break
			}
		}
		if !foundMutFail {
			t.Fatal("R(3,4) K_9: mutating clauses unexpectedly always passed rup.VerifyUNSAT")
		}
	}
}

func TestCnCSATShortCircuit(t *testing.T) {
	f5, edges5 := RamseyCNF(5, 3, 3)
	res5 := SolveParallelCnC(f5, CnCOptions{
		Depth:     3,
		Workers:   4,
		ProofMode: ProofModeRaw,
		Solve: SolveOptions{
			Mode:      "v3",
			EmitProof: true,
			EmitDRAT:  true,
		},
	})
	if res5.Status != "SAT" {
		t.Fatalf("R(3,3) K_5: expected SAT, got %s", res5.Status)
	}
	if err := rup.VerifyModel(f5.NumVars, f5.Clauses, res5.Model); err != nil {
		t.Fatalf("R(3,3) K_5: VerifyModel failed: %v", err)
	}
	verifyNoMonoClique(t, 5, 3, false, edges5, res5.Model)
	verifyNoMonoClique(t, 5, 3, true, edges5, res5.Model)

	f8, edges8 := RamseyCNF(8, 3, 4)
	res8 := SolveParallelCnC(f8, CnCOptions{
		Depth:     3,
		Workers:   4,
		ProofMode: ProofModeRaw,
		Solve: SolveOptions{
			Mode:      "v3",
			EmitProof: true,
			EmitDRAT:  true,
		},
	})
	if res8.Status != "SAT" {
		t.Fatalf("R(3,4) K_8: expected SAT, got %s", res8.Status)
	}
	if err := rup.VerifyModel(f8.NumVars, f8.Clauses, res8.Model); err != nil {
		t.Fatalf("R(3,4) K_8: VerifyModel failed: %v", err)
	}
	verifyNoMonoClique(t, 8, 3, false, edges8, res8.Model)
	verifyNoMonoClique(t, 8, 4, true, edges8, res8.Model)
	t.Logf("R(3,4) K_8 SAT: cubes=%d/%d conflicts=%d decisions=%d", res8.CubesSolved, res8.CubesTotal, res8.Conflicts, res8.Decisions)
}

func TestCnCSymBrokenRAT(t *testing.T) {
	// Augment PHP(4,3) (vars 0..11) with two fresh variables (12, 13) and
	// clauses (~v12 v v13) & (v12 v v13). The unit clause [v12] is NOT RUP
	// (setting v12=false, v13=true satisfies both added clauses), yet it IS a
	// genuine non-vacuous BCP-checked RAT step because assuming ~v12 & ~v13
	// conflicts with (v12 v v13).
	base := phpCNF(4, 3)
	v12, v13 := base.NumVars, base.NumVars+1
	f := CNF{
		NumVars: base.NumVars + 2,
		Clauses: append(slices.Clone(base.Clauses),
			rup.Clause{rup.Lit(v12, true), rup.Lit(v13, false)},
			rup.Clause{rup.Lit(v12, false), rup.Lit(v13, false)},
		),
	}
	sym := []rup.Clause{{rup.Lit(v12, false)}}

	// Confirm the symmetry clause itself is NOT RUP (requires RAT).
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, []rup.Clause{sym[0], {}}); err == nil {
		t.Fatal("expected pure RUP to reject non-RUP RAT step")
	}

	res := SolveParallelCnC(f, CnCOptions{
		Depth:      2,
		Workers:    2,
		ProofMode:  ProofModeSymBrokenRAT,
		SymClauses: sym,
		Solve: SolveOptions{
			Mode: "v3",
		},
	})
	if res.Status != "UNSAT" {
		t.Fatalf("SymBrokenRAT: expected UNSAT, got %s", res.Status)
	}
	if res.ProofMode != ProofModeSymBrokenRAT {
		t.Fatalf("SymBrokenRAT: expected ProofMode=%q, got %q", ProofModeSymBrokenRAT, res.ProofMode)
	}
	if len(res.RUPTrace) != 0 {
		t.Fatalf("SymBrokenRAT: expected empty RUPTrace, got %d clauses", len(res.RUPTrace))
	}
	if len(res.DRATTrace) == 0 || res.DRATTrace[0].Delete || !slices.Equal(res.DRATTrace[0].Clause, sym[0]) {
		t.Fatalf("SymBrokenRAT: expected first DRAT step to be sym clause %v, got %+v", sym[0], res.DRATTrace)
	}
	dr, err := drat.Verify(f.NumVars, clausesToRaw(f.Clauses), res.DRATTrace, drat.Options{})
	if err != nil || !dr.Valid {
		t.Fatalf("SymBrokenRAT: drat.Verify failed: valid=%v err=%v", dr.Valid, err)
	}
	if dr.RATSteps < 1 {
		t.Fatalf("SymBrokenRAT: expected >=1 RAT step verified, got %+v", dr)
	}
	t.Logf("SymBrokenRAT verified: rup_steps=%d rat_steps=%d del_steps=%d drat_len=%d",
		dr.RUPSteps, dr.RATSteps, dr.DelSteps, len(res.DRATTrace))

	// Passing an unsound unit clause on PHP(4,3) (not RUP and not RAT) must fail drat.Verify.
	badRes := SolveParallelCnC(base, CnCOptions{
		Depth:      1,
		Workers:    2,
		ProofMode:  ProofModeSymBrokenRAT,
		SymClauses: []rup.Clause{{rup.Lit(0, false)}},
		Solve:      SolveOptions{Mode: "v3"},
	})
	// Note: [v0] might actually be RAT on PHP(4,3) only if unsatisfiable; verify directly:
	if drBad, errBad := drat.Verify(base.NumVars, clausesToRaw(base.Clauses), badRes.DRATTrace, drat.Options{}); errBad == nil && drBad.Valid {
		t.Fatalf("expected unsound SymBrokenRAT clause on PHP(4,3) to fail drat.Verify, got %+v", drBad)
	}
}

func TestCnCEdgeCasesAndCancellation(t *testing.T) {
	// Empty CNF (0 vars, 0 clauses) -> SAT.
	empty := CNF{NumVars: 0}
	rEmpty := SolveParallelCnC(empty, CnCOptions{Depth: 2, Workers: 4})
	if rEmpty.Status != "SAT" || len(rEmpty.Model) != 0 {
		t.Fatalf("empty CNF: got %+v", rEmpty)
	}

	// Empty clause (immediate root UNSAT).
	emptyUnsat := CNF{NumVars: 0, Clauses: []rup.Clause{{}}}
	rEU := SolveParallelCnC(emptyUnsat, CnCOptions{
		Depth:     2,
		Workers:   4,
		ProofMode: ProofModeRaw,
		Solve:     SolveOptions{EmitProof: true, EmitDRAT: true},
	})
	verifyBothRUPAndDRAT(t, "empty_clause", emptyUnsat, rEU)

	// Immediate DL-0 unit conflict with NumVars > 0 and depth > 0.
	dl0 := CNF{
		NumVars: 4,
		Clauses: []rup.Clause{
			{rup.Lit(0, false)},
			{rup.Lit(0, true)},
			{rup.Lit(1, false), rup.Lit(2, false)},
		},
	}
	rDL0 := SolveParallelCnC(dl0, CnCOptions{
		Depth:     3,
		Workers:   4,
		ProofMode: ProofModeRaw,
		Solve:     SolveOptions{EmitProof: true, EmitDRAT: true},
	})
	verifyBothRUPAndDRAT(t, "dl0_conflict", dl0, rDL0)
	if rDL0.CubesTotal != 1 || rDL0.CubesSolved != 1 {
		t.Fatalf("dl0_conflict: expected 1 closed root cube, got %d/%d", rDL0.CubesSolved, rDL0.CubesTotal)
	}

	// Early DL-0 conflict on one branch (unit force triggers conflict on x0=true,
	// while x0=false still splits cleanly).
	partialDL0 := CNF{
		NumVars: 3,
		Clauses: []rup.Clause{
			{rup.Lit(0, true), rup.Lit(1, false)},
			{rup.Lit(0, true), rup.Lit(1, true)},
			{rup.Lit(0, false), rup.Lit(2, false)},
			{rup.Lit(0, false), rup.Lit(2, true)},
		},
	}
	rPart := SolveParallelCnC(partialDL0, CnCOptions{
		Depth:     3,
		Workers:   4,
		ProofMode: ProofModeRaw,
		Solve:     SolveOptions{EmitProof: true, EmitDRAT: true},
	})
	verifyBothRUPAndDRAT(t, "partial_dl0", partialDL0, rPart)

	// Depth 0 edge case on PHP(4,3) with Workers > 1 clamped safely.
	php43 := phpCNF(4, 3)
	rD0 := SolveParallelCnC(php43, CnCOptions{
		Depth:     0,
		Workers:   100,
		ProofMode: ProofModeRaw,
		Solve:     SolveOptions{EmitProof: true, EmitDRAT: true},
	})
	verifyBothRUPAndDRAT(t, "php43_d0_clamped", php43, rD0)
	if rD0.CubesTotal != 1 {
		t.Fatalf("depth=0: expected CubesTotal=1, got %d", rD0.CubesTotal)
	}

	// Pre-cancelled context returns UNKNOWN immediately.
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	rCtx := SolveParallelCnC(php43, CnCOptions{
		Depth:   2,
		Workers: 4,
		Ctx:     ctx,
		Solve:   SolveOptions{EmitProof: true},
	})
	if rCtx.Status != "UNKNOWN" {
		t.Fatalf("cancelled ctx: expected UNKNOWN, got %s", rCtx.Status)
	}

	// Invalid literal / negative NumVars / invalid ProofMode.
	if r := SolveParallelCnC(CNF{NumVars: -1}, CnCOptions{}); r.Status != "UNKNOWN" {
		t.Fatalf("negative NumVars: expected UNKNOWN, got %s", r.Status)
	}
	if r := SolveParallelCnC(CNF{NumVars: 1, Clauses: []rup.Clause{{rup.Lit(2, false)}}}, CnCOptions{}); r.Status != "UNKNOWN" {
		t.Fatalf("out-of-range lit: expected UNKNOWN, got %s", r.Status)
	}
	if r := SolveParallelCnC(empty, CnCOptions{ProofMode: "invalid"}); r.Status != "UNKNOWN" {
		t.Fatalf("invalid proof mode: expected UNKNOWN, got %s", r.Status)
	}
}
