package sat

import (
	"testing"

	"noether/internal/sat/rup"
)

func TestColorSymmetryClausesEquisatAndConflictReduction(t *testing.T) {
	// 3-color Schur S(3) = 13: N=13 is SAT, N=14 is UNSAT.
	for _, tc := range []struct {
		n      int
		colors int
		want   string
	}{
		{n: 13, colors: 3, want: "SAT"},
		{n: 14, colors: 3, want: "UNSAT"},
	} {
		rawCNF := SchurCNF(tc.n, tc.colors, false, false)
		rawRes := SolveParallelCnC(rawCNF, CnCOptions{
			Depth:     2,
			Workers:   2,
			ProofMode: ProofModeRaw,
			Solve:     SolveOptions{Mode: "v3"},
		})
		if rawRes.Status != tc.want {
			t.Fatalf("Schur(%d,%d) raw status = %s, want %s", tc.n, tc.colors, rawRes.Status, tc.want)
		}

		sym := ColorSymmetryClauses(tc.n, tc.colors)
		symCNF := CNF{
			NumVars: rawCNF.NumVars,
			Clauses: append(append([]rup.Clause(nil), rawCNF.Clauses...), sym...),
		}
		symRes := SolveWithSymmetry(symCNF, nil, CnCOptions{
			Depth:   2,
			Workers: 2,
			Solve:   SolveOptions{Mode: "v3"},
		})
		if symRes.Status != tc.want {
			t.Fatalf("Schur(%d,%d) sym status = %s, want %s", tc.n, tc.colors, symRes.Status, tc.want)
		}
		if tc.want == "SAT" {
			if err := rup.VerifyModel(rawCNF.NumVars, rawCNF.Clauses, symRes.Model); err != nil {
				t.Fatalf("Schur(%d,%d) sym model failed verification on original raw CNF: %v", tc.n, tc.colors, err)
			}
		}
		t.Logf("Schur(%d,%d) %s: raw conflicts=%d decisions=%d | sym conflicts=%d decisions=%d (symClauses=%d)",
			tc.n, tc.colors, tc.want, rawRes.Conflicts, rawRes.Decisions, symRes.Conflicts, symRes.Decisions, len(sym))
	}
}

func TestGraphColorSymmetryClauses(t *testing.T) {
	// K4 needs 4 colors: 3-coloring is UNSAT, 4-coloring is SAT.
	edges := [][2]int{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}

	f3 := GraphColorCNF(4, edges, 3)
	s3 := GraphColorSymmetryClauses(4, 3)
	c3 := CNF{NumVars: f3.NumVars, Clauses: append(append([]rup.Clause(nil), f3.Clauses...), s3...)}
	r3 := Solve(c3, false)
	if r3.Status != "UNSAT" {
		t.Fatalf("K4 3-color sym = %s, want UNSAT", r3.Status)
	}

	f4 := GraphColorCNF(4, edges, 4)
	s4 := GraphColorSymmetryClauses(4, 4)
	c4 := CNF{NumVars: f4.NumVars, Clauses: append(append([]rup.Clause(nil), f4.Clauses...), s4...)}
	r4 := Solve(c4, false)
	if r4.Status != "SAT" {
		t.Fatalf("K4 4-color sym = %s, want SAT", r4.Status)
	}
	if err := rup.VerifyModel(f4.NumVars, f4.Clauses, r4.Model); err != nil {
		t.Fatalf("K4 4-color sym model failed original CNF check: %v", err)
	}
}

func TestRamseyStarSymmetryClauses(t *testing.T) {
	// Build R(3,3) on K6 (UNSAT) and K5 (SAT) using RamseyEdgeVar.
	buildRamsey := func(n, s, k int) CNF {
		numVars := n * (n - 1) / 2
		var clauses []rup.Clause
		// Forbid monochromatic K_s in color false (all edges false -> at least one true)
		var comb func(start int, picked []int, size int, neg bool)
		comb = func(start int, picked []int, size int, neg bool) {
			if len(picked) == size {
				cl := make(rup.Clause, 0, size*(size-1)/2)
				for i := 0; i < size; i++ {
					for j := i + 1; j < size; j++ {
						cl = append(cl, rup.Lit(RamseyEdgeVar(picked[i], picked[j], n), neg))
					}
				}
				clauses = append(clauses, cl)
				return
			}
			for v := start; v <= n-(size-len(picked)); v++ {
				comb(v+1, append(picked, v), size, neg)
			}
		}
		comb(0, nil, s, false)
		comb(0, nil, k, true)
		return CNF{NumVars: numVars, Clauses: clauses}
	}

	r33k5 := buildRamsey(5, 3, 3)
	s5 := RamseyStarSymmetryClauses(5)
	c5 := CNF{NumVars: r33k5.NumVars, Clauses: append(append([]rup.Clause(nil), r33k5.Clauses...), s5...)}
	res5 := Solve(c5, false)
	if res5.Status != "SAT" || rup.VerifyModel(r33k5.NumVars, r33k5.Clauses, res5.Model) != nil {
		t.Fatalf("R(3,3) K5 with star symmetry = %s, want verified SAT", res5.Status)
	}

	r33k6 := buildRamsey(6, 3, 3)
	raw6 := Solve(r33k6, false)
	s6 := RamseyStarSymmetryClauses(6)
	c6 := CNF{NumVars: r33k6.NumVars, Clauses: append(append([]rup.Clause(nil), r33k6.Clauses...), s6...)}
	sym6 := Solve(c6, false)
	if raw6.Status != "UNSAT" || sym6.Status != "UNSAT" {
		t.Fatalf("R(3,3) K6 raw=%s sym=%s, want UNSAT", raw6.Status, sym6.Status)
	}
	t.Logf("R(3,3)_K6 UNSAT: raw conflicts=%d decisions=%d | star-sym conflicts=%d decisions=%d",
		raw6.Conflicts, raw6.Decisions, sym6.Conflicts, sym6.Decisions)
}

func TestRecommendCnCParams(t *testing.T) {
	d1, w1 := RecommendCnCParams(CNF{NumVars: 10}, 8)
	if d1 != 1 || w1 != 1 {
		t.Fatalf("small CNF got (%d,%d), want (1,1)", d1, w1)
	}
	d2, w2 := RecommendCnCParams(CNF{NumVars: 100, Clauses: make([]rup.Clause, 200)}, 8)
	if d2 < 2 || w2 < 2 {
		t.Fatalf("medium CNF got (%d,%d), want >= (2,2)", d2, w2)
	}
}
