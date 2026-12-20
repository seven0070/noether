package sat

import (
	"context"
	"slices"
	"strings"
	"testing"
	"time"

	"noether/internal/drat"
	"noether/internal/sat/rup"
)

// phpCNF encodes the Pigeonhole Principle: n pigeons into m holes (UNSAT when n > m).
func phpCNF(n, m int) CNF {
	v := func(p, h int) int { return p*m + h }
	var clauses []rup.Clause
	// Each pigeon in at least one hole.
	for p := 0; p < n; p++ {
		c := make(rup.Clause, m)
		for h := 0; h < m; h++ {
			c[h] = rup.Lit(v(p, h), false)
		}
		clauses = append(clauses, c)
	}
	// At most one pigeon per hole.
	for h := 0; h < m; h++ {
		for p1 := 0; p1 < n; p1++ {
			for p2 := p1 + 1; p2 < n; p2++ {
				clauses = append(clauses, rup.Clause{
					rup.Lit(v(p1, h), true),
					rup.Lit(v(p2, h), true),
				})
			}
		}
	}
	return CNF{NumVars: n * m, Clauses: clauses}
}

func TestPHP43UNSAT(t *testing.T) {
	f := phpCNF(4, 3)
	res := Solve(f, true)
	if res.Status != "UNSAT" {
		t.Fatalf("PHP(4,3): expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("PHP(4,3): VerifyUNSAT failed: %v", err)
	}
	t.Logf("PHP(4,3): conflicts=%d decisions=%d rup_clauses=%d", res.Conflicts, res.Decisions, len(res.RUPTrace))

	// Deleting a clause from the trace must fail verification.
	if len(res.RUPTrace) > 1 {
		deleted := slices.Concat(res.RUPTrace[:len(res.RUPTrace)-2], res.RUPTrace[len(res.RUPTrace)-1:])
		if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, deleted); err == nil {
			t.Fatal("PHP(4,3): expected VerifyUNSAT to reject deleted clause")
		}
	}
}

func verifyNoMonoClique(t *testing.T, n, k int, color bool, edgeVar [][]int, model []bool) {
	t.Helper()
	comb := make([]int, k)
	var gen func(start, depth int)
	gen = func(start, depth int) {
		if depth == k {
			allMatch := true
			for a := 0; a < k; a++ {
				for b := a + 1; b < k; b++ {
					if model[edgeVar[comb[a]][comb[b]]] != color {
						allMatch = false
						break
					}
				}
				if !allMatch {
					break
				}
			}
			if allMatch {
				t.Fatalf("found monochromatic K_%d (color=%v) on vertices %v", k, color, comb)
			}
			return
		}
		for v := start; v <= n-(k-depth); v++ {
			comb[depth] = v
			gen(v+1, depth+1)
		}
	}
	gen(0, 0)
}

func TestRamseyR33(t *testing.T) {
	// R(3,3) n=5 is SAT (C_5 coloring).
	f5, edges5 := RamseyCNF(5, 3, 3)
	res5 := Solve(f5, true)
	if res5.Status != "SAT" {
		t.Fatalf("R(3,3) n=5: expected SAT, got %s", res5.Status)
	}
	if err := rup.VerifyModel(f5.NumVars, f5.Clauses, res5.Model); err != nil {
		t.Fatalf("R(3,3) n=5: VerifyModel failed: %v", err)
	}
	verifyNoMonoClique(t, 5, 3, false, edges5, res5.Model)
	verifyNoMonoClique(t, 5, 3, true, edges5, res5.Model)

	// R(3,3) n=6 is UNSAT.
	f6, _ := RamseyCNF(6, 3, 3)
	res6 := Solve(f6, true)
	if res6.Status != "UNSAT" {
		t.Fatalf("R(3,3) n=6: expected UNSAT, got %s", res6.Status)
	}
	if err := rup.VerifyUNSAT(f6.NumVars, f6.Clauses, res6.RUPTrace); err != nil {
		t.Fatalf("R(3,3) n=6: VerifyUNSAT failed: %v", err)
	}
	t.Logf("R(3,3) n=6: conflicts=%d decisions=%d rup_clauses=%d", res6.Conflicts, res6.Decisions, len(res6.RUPTrace))

	// Deleting any non-empty clause (try first clause) must fail OR mutating must fail.
	foundDeleteFail := false
	for idx := 0; idx < len(res6.RUPTrace)-1; idx++ {
		tampered := make([]rup.Clause, 0, len(res6.RUPTrace)-1)
		tampered = append(tampered, res6.RUPTrace[:idx]...)
		tampered = append(tampered, res6.RUPTrace[idx+1:]...)
		if err := rup.VerifyUNSAT(f6.NumVars, f6.Clauses, tampered); err != nil {
			foundDeleteFail = true
			break
		}
	}
	if !foundDeleteFail {
		t.Fatal("R(3,3) n=6: deleting a RUP clause unexpectedly still passed verification")
	}

	// Mutating 1 literal in a derived clause must fail VerifyUNSAT.
	foundMutateFail := false
	for idx := 0; idx < len(res6.RUPTrace)-1; idx++ {
		if len(res6.RUPTrace[idx]) == 0 {
			continue
		}
		tampered := slices.Clone(res6.RUPTrace)
		c := slices.Clone(res6.RUPTrace[idx])
		c[0] = rup.Neg(c[0])
		tampered[idx] = c
		if err := rup.VerifyUNSAT(f6.NumVars, f6.Clauses, tampered); err != nil {
			foundMutateFail = true
			break
		}
	}
	if !foundMutateFail {
		t.Fatal("R(3,3) n=6: mutating a RUP clause unexpectedly still passed verification")
	}
}

func TestRamseyR34(t *testing.T) {
	// R(3,4) n=8 is SAT.
	start := time.Now()
	f8, edges8 := RamseyCNF(8, 3, 4)
	res8 := Solve(f8, true)
	if res8.Status != "SAT" {
		t.Fatalf("R(3,4) n=8: expected SAT, got %s", res8.Status)
	}
	if err := rup.VerifyModel(f8.NumVars, f8.Clauses, res8.Model); err != nil {
		t.Fatalf("R(3,4) n=8: VerifyModel failed: %v", err)
	}
	verifyNoMonoClique(t, 8, 3, false, edges8, res8.Model)
	verifyNoMonoClique(t, 8, 4, true, edges8, res8.Model)
	t.Logf("R(3,4) n=8 SAT in %v (conflicts=%d)", time.Since(start), res8.Conflicts)

	// R(3,4) n=9 is UNSAT; run with a generous conflict budget to keep unit tests fast.
	start = time.Now()
	f9, _ := RamseyCNF(9, 3, 4)
	res9 := SolveWithBudget(f9, true, 50000, 0)
	t.Logf("R(3,4) n=9: status=%s conflicts=%d rup_clauses=%d elapsed=%v", res9.Status, res9.Conflicts, len(res9.RUPTrace), time.Since(start))
	if res9.Status == "UNSAT" {
		if err := rup.VerifyUNSAT(f9.NumVars, f9.Clauses, res9.RUPTrace); err != nil {
			t.Fatalf("R(3,4) n=9: VerifyUNSAT failed: %v", err)
		}
	} else if res9.Status == "SAT" {
		t.Fatal("R(3,4) n=9 cannot be SAT")
	}
}

func TestTseitin(t *testing.T) {
	p, q, r := BVar{"p"}, BVar{"q"}, BVar{"r"}

	// Peirce's law: ((p -> q) -> p) -> p is a tautology => negation is UNSAT + RUP verified.
	peirce := BImp{L: BImp{L: BImp{L: p, R: q}, R: p}, R: p}
	fTaut, _ := EncodeTseitin(BNot{X: peirce})
	resTaut := Solve(fTaut, true)
	if resTaut.Status != "UNSAT" {
		t.Fatalf("negated Peirce's law: expected UNSAT, got %s", resTaut.Status)
	}
	if err := rup.VerifyUNSAT(fTaut.NumVars, fTaut.Clauses, resTaut.RUPTrace); err != nil {
		t.Fatalf("Peirce RUP failed: %v", err)
	}

	// Contradiction: p && !p
	fContra, _ := EncodeTseitin(BAnd{L: p, R: BNot{X: p}})
	resContra := Solve(fContra, true)
	if resContra.Status != "UNSAT" {
		t.Fatalf("contradiction: expected UNSAT, got %s", resContra.Status)
	}
	if err := rup.VerifyUNSAT(fContra.NumVars, fContra.Clauses, resContra.RUPTrace); err != nil {
		t.Fatalf("contradiction RUP failed: %v", err)
	}

	// All connectives: (p ^ q) <-> !(p <-> q) is a tautology; verify negation is UNSAT.
	xorIff := BIff{L: BXor{L: p, R: q}, R: BNot{X: BIff{L: p, R: q}}}
	fXor, _ := EncodeTseitin(BNot{X: xorIff})
	resXor := Solve(fXor, true)
	if resXor.Status != "UNSAT" {
		t.Fatalf("xor/iff identity: expected UNSAT, got %s", resXor.Status)
	}
	if err := rup.VerifyUNSAT(fXor.NumVars, fXor.Clauses, resXor.RUPTrace); err != nil {
		t.Fatalf("xor/iff RUP failed: %v", err)
	}

	// Constants & Or: ((p || false) && true) && r is SAT with p=true, r=true.
	expr := BAnd{L: BAnd{L: BOr{L: p, R: BConst{Val: false}}, R: BConst{Val: true}}, R: r}
	fSat, vars := EncodeTseitin(expr)
	resSat := Solve(fSat, true)
	if resSat.Status != "SAT" {
		t.Fatalf("expected SAT, got %s", resSat.Status)
	}
	if err := rup.VerifyModel(fSat.NumVars, fSat.Clauses, resSat.Model); err != nil {
		t.Fatalf("VerifyModel failed: %v", err)
	}
	if !resSat.Model[vars["p"]] || !resSat.Model[vars["r"]] {
		t.Fatalf("expected p=true and r=true, got model=%v vars=%v", resSat.Model, vars)
	}
}

func TestDIMACSRoundTrip(t *testing.T) {
	input := `
c Sample DIMACS comment
p cnf 4 3
1 -2 0
3 4
  -1 0
-3 0
%
ignored trailing garbage
`
	f, err := ParseDIMACS(input)
	if err != nil {
		t.Fatalf("ParseDIMACS failed: %v", err)
	}
	if f.NumVars != 4 || len(f.Clauses) != 3 {
		t.Fatalf("unexpected shape: numVars=%d numClauses=%d", f.NumVars, len(f.Clauses))
	}
	formatted := FormatDIMACS(f)
	f2, err := ParseDIMACS(formatted)
	if err != nil {
		t.Fatalf("re-parse FormatDIMACS failed: %v\n%s", err, formatted)
	}
	if f2.NumVars != f.NumVars || len(f2.Clauses) != len(f.Clauses) {
		t.Fatalf("round-trip mismatch: %+v vs %+v", f, f2)
	}
	for i := range f.Clauses {
		if !slices.Equal(f.Clauses[i], f2.Clauses[i]) {
			t.Fatalf("clause %d mismatch: %v vs %v", i, f.Clauses[i], f2.Clauses[i])
		}
	}

	// Error cases.
	for name, bad := range map[string]string{
		"missing header":      "1 -2 0\n",
		"out of range var":    "p cnf 2 1\n3 0\n",
		"unterminated clause": "p cnf 2 1\n1 2\n",
		"bad header":          "p sat 2 1\n",
	} {
		if _, err := ParseDIMACS(bad); err == nil {
			t.Fatalf("expected error for %s", name)
		}
	}
}

func TestBudgetAndEdgeCases(t *testing.T) {
	f := phpCNF(5, 4)
	res := SolveWithBudget(f, true, 1, 0)
	if res.Status != "UNKNOWN" {
		t.Fatalf("expected UNKNOWN under maxConflicts=1 on PHP(5,4), got %s", res.Status)
	}
	resD := SolveWithBudget(f, true, 0, 1)
	if resD.Status != "UNKNOWN" {
		t.Fatalf("expected UNKNOWN under maxDecisions=1 on PHP(5,4), got %s", resD.Status)
	}

	// NumVars=0 empty formula is SAT; with empty clause is UNSAT.
	if r := Solve(CNF{NumVars: 0}, true); r.Status != "SAT" || len(r.Model) != 0 {
		t.Fatalf("empty formula: got %+v", r)
	}
	emptyUnsat := CNF{NumVars: 0, Clauses: []rup.Clause{{}}}
	if r := Solve(emptyUnsat, true); r.Status != "UNSAT" || rup.VerifyUNSAT(0, emptyUnsat.Clauses, r.RUPTrace) != nil {
		t.Fatalf("empty clause formula: got %+v", r)
	}

	// Tautology-only formula is SAT.
	taut := CNF{NumVars: 2, Clauses: []rup.Clause{{rup.Lit(0, false), rup.Lit(0, true)}}}
	if r := Solve(taut, true); r.Status != "SAT" || rup.VerifyModel(2, taut.Clauses, r.Model) != nil {
		t.Fatalf("tautology formula: got %+v", r)
	}

	// Invalid literal returns UNKNOWN.
	if r := Solve(CNF{NumVars: 1, Clauses: []rup.Clause{{rup.Lit(2, false)}}}, true); r.Status != "UNKNOWN" {
		t.Fatalf("invalid literal should return UNKNOWN, got %+v", r)
	}
}

func toDRATOrig(clauses []rup.Clause) [][]int32 {
	out := make([][]int32, len(clauses))
	for i, c := range clauses {
		out[i] = []int32(c)
	}
	return out
}

func countDRATDeletes(steps []drat.Step) int {
	n := 0
	for _, st := range steps {
		if st.Delete {
			n++
		}
	}
	return n
}

func TestV2VsV3Parity(t *testing.T) {
	fR33_5, eR33_5 := RamseyCNF(5, 3, 3)
	fR33_6, _ := RamseyCNF(6, 3, 3)
	fR34_8, eR34_8 := RamseyCNF(8, 3, 4)
	fR34_9, _ := RamseyCNF(9, 3, 4)

	cases := []struct {
		name     string
		cnf      CNF
		want     string
		checkSat func(t *testing.T, model []bool)
	}{
		{name: "PHP(4,3)", cnf: phpCNF(4, 3), want: "UNSAT"},
		{name: "PHP(5,4)", cnf: phpCNF(5, 4), want: "UNSAT"},
		{
			name: "R(3,3)_K5",
			cnf:  fR33_5,
			want: "SAT",
			checkSat: func(t *testing.T, m []bool) {
				verifyNoMonoClique(t, 5, 3, false, eR33_5, m)
				verifyNoMonoClique(t, 5, 3, true, eR33_5, m)
			},
		},
		{name: "R(3,3)_K6", cnf: fR33_6, want: "UNSAT"},
		{
			name: "R(3,4)_K8",
			cnf:  fR34_8,
			want: "SAT",
			checkSat: func(t *testing.T, m []bool) {
				verifyNoMonoClique(t, 8, 3, false, eR34_8, m)
				verifyNoMonoClique(t, 8, 4, true, eR34_8, m)
			},
		},
		{name: "R(3,4)_K9", cnf: fR34_9, want: "UNSAT"},
	}

	modes := []struct {
		label   string
		mode    string
		restart string
	}{
		{label: "v2", mode: "v2", restart: "luby"},
		{label: "v3-glucose", mode: "v3", restart: "glucose"},
		{label: "v3-luby", mode: "v3", restart: "luby"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			orig := toDRATOrig(tc.cnf.Clauses)
			for _, m := range modes {
				start := time.Now()
				res := SolveWithOptions(tc.cnf, nil, SolveOptions{
					Mode:      m.mode,
					Restart:   m.restart,
					EmitProof: true,
					EmitDRAT:  true,
				})
				elapsed := time.Since(start)
				if res.Status != tc.want {
					t.Fatalf("%s [%s]: expected %s, got %s", tc.name, m.label, tc.want, res.Status)
				}
				if res.ProofMode != ProofModeRaw {
					t.Fatalf("%s [%s]: expected ProofModeRaw, got %q", tc.name, m.label, res.ProofMode)
				}
				if res.PeakHeapBytes == 0 {
					t.Fatalf("%s [%s]: expected PeakHeapBytes > 0", tc.name, m.label)
				}
				if tc.want == "SAT" {
					if err := rup.VerifyModel(tc.cnf.NumVars, tc.cnf.Clauses, res.Model); err != nil {
						t.Fatalf("%s [%s]: VerifyModel failed: %v", tc.name, m.label, err)
					}
					if err := drat.VerifyModel(tc.cnf.NumVars, orig, res.Model); err != nil {
						t.Fatalf("%s [%s]: drat.VerifyModel failed: %v", tc.name, m.label, err)
					}
					if tc.checkSat != nil {
						tc.checkSat(t, res.Model)
					}
				} else {
					if err := rup.VerifyUNSAT(tc.cnf.NumVars, tc.cnf.Clauses, res.RUPTrace); err != nil {
						t.Fatalf("%s [%s]: VerifyUNSAT failed: %v", tc.name, m.label, err)
					}
					dratRes, err := drat.Verify(tc.cnf.NumVars, orig, res.DRATTrace, drat.Options{AllowDanglingDelete: false})
					if err != nil || !dratRes.Valid {
						t.Fatalf("%s [%s]: drat.Verify failed: valid=%v err=%v", tc.name, m.label, dratRes.Valid, err)
					}
					if m.mode == "v3" && res.Conflicts > 0 && res.GlueClauses == 0 {
						t.Fatalf("%s [%s]: expected GlueClauses > 0", tc.name, m.label)
					}
				}
				t.Logf("%s [%s]: status=%s conflicts=%d decisions=%d propagates=%d restarts=%d learned=%d deleted=%d glue=%d rup=%d drat=%d drat_del=%d peak_heap=%d elapsed=%v",
					tc.name, m.label, res.Status, res.Conflicts, res.Decisions, res.Propagates, res.Restarts,
					res.LearnedClauses, res.DeletedClauses, res.GlueClauses, len(res.RUPTrace), len(res.DRATTrace),
					countDRATDeletes(res.DRATTrace), res.PeakHeapBytes, elapsed)
			}
		})
	}
}

func TestV3MinimizationSoundness(t *testing.T) {
	// Controlled implication graph:
	//   v0 decided false at DL 1
	//   v1 propagated false at DL 1 by clause (v0 v !v1)
	//   v2 decided false at DL 2 (unrelated, no reason)
	//   v3 asserting literal at DL 3
	// Unminimized learned clause: [v3, v1, v0, v2].
	// v1's reason only contains v0 (which is in learned) => v1 is redundant and pruned.
	// v0 and v2 have reason=-1 => retained.
	s := &cdclSolver{
		numVars: 4,
		v3:      true,
		assign:  []int8{-1, -1, -1, -1},
		level:   []int{1, 1, 2, 3},
		reason:  []int32{-1, 0, -1, -1},
		clauses: [][]int32{
			{rup.Lit(1, true), rup.Lit(0, false)}, // reason for v1=false: (!v1 v v0)
		},
		minSeen: make([]uint32, 4),
	}
	learned := []int32{rup.Lit(3, false), rup.Lit(1, false), rup.Lit(0, false), rup.Lit(2, false)}
	got := s.minimizeClause(learned)
	want := []int32{rup.Lit(3, false), rup.Lit(0, false), rup.Lit(2, false)}
	if !slices.Equal(got, want) {
		t.Fatalf("minimizeClause: got %v, want %v", got, want)
	}
	bt := s.selectSecondWatch(got)
	if bt != 2 || got[1] != rup.Lit(2, false) {
		t.Fatalf("selectSecondWatch after minimize: bt=%d got=%v, want bt=2 got[1]=%d", bt, got, rup.Lit(2, false))
	}

	// Recursive case: v4 propagated false at DL 1 by (!v4 v v1), where v1 depends on v0 (in learned).
	// Removing v4 relies on recursively proving v1 redundant via v0.
	s2 := &cdclSolver{
		numVars: 5,
		v3:      true,
		assign:  []int8{-1, -1, -1, -1, -1},
		level:   []int{1, 1, 2, 3, 1},
		reason:  []int32{-1, 0, -1, -1, 1},
		clauses: [][]int32{
			{rup.Lit(1, true), rup.Lit(0, false)},
			{rup.Lit(4, true), rup.Lit(1, false)},
		},
		minSeen: make([]uint32, 5),
	}
	learned2 := []int32{rup.Lit(3, false), rup.Lit(4, false), rup.Lit(0, false), rup.Lit(2, false)}
	got2 := s2.minimizeClause(learned2)
	if !slices.Equal(got2, want) {
		t.Fatalf("recursive minimizeClause: got %v, want %v", got2, want)
	}
}

func TestV3GlucoseRestartSign(t *testing.T) {
	// Verify restart condition sign: fastAvg * 0.8 > slowAvg (short-term LBD > 25% worse than long-term).
	shouldRestart := func(fast, slow float64, trailLen int, trailSlow float64) bool {
		return float64(trailLen) <= emaTrailBlock*trailSlow && fast*emaRestartMult > slow
	}
	if !shouldRestart(5.1, 4.0, 10, 10.0) {
		t.Fatal("expected restart when fastAvg=5.1 > 1.25*slowAvg=4.0 and trail is normal")
	}
	if shouldRestart(4.5, 4.0, 10, 10.0) {
		t.Fatal("must not restart when fastAvg=4.5 <= 1.25*slowAvg=4.0")
	}
	if shouldRestart(2.0, 4.0, 10, 10.0) {
		t.Fatal("must not restart when fastAvg=2.0 < slowAvg=4.0 (short-term LBD is better)")
	}
	if shouldRestart(6.0, 4.0, 15, 10.0) {
		t.Fatal("must block restart when trailLen=15 > 1.4*trailSlowAvg=10.0")
	}

	// Verify EMA updates initialize cleanly without cold-start bias and trigger restarts on R(3,4) K9.
	f9, _ := RamseyCNF(9, 3, 4)
	resG := SolveWithOptions(f9, nil, SolveOptions{Mode: "v3", Restart: "glucose", EmitProof: true})
	if resG.Status != "UNSAT" || resG.Restarts == 0 {
		t.Fatalf("expected UNSAT with glucose restarts > 0 on R(3,4) K9, got status=%s restarts=%d conflicts=%d",
			resG.Status, resG.Restarts, resG.Conflicts)
	}
	if err := rup.VerifyUNSAT(f9.NumVars, f9.Clauses, resG.RUPTrace); err != nil {
		t.Fatalf("VerifyUNSAT failed: %v", err)
	}
}

func TestV3DBReductionAndDRATDeletes(t *testing.T) {
	// R(3,4) K9 reliably exceeds initReduceLimit=2000 active learned clauses in v3.
	f, _ := RamseyCNF(9, 3, 4)
	res := SolveWithOptions(f, nil, SolveOptions{
		Mode:      "v3",
		Restart:   "glucose",
		EmitProof: true,
		EmitDRAT:  true,
	})
	if res.Status != "UNSAT" {
		t.Fatalf("R(3,4) K9: expected UNSAT, got %s", res.Status)
	}
	if res.DeletedClauses == 0 {
		t.Fatalf("R(3,4) K9: expected DeletedClauses > 0 (learned=%d conflicts=%d restarts=%d)",
			res.LearnedClauses, res.Conflicts, res.Restarts)
	}
	delSteps := 0
	for i, st := range res.DRATTrace {
		if st.Delete {
			delSteps++
			if len(st.Clause) <= 2 {
				t.Fatalf("R(3,4) K9: DRAT step %d illegally deletes short clause %v", i, st.Clause)
			}
		}
	}
	if delSteps == 0 {
		t.Fatalf("R(3,4) K9: expected DRAT Delete steps > 0 when DeletedClauses=%d", res.DeletedClauses)
	}
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("R(3,4) K9: VerifyUNSAT (append-only) failed: %v", err)
	}
	dratRes, err := drat.Verify(f.NumVars, toDRATOrig(f.Clauses), res.DRATTrace, drat.Options{AllowDanglingDelete: false})
	if err != nil || !dratRes.Valid {
		t.Fatalf("R(3,4) K9: strict multiset drat.Verify failed: valid=%v err=%v", dratRes.Valid, err)
	}
	t.Logf("R(3,4) K9 v3 DB GC verified: conflicts=%d restarts=%d learned=%d deleted=%d glue=%d drat_steps=%d drat_dels=%d drat_rup=%d",
		res.Conflicts, res.Restarts, res.LearnedClauses, res.DeletedClauses, res.GlueClauses,
		len(res.DRATTrace), dratRes.DelSteps, dratRes.RUPSteps)
}

func TestV3CtxCancellation(t *testing.T) {
	f := phpCNF(9, 8)

	// Pre-canceled context returns UNKNOWN immediately.
	ctxDone, cancelDone := context.WithCancel(context.Background())
	cancelDone()
	for _, mode := range []string{"v2", "v3"} {
		res := SolveWithOptions(f, nil, SolveOptions{Mode: mode, Ctx: ctxDone})
		if res.Status != "UNKNOWN" {
			t.Fatalf("%s pre-canceled ctx: expected UNKNOWN, got %s", mode, res.Status)
		}
	}

	// Deadline cancellation mid-solve returns UNKNOWN cleanly.
	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Millisecond)
	defer cancel()
	start := time.Now()
	res := SolveWithOptions(f, nil, SolveOptions{Mode: "v3", Ctx: ctx})
	elapsed := time.Since(start)
	if res.Status != "UNKNOWN" {
		t.Fatalf("v3 timeout ctx on PHP(9,8): expected UNKNOWN, got %s (elapsed=%v)", res.Status, elapsed)
	}
	if elapsed > 2*time.Second {
		t.Fatalf("v3 ctx cancellation took too long: %v", elapsed)
	}
}

func TestBudgetExactness(t *testing.T) {
	f := phpCNF(5, 4)
	for _, mode := range []string{"v2", "v3"} {
		for _, k := range []int64{1, 5, 10} {
			resC := SolveWithOptions(f, nil, SolveOptions{Mode: mode, MaxConflicts: k})
			if resC.Status != "UNKNOWN" || resC.Conflicts != k {
				t.Fatalf("%s MaxConflicts=%d: got status=%s conflicts=%d (want UNKNOWN, %d)",
					mode, k, resC.Status, resC.Conflicts, k)
			}
			resD := SolveWithOptions(f, nil, SolveOptions{Mode: mode, MaxDecisions: k})
			if resD.Status != "UNKNOWN" || resD.Decisions != k {
				t.Fatalf("%s MaxDecisions=%d: got status=%s decisions=%d (want UNKNOWN, %d)",
					mode, k, resD.Status, resD.Decisions, k)
			}
		}
	}
}

func TestDIMACSHardening(t *testing.T) {
	bad := map[string]string{
		"min int64":           "p cnf 4 1\n-9223372036854775808 0\n",
		"numVars cap":         "p cnf 1000001 0\n",
		"numClauses cap":      "p cnf 1 10000001\n",
		"duplicate header":    "p cnf 2 1\np cnf 2 1\n1 0\n",
		"unterminated at pct": "p cnf 2 1\n1 2\n%\n",
		"mid-clause pct":      "p cnf 2 1\n1 %\n",
	}
	for name, src := range bad {
		if _, err := ParseDIMACS(src); err == nil {
			t.Fatalf("expected error for %s", name)
		}
	}

	// Verify FormatDIMACS compatibility with internal/drat.ParseDIMACS.
	f := phpCNF(4, 3)
	text := FormatDIMACS(f)
	nv, cs, err := drat.ParseDIMACS(strings.NewReader(text), drat.Options{})
	if err != nil {
		t.Fatalf("drat.ParseDIMACS failed on FormatDIMACS output: %v", err)
	}
	if nv != f.NumVars || len(cs) != len(f.Clauses) {
		t.Fatalf("shape mismatch: got (%d,%d) want (%d,%d)", nv, len(cs), f.NumVars, len(f.Clauses))
	}
}

type mockUnitTheory struct {
	forced bool
}

func (m *mockUnitTheory) Push()     {}
func (m *mockUnitTheory) Pop(int)   {}
func (m *mockUnitTheory) Check() []int32 {
	return nil
}
func (m *mockUnitTheory) Assert(lit int32) (confl, prop []int32) {
	// Force var 0 to false when var 1 is asserted true (lemma: !v0 v !v1).
	if !m.forced && lit == rup.Lit(1, false) {
		m.forced = true
		return nil, []int32{rup.Lit(0, true), rup.Lit(1, true)}
	}
	return nil, nil
}

func TestV3TheoryCompatibility(t *testing.T) {
	// (v0 v v1) & (v1) => theory forces !v0 => SAT with v0=false, v1=true.
	f := CNF{
		NumVars: 2,
		Clauses: []rup.Clause{
			{rup.Lit(0, false), rup.Lit(1, false)},
			{rup.Lit(1, false)},
		},
	}
	res := SolveWithOptions(f, &mockUnitTheory{}, SolveOptions{Mode: "v3", EmitProof: true})
	if res.Status != "SAT" || res.Model[0] || !res.Model[1] {
		t.Fatalf("unexpected v3 theory result: %+v", res)
	}
}

func TestV3NoPureLiteralElimination(t *testing.T) {
	// Pure positive literal v2 appears alongside an UNSAT PHP(4,3) core on vars 0..11.
	base := phpCNF(4, 3)
	clauses := append(slices.Clone(base.Clauses), rup.Clause{rup.Lit(0, false), rup.Lit(12, false)})
	f := CNF{NumVars: 13, Clauses: clauses}
	res := SolveWithOptions(f, nil, SolveOptions{Mode: "v3", EmitProof: true, EmitDRAT: true})
	if res.Status != "UNSAT" {
		t.Fatalf("expected UNSAT, got %s", res.Status)
	}
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("VerifyUNSAT failed with pure literal present: %v", err)
	}
	dratRes, err := drat.Verify(f.NumVars, toDRATOrig(f.Clauses), res.DRATTrace, drat.Options{AllowDanglingDelete: false})
	if err != nil || !dratRes.Valid {
		t.Fatalf("drat.Verify failed with pure literal present: valid=%v err=%v", dratRes.Valid, err)
	}
}

