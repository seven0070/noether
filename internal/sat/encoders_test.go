package sat

import (
	"math"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"noether/internal/sat/rup"
)

func decodeColoring(n, colors int, model []bool) []int {
	col := make([]int, n+1)
	for i := 1; i <= n; i++ {
		found := -1
		for c := 0; c < colors; c++ {
			if model[colorVar(i, c, colors)] {
				if found >= 0 {
					panic("multiple colors assigned to same integer")
				}
				found = c
			}
		}
		if found < 0 {
			panic("no color assigned to integer")
		}
		col[i] = found
	}
	return col
}

func checkRadoModel(t *testing.T, n, colors, a, b, c, d int, distinct bool, model []bool) {
	t.Helper()
	col := decodeColoring(n, colors, model)
	for x := 1; x <= n; x++ {
		for y := 1; y <= n; y++ {
			lhs := a*x + b*y + d
			if c == 0 {
				if lhs != 0 {
					continue
				}
				for z := 1; z <= n; z++ {
					if distinct && (x == y || x == z || y == z) {
						continue
					}
					if col[x] == col[y] && col[y] == col[z] {
						t.Fatalf("monochromatic triple (%d,%d,%d) color %d", x, y, z, col[x])
					}
				}
				continue
			}
			if lhs%c != 0 {
				continue
			}
			z := lhs / c
			if z < 1 || z > n {
				continue
			}
			if distinct && (x == y || x == z || y == z) {
				continue
			}
			if col[x] == col[y] && col[y] == col[z] {
				t.Fatalf("monochromatic solution %d*%d+%d*%d+%d=%d*%d (color %d)", a, x, b, y, d, c, z, col[x])
			}
		}
	}
}

func checkVDWModel(t *testing.T, n int, ks []int, model []bool) {
	t.Helper()
	col := decodeColoring(n, len(ks), model)
	for c, k := range ks {
		if k <= 0 || k > n {
			continue
		}
		if k == 1 {
			for i := 1; i <= n; i++ {
				if col[i] == c {
					t.Fatalf("color %d forbidden on %d (k=1)", c, i)
				}
			}
			continue
		}
		for a := 1; a <= n; a++ {
			for step := 1; a+(k-1)*step <= n; step++ {
				allSame := true
				for j := 0; j < k; j++ {
					if col[a+j*step] != c {
						allSame = false
						break
					}
				}
				if allSame {
					t.Fatalf("monochromatic %d-AP starting at %d step %d color %d", k, a, step, c)
				}
			}
		}
	}
}

func assertSAT(t *testing.T, name string, f CNF) Result {
	t.Helper()
	start := time.Now()
	res := Solve(f, true)
	if res.Status != "SAT" {
		t.Fatalf("%s: expected SAT, got %s (conflicts=%d elapsed=%v)", name, res.Status, res.Conflicts, time.Since(start))
	}
	if err := rup.VerifyModel(f.NumVars, f.Clauses, res.Model); err != nil {
		t.Fatalf("%s: VerifyModel failed: %v", name, err)
	}
	t.Logf("%s: SAT verified in %v (vars=%d clauses=%d conflicts=%d)", name, time.Since(start), f.NumVars, len(f.Clauses), res.Conflicts)
	return res
}

func assertUNSAT(t *testing.T, name string, f CNF) Result {
	t.Helper()
	start := time.Now()
	res := Solve(f, true)
	if res.Status != "UNSAT" {
		t.Fatalf("%s: expected UNSAT, got %s (conflicts=%d elapsed=%v)", name, res.Status, res.Conflicts, time.Since(start))
	}
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("%s: VerifyUNSAT failed: %v", name, err)
	}
	t.Logf("%s: UNSAT RUP-verified in %v (vars=%d clauses=%d conflicts=%d rup=%d)", name, time.Since(start), f.NumVars, len(f.Clauses), res.Conflicts, len(res.RUPTrace))
	return res
}

func TestPHP(t *testing.T) {
	assertUNSAT(t, "PHP(4,3)", PHP(4, 3))
	assertSAT(t, "PHP(3,3)", PHP(3, 3))
	assertSAT(t, "PHP(0,3)", PHP(0, 3))
	assertUNSAT(t, "PHP(2,0)", PHP(2, 0))
}

func TestSchur(t *testing.T) {
	sym := SchurSymClauses(14, 3)
	if len(sym) != 1 || len(sym[0]) != 1 || sym[0][0] != rup.Lit(0, false) {
		t.Fatalf("unexpected SchurSymClauses: %v", sym)
	}
	if SchurSymClauses(0, 3) != nil || RadoSymClauses(3, 0) != nil {
		t.Fatal("expected nil sym clauses for zero n or colors")
	}

	// Classical Schur S(3) + 1 = 14
	r13 := assertSAT(t, "Schur(13,3)", SchurCNF(13, 3, false, false))
	checkRadoModel(t, 13, 3, 1, 1, 1, 0, false, r13.Model)
	assertUNSAT(t, "Schur(14,3)", SchurCNF(14, 3, false, false))

	// Weak Schur WS(3) + 1 = 24 (use wlogFirstZero=true if needed? test raw first!)
	r23 := assertSAT(t, "WeakSchur(23,3)", SchurCNF(23, 3, true, true))
	checkRadoModel(t, 23, 3, 1, 1, 1, 0, true, r23.Model)
	assertUNSAT(t, "WeakSchur(24,3)", SchurCNF(24, 3, true, true))

	// Verify wlogFirstZero adds unit clause [v_{1,0}]
	fNo := SchurCNF(5, 2, false, false)
	fYes := SchurCNF(5, 2, false, true)
	if len(fYes.Clauses) != len(fNo.Clauses)+1 {
		t.Fatalf("expected +1 clause for wlogFirstZero, got %d vs %d", len(fYes.Clauses), len(fNo.Clauses))
	}
	last := fYes.Clauses[len(fYes.Clauses)-1]
	if len(last) != 1 || last[0] != rup.Lit(0, false) {
		t.Fatalf("expected unit clause [v_{1,0}], got %v", last)
	}
}

func TestGeneralizedRado(t *testing.T) {
	cases := []struct {
		name           string
		colors         int
		a, b, c, d     int
		distinct       bool
		wlogFirstZero  bool
		threshold      int // M-1 SAT, M UNSAT
	}{
		{"WR3(x+y=z)", 3, 1, 1, 1, 0, true, true, 24},
		{"WR3(x+y=2z)", 3, 1, 1, 2, 0, true, true, 27},
		{"WR3(x+2y=3z)", 3, 1, 2, 3, 0, true, true, 29},
		{"R3(x+y=z)", 3, 1, 1, 1, 0, false, false, 14},
		{"R3(x+y=3z)", 3, 1, 1, 3, 0, false, true, 54},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			fSat, err := GeneralizedRadoCNF(tc.threshold-1, tc.colors, tc.a, tc.b, tc.c, tc.d, tc.distinct, tc.wlogFirstZero)
			if err != nil {
				t.Fatalf("build SAT CNF failed: %v", err)
			}
			resSat := assertSAT(t, tc.name+" SAT", fSat)
			checkRadoModel(t, tc.threshold-1, tc.colors, tc.a, tc.b, tc.c, tc.d, tc.distinct, resSat.Model)

			fUnsat, err := GeneralizedRadoCNF(tc.threshold, tc.colors, tc.a, tc.b, tc.c, tc.d, tc.distinct, tc.wlogFirstZero)
			if err != nil {
				t.Fatalf("build UNSAT CNF failed: %v", err)
			}
			assertUNSAT(t, tc.name+" UNSAT", fUnsat)
		})
	}

	// Overflow guards and invalid inputs.
	overflowCases := []struct {
		name         string
		n, colors    int
		a, b, c, d   int
	}{
		{"a*n overflow", 2, 2, math.MaxInt64, 1, 1, 0},
		{"b*n overflow", 2, 2, 1, math.MinInt64, 1, 0},
		{"a+b overflow", 1, 2, math.MaxInt64, 1, 1, 0},
		{"ab+d overflow", 1, 2, math.MaxInt64/2 + 1, math.MaxInt64/2 + 1, 1, 1},
		{"c*n overflow", 2, 2, 1, 1, math.MaxInt64, 0},
		{"negative n", -1, 3, 1, 1, 1, 0},
		{"negative colors", 3, -1, 1, 1, 1, 0},
	}
	for _, oc := range overflowCases {
		if _, err := GeneralizedRadoCNF(oc.n, oc.colors, oc.a, oc.b, oc.c, oc.d, false, false); err == nil {
			t.Fatalf("expected error for %s", oc.name)
		}
	}

	// Variable count overflow check.
	if _, err := GeneralizedRadoCNF(math.MaxInt32, 2, 1, 1, 1, 0, false, false); err == nil {
		t.Fatal("expected error for variable count overflow")
	}

	// Edge cases: n=0 SAT, colors=0 UNSAT, c=0.
	if f0, err := GeneralizedRadoCNF(0, 3, 1, 1, 1, 0, false, false); err != nil || f0.NumVars != 0 || len(f0.Clauses) != 0 {
		t.Fatalf("n=0 unexpected: %+v err=%v", f0, err)
	}
	if fc0, err := GeneralizedRadoCNF(3, 0, 1, 1, 1, 0, false, false); err != nil {
		t.Fatalf("colors=0 error: %v", err)
	} else {
		assertUNSAT(t, "Rado(colors=0)", fc0)
	}
	// x + y - 3 = 0*z => (x,y)=(1,2) with any z in 1..3 is forbidden.
	fcZero, err := GeneralizedRadoCNF(3, 1, 1, 1, 0, -3, true, false)
	if err != nil {
		t.Fatalf("c=0 error: %v", err)
	}
	assertUNSAT(t, "Rado(c=0)", fcZero)

	// Deduplication when a == b: x+y=z for n=4, colors=1 has only (1,1,2),(1,2,3),(1,3,4),(2,2,4) = 4 triples.
	fDedup, err := GeneralizedRadoCNF(4, 1, 1, 1, 1, 0, false, false)
	if err != nil {
		t.Fatalf("dedup test error: %v", err)
	}
	// 4 totality clauses + 0 uniqueness clauses + 4 forbidden clauses = 8.
	if len(fDedup.Clauses) != 8 {
		t.Fatalf("expected 8 clauses with a==b dedup, got %d", len(fDedup.Clauses))
	}
}

func TestGeneralizedRadoNoDuplicateClauses(t *testing.T) {
	cases := []struct {
		name       string
		n, colors  int
		a, b, c, d int
		distinct   bool
	}{
		{"wr3_1_2_2_n23", 23, 3, 1, 2, 2, 0, true},
		{"wr3_1_2_2_n24", 24, 3, 1, 2, 2, 0, true},
		{"wr3_1_3_2_n80", 80, 3, 1, 3, 2, 0, true},
		{"wr3_1_3_2_n81", 81, 3, 1, 3, 2, 0, true},
		{"wr3_1_3_3_n29", 29, 3, 1, 3, 3, 0, true},
		{"wr3_1_3_3_n30", 30, 3, 1, 3, 3, 0, true},
		{"wr3_2_3_3_n39", 39, 3, 2, 3, 3, 0, true},
		{"wr3_2_3_3_n40", 40, 3, 2, 3, 3, 0, true},
	}

	clauseKey := func(cl rup.Clause) [4]int32 {
		sorted := slices.Clone(cl)
		slices.Sort(sorted)
		k := [4]int32{int32(len(sorted)), -1, -1, -1}
		for i, l := range sorted {
			k[i+1] = l
		}
		return k
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f, err := GeneralizedRadoCNF(tc.n, tc.colors, tc.a, tc.b, tc.c, tc.d, tc.distinct, false)
			if err != nil {
				t.Fatalf("GeneralizedRadoCNF error: %v", err)
			}

			// Verify zero duplicate clauses (by canonical sorted literal set).
			seen := make(map[[4]int32]int, len(f.Clauses))
			for idx, cl := range f.Clauses {
				if len(cl) > 3 {
					t.Fatalf("unexpected clause width %d at %d", len(cl), idx)
				}
				k := clauseKey(cl)
				if prev, dup := seen[k]; dup {
					t.Fatalf("duplicate clause at index %d (first seen at %d): %v", idx, prev, cl)
				}
				seen[k] = idx
			}

			// Verify missing=0, extra=0 against brute-force expected clause set.
			expected := make(map[[4]int32]struct{})
			for i := 1; i <= tc.n; i++ {
				atLeast := make(rup.Clause, tc.colors)
				for col := 0; col < tc.colors; col++ {
					atLeast[col] = rup.Lit(colorVar(i, col, tc.colors), false)
				}
				expected[clauseKey(atLeast)] = struct{}{}
				for c1 := 0; c1 < tc.colors; c1++ {
					for c2 := c1 + 1; c2 < tc.colors; c2++ {
						expected[clauseKey(rup.Clause{
							rup.Lit(colorVar(i, c1, tc.colors), true),
							rup.Lit(colorVar(i, c2, tc.colors), true),
						})] = struct{}{}
					}
				}
			}
			for x := 1; x <= tc.n; x++ {
				for y := 1; y <= tc.n; y++ {
					lhs := tc.a*x + tc.b*y + tc.d
					if lhs%tc.c != 0 {
						continue
					}
					z := lhs / tc.c
					if z < 1 || z > tc.n {
						continue
					}
					if tc.distinct && (x == y || x == z || y == z) {
						continue
					}
					for col := 0; col < tc.colors; col++ {
						cl := rup.Clause{
							rup.Lit(colorVar(x, col, tc.colors), true),
							rup.Lit(colorVar(y, col, tc.colors), true),
							rup.Lit(colorVar(z, col, tc.colors), true),
						}
						expected[clauseKey(cl)] = struct{}{}
					}
				}
			}

			missing, extra := 0, 0
			for k := range expected {
				if _, ok := seen[k]; !ok {
					missing++
				}
			}
			for k := range seen {
				if _, ok := expected[k]; !ok {
					extra++
				}
			}
			if missing != 0 || extra != 0 {
				t.Fatalf("clause set mismatch: missing=%d extra=%d", missing, extra)
			}
		})
	}
}

func TestVanDerWaerden(t *testing.T) {
	// W(2,3) = 9
	r8 := assertSAT(t, "W(2,3) n=8", VanDerWaerdenCNF(8, 2, 3))
	checkVDWModel(t, 8, []int{3, 3}, r8.Model)
	assertUNSAT(t, "W(2,3) n=9", VanDerWaerdenCNF(9, 2, 3))

	asymCases := []struct {
		name      string
		ks        []int
		threshold int
	}{
		{"w(2;3,4)", []int{3, 4}, 18},
		{"W(2;3,6)", []int{3, 6}, 32},
		{"W(2;4,4)", []int{4, 4}, 35},
	}
	for _, tc := range asymCases {
		t.Run(tc.name, func(t *testing.T) {
			fSat := VanDerWaerdenAsymCNF(tc.threshold-1, tc.ks)
			resSat := assertSAT(t, tc.name+" SAT", fSat)
			checkVDWModel(t, tc.threshold-1, tc.ks, resSat.Model)

			fUnsat := VanDerWaerdenAsymCNF(tc.threshold, tc.ks)
			assertUNSAT(t, tc.name+" UNSAT", fUnsat)
		})
	}
}

func TestGraphColor(t *testing.T) {
	// K_4: 3-coloring UNSAT, 4-coloring SAT.
	k4 := [][2]int{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
	assertUNSAT(t, "K4 3-col", GraphColorCNF(4, k4, 3))
	rK4 := assertSAT(t, "K4 4-col", GraphColorCNF(4, k4, 4))
	for _, e := range k4 {
		cU, cV := -1, -1
		for c := 0; c < 4; c++ {
			if rK4.Model[e[0]*4+c] {
				cU = c
			}
			if rK4.Model[e[1]*4+c] {
				cV = c
			}
		}
		if cU == cV || cU < 0 || cV < 0 {
			t.Fatalf("invalid K4 coloring on edge %v: %d vs %d", e, cU, cV)
		}
	}

	// Petersen graph: 3-chromatic (2-col UNSAT, 3-col SAT).
	petersen := [][2]int{
		{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0},
		{5, 7}, {7, 9}, {9, 6}, {6, 8}, {8, 5},
		{0, 5}, {1, 6}, {2, 7}, {3, 8}, {4, 9},
	}
	assertUNSAT(t, "Petersen 2-col", GraphColorCNF(10, petersen, 2))
	rPet := assertSAT(t, "Petersen 3-col", GraphColorCNF(10, petersen, 3))
	for _, e := range petersen {
		cU, cV := -1, -1
		for c := 0; c < 3; c++ {
			if rPet.Model[e[0]*3+c] {
				cU = c
			}
			if rPet.Model[e[1]*3+c] {
				cV = c
			}
		}
		if cU == cV || cU < 0 || cV < 0 {
			t.Fatalf("invalid Petersen coloring on edge %v: %d vs %d", e, cU, cV)
		}
	}

	// Self-loop is UNSAT.
	assertUNSAT(t, "self-loop", GraphColorCNF(2, [][2]int{{0, 0}}, 3))

	// Out-of-bounds edge panics.
	didPanic := false
	func() {
		defer func() {
			if recover() != nil {
				didPanic = true
			}
		}()
		_ = GraphColorCNF(3, [][2]int{{0, 3}}, 2)
	}()
	if !didPanic {
		t.Fatal("expected panic for out-of-bounds edge in GraphColorCNF")
	}
}

func TestExportDIMACS(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "nested", "sub", "php43.cnf")
	orig := PHP(4, 3)

	if err := ExportDIMACS(orig, path); err != nil {
		t.Fatalf("ExportDIMACS failed: %v", err)
	}
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("ReadFile failed: %v", err)
	}
	parsed, err := ParseDIMACS(string(data))
	if err != nil {
		t.Fatalf("ParseDIMACS failed: %v", err)
	}
	if parsed.NumVars != orig.NumVars || len(parsed.Clauses) != len(orig.Clauses) {
		t.Fatalf("round-trip shape mismatch: got (%d,%d), want (%d,%d)", parsed.NumVars, len(parsed.Clauses), orig.NumVars, len(orig.Clauses))
	}
	for i := range orig.Clauses {
		if !slices.Equal(orig.Clauses[i], parsed.Clauses[i]) {
			t.Fatalf("clause %d mismatch: got %v want %v", i, parsed.Clauses[i], orig.Clauses[i])
		}
	}

	if err := ExportDIMACS(orig, ""); err == nil {
		t.Fatal("expected error for empty path")
	}
}
