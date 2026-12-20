package drat

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func lit(v int, neg bool) int32 {
	if neg {
		return int32(v<<1) | 1
	}
	return int32(v << 1)
}

// phpCNF builds PHP(pigeons, holes) using 0-indexed encoding matching sat/rup.
func phpCNF(pigeons, holes int) (int, [][]int32) {
	nv := pigeons * holes
	var cs [][]int32
	for p := range pigeons {
		c := make([]int32, holes)
		for h := range holes {
			c[h] = lit(p*holes+h, false)
		}
		cs = append(cs, c)
	}
	for h := range holes {
		for p1 := range pigeons {
			for p2 := p1 + 1; p2 < pigeons; p2++ {
				cs = append(cs, []int32{lit(p1*holes+h, true), lit(p2*holes+h, true)})
			}
		}
	}
	return nv, cs
}

// ramseyK6 builds K_6 2-coloring with no monochromatic K_3 (R(3,3)=6).
func ramseyK6() (int, [][]int32) {
	edge := func(i, j int) int {
		idx := 0
		for a := range 6 {
			for b := a + 1; b < 6; b++ {
				if a == i && b == j {
					return idx
				}
				idx++
			}
		}
		panic("bad edge")
	}
	var cs [][]int32
	for i := range 6 {
		for j := i + 1; j < 6; j++ {
			for k := j + 1; k < 6; k++ {
				e1, e2, e3 := edge(i, j), edge(i, k), edge(j, k)
				cs = append(cs, []int32{lit(e1, false), lit(e2, false), lit(e3, false)})
				cs = append(cs, []int32{lit(e1, true), lit(e2, true), lit(e3, true)})
			}
		}
	}
	return 15, cs
}

// miniCDCL derives a pure RUP UNSAT trace (with optional deletes) for small test CNFs.
func miniRUP(nv int, orig [][]int32) []Step {
	db := make([][]int32, len(orig))
	for i, c := range orig {
		db[i] = append([]int32(nil), c...)
	}
	assign := make([]int8, nv)
	var trail []int32
	var reason []int
	var levels []int
	dl := 0
	var steps []Step

	lv := func(l int32) int8 { return assign[l>>1] * (1 - 2*int8(l&1)) }
	enq := func(l int32, r int) bool {
		if v := lv(l); v != 0 {
			return v > 0
		}
		assign[l>>1] = 1 - 2*int8(l&1)
		trail = append(trail, l)
		reason = append(reason, r)
		levels = append(levels, dl)
		return true
	}
	bcp := func(qh int) int {
		for qh < len(trail) {
			qh++
			for cid, cl := range db {
				u, nu, sat := int32(0), 0, false
				for _, l := range cl {
					if v := lv(l); v > 0 {
						sat = true
						break
					} else if v == 0 {
						u, nu = l, nu+1
					}
				}
				if !sat && nu == 0 {
					return cid
				}
				if !sat && nu == 1 {
					if !enq(u, cid) {
						return cid
					}
				}
			}
		}
		return -1
	}
	for {
		confl := bcp(0)
		if confl >= 0 {
			if dl == 0 {
				steps = append(steps, Step{Clause: nil})
				return steps
			}
			// 1-UIP conflict analysis
			seen := make([]bool, nv)
			count := 0
			var learned []int32
			for _, l := range db[confl] {
				if !seen[l>>1] {
					seen[l>>1] = true
					lvl := -1
					for ti, tl := range trail {
						if tl>>1 == l>>1 {
							lvl = levels[ti]
							break
						}
					}
					if lvl == dl {
						count++
					} else if lvl > 0 {
						learned = append(learned, l)
					}
				}
			}
			ti := len(trail) - 1
			for {
				for !seen[trail[ti]>>1] {
					ti--
				}
				p := trail[ti]
				r := reason[ti]
				seen[p>>1] = false
				count--
				if count == 0 {
					learned = append([]int32{p ^ 1}, learned...)
					break
				}
				for _, l := range db[r] {
					if l>>1 != p>>1 && !seen[l>>1] {
						seen[l>>1] = true
						lvl := -1
						for j, tl := range trail {
							if tl>>1 == l>>1 {
								lvl = levels[j]
								break
							}
						}
						if lvl == dl {
							count++
						} else if lvl > 0 {
							learned = append(learned, l)
						}
					}
				}
				ti--
			}
			steps = append(steps, Step{Clause: learned})
			db = append(db, learned)
			bt := 0
			for _, l := range learned[1:] {
				for j, tl := range trail {
					if tl>>1 == l>>1 && levels[j] > bt {
						bt = levels[j]
					}
				}
			}
			for len(trail) > 0 && levels[len(trail)-1] > bt {
				last := trail[len(trail)-1]
				assign[last>>1] = 0
				trail = trail[:len(trail)-1]
				reason = reason[:len(reason)-1]
				levels = levels[:len(levels)-1]
			}
			dl = bt
			enq(learned[0], len(db)-1)
			continue
		}
		pick := -1
		for v := range nv {
			if assign[v] == 0 {
				pick = v
				break
			}
		}
		if pick < 0 {
			panic("unexpected SAT")
		}
		dl++
		enq(lit(pick, false), -1)
	}
}

func TestDIMACSValidAndRoundTrip(t *testing.T) {
	in := `
c header comment
p cnf 4 4

c clause comment
1 1 -2 0
3
  -4 0
0
%
garbage after eof marker
`
	nv, cs, err := ParseDIMACS(strings.NewReader(in), Options{})
	if err != nil {
		t.Fatalf("ParseDIMACS valid: %v", err)
	}
	if nv != 4 || len(cs) != 3 {
		t.Fatalf("got nv=%d clauses=%d, want 4, 3", nv, len(cs))
	}
	if len(cs[0]) != 2 || cs[0][0] != lit(0, false) || cs[0][1] != lit(1, true) {
		t.Fatalf("dedup mismatch: %v", cs[0])
	}
	if len(cs[2]) != 0 {
		t.Fatalf("expected empty clause, got %v", cs[2])
	}
	formatted := FormatDIMACS(nv, cs)
	nv2, cs2, err := ParseDIMACS(strings.NewReader(formatted), Options{})
	if err != nil || nv2 != nv || len(cs2) != len(cs) {
		t.Fatalf("round-trip failed: nv2=%d len=%d err=%v", nv2, len(cs2), err)
	}
}

func TestDIMACSMalformedAndOverflow(t *testing.T) {
	cases := []struct {
		name string
		in   string
		opts Options
	}{
		{"header_p_only", "p\n", Options{}},
		{"header_p_cnf_only", "p cnf\n", Options{}},
		{"header_p_cnf_missing_clauses", "p cnf 2\n", Options{}},
		{"header_p_cnf_padded_short", "  p   cnf   1  \n", Options{}},
		{"header_extra_field", "p cnf 1 1 9\n1 0\n", Options{}},
		{"missing_header", "1 2 0\n", Options{}},
		{"dup_header", "p cnf 2 1\np cnf 2 1\n1 0\n", Options{}},
		{"bad_header_type", "p sat 2 1\n1 0\n", Options{}},
		{"min_int64", "p cnf 2 1\n-9223372036854775808 0\n", Options{}},
		{"lit_oob", "p cnf 2 1\n3 0\n", Options{}},
		{"neg_lit_oob", "p cnf 2 1\n-3 0\n", Options{}},
		{"vars_too_large", "p cnf 1000001 0\n", Options{}},
		{"clauses_too_large", "p cnf 1 10000001\n", Options{}},
		{"unterminated", "p cnf 2 1\n1 2\n", Options{}},
		{"mid_clause_pct", "p cnf 2 1\n1 2 %\n", Options{}},
		{"non_int", "p cnf 2 1\nfoo 0\n", Options{}},
		{"opt_max_vars", "p cnf 5 1\n1 0\n", Options{MaxVars: 4}},
		{"opt_max_clauses", "p cnf 2 2\n1 0\n2 0\n", Options{MaxClauses: 1}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, _, err := ParseDIMACS(strings.NewReader(tc.in), tc.opts); err == nil {
				t.Fatalf("expected error for %s", tc.name)
			}
		})
	}
}

func TestDRATParseAndFormatRoundTrip(t *testing.T) {
	raw := "c comment\n1 -2 0\nd 1 -2 0\nd 0\n0\n"
	steps, err := ParseDRAT(strings.NewReader(raw), 3, Options{})
	if err != nil || len(steps) != 4 {
		t.Fatalf("ParseDRAT: len=%d err=%v", len(steps), err)
	}
	out := FormatDRAT(steps)
	steps2, err := ParseDRAT(strings.NewReader(out), 3, Options{})
	if err != nil || len(steps2) != len(steps) || !steps2[1].Delete || !steps2[2].Delete || len(steps2[2].Clause) != 0 {
		t.Fatalf("DRAT round-trip failed: %v err=%v", steps2, err)
	}
	for _, bad := range []string{"d d 0\n", "1 d 2 0\n", "1 2\n", "4 0\n", "-9223372036854775808 0\n"} {
		if _, err := ParseDRAT(strings.NewReader(bad), 3, Options{}); err == nil {
			t.Fatalf("expected parse error for %q", bad)
		}
	}
}

func TestDRATRUPPHP43AndRamseyR33(t *testing.T) {
	t.Run("PHP43", func(t *testing.T) {
		nv, cs := phpCNF(4, 3)
		steps := miniRUP(nv, cs)
		res, err := Verify(nv, cs, steps, Options{})
		if err != nil || !res.Valid || res.RUPSteps == 0 {
			t.Fatalf("PHP(4,3) verify failed: res=%+v err=%v", res, err)
		}
	})
	t.Run("R33_K6", func(t *testing.T) {
		nv, cs := ramseyK6()
		steps := miniRUP(nv, cs)
		res, err := Verify(nv, cs, steps, Options{})
		if err != nil || !res.Valid || res.RUPSteps == 0 {
			t.Fatalf("R(3,3) K_6 verify failed: res=%+v err=%v", res, err)
		}
	})
}

func TestDRATRATNonRUPAndTampered(t *testing.T) {
	// Vars: 0=p, 1=a, 2=b, 3=q (fresh pure var)
	// Clauses: (¬p ∨ b), (a ∨ b), plus PHP(4,3) shifted to vars 4..15 for terminal [].
	// Step C = (p ∨ a): NOT RUP (¬p, ¬a propagates b without conflict),
	// IS RAT on pivot p (only clause with ¬p is (¬p ∨ b); assuming ¬b conflicts with b!).
	nvPHP, php := phpCNF(4, 3)
	nv := 4 + nvPHP
	orig := [][]int32{
		{lit(0, true), lit(2, false)},  // ¬p ∨ b
		{lit(1, false), lit(2, false)}, // a ∨ b
	}
	for _, c := range php {
		sc := make([]int32, len(c))
		for i, l := range c {
			sc[i] = l + 8
		}
		orig = append(orig, sc)
	}
	ratStep := Step{Clause: []int32{lit(0, false), lit(1, false)}} // (p ∨ a)
	pureRAT := Step{Clause: []int32{lit(3, false)}}                // fresh pure literal q
	phpSteps := miniRUP(nvPHP, php)
	for i := range phpSteps {
		for j := range phpSteps[i].Clause {
			phpSteps[i].Clause[j] += 8
		}
	}
	all := append([]Step{ratStep, pureRAT}, phpSteps...)
	res, err := Verify(nv, orig, all, Options{})
	if err != nil || !res.Valid || res.RATSteps != 2 {
		t.Fatalf("expected 2 RAT steps valid, got res=%+v err=%v", res, err)
	}
	// Non-RAT clause (p ∨ a) fails when supporting clause (a ∨ b) is replaced by (¬a ∨ b).
	badOrig := [][]int32{
		{lit(0, true), lit(2, false)}, // ¬p ∨ b
		{lit(1, true), lit(2, false)}, // ¬a ∨ b (does NOT derive b under ¬p, ¬a)
	}
	if _, err := Verify(4, badOrig, []Step{ratStep, {Clause: nil}}, Options{}); err == nil {
		t.Fatalf("expected non-RAT step to be rejected")
	}
	// Tampered non-RUP/non-RAT clause in PHP(4,3).
	badSteps := append([]Step{{Clause: []int32{lit(0, false)}}}, phpSteps...)
	if _, err := Verify(nv, orig, badSteps, Options{}); err == nil {
		t.Fatalf("expected tampered step to be rejected")
	}
}

func TestDRATMultisetDuplicatesAndDanglingDeletes(t *testing.T) {
	// Duplicate clauses [x], [x] and [¬x]
	x, nx := lit(0, false), lit(0, true)
	orig := [][]int32{{x}, {x}, {nx}}
	// Delete [x] once -> second copy still keeps formula UNSAT.
	steps := []Step{{Delete: true, Clause: []int32{x}}, {Clause: nil}}
	res, err := Verify(1, orig, steps, Options{})
	if err != nil || !res.Valid || res.DelSteps != 1 {
		t.Fatalf("duplicate delete failed: res=%+v err=%v", res, err)
	}
	// Delete [x] twice -> formula becomes SAT, [] must fail!
	steps2 := []Step{{Delete: true, Clause: []int32{x}}, {Delete: true, Clause: []int32{x}}, {Clause: nil}}
	if _, err := Verify(1, orig, steps2, Options{}); err == nil {
		t.Fatalf("expected UNSAT proof to fail after deleting both copies of [x]")
	}
	// Dangling delete rejected by default, accepted with AllowDanglingDelete: true.
	dangling := []Step{{Delete: true, Clause: []int32{lit(1, false)}}, {Clause: nil}}
	if _, err := Verify(2, orig, dangling, Options{AllowDanglingDelete: false}); err == nil {
		t.Fatalf("expected dangling delete rejection")
	}
	if res, err := Verify(2, orig, dangling, Options{AllowDanglingDelete: true}); err != nil || !res.Valid {
		t.Fatalf("expected AllowDanglingDelete to succeed: res=%+v err=%v", res, err)
	}
	// Unit deletion soundness: add [y], [¬y, z], delete [y], verify [z] is NOT RUP.
	y, ny, z := lit(0, false), lit(0, true), lit(1, false)
	uOrig := [][]int32{{y}, {ny, z}}
	uSteps := []Step{{Delete: true, Clause: []int32{y}}, {Clause: []int32{z}}, {Clause: nil}}
	if _, err := Verify(2, uOrig, uSteps, Options{}); err == nil {
		t.Fatalf("expected unit deletion soundness failure")
	}
}

func TestDRATMissingAndDeletedEmptyClause(t *testing.T) {
	orig := [][]int32{{lit(0, false)}, {lit(0, true)}}
	if _, err := Verify(1, orig, nil, Options{}); err == nil {
		t.Fatalf("expected missing [] error")
	}
	// Empty clause added then deleted -> must reject!
	if _, err := Verify(1, orig, []Step{{Clause: nil}, {Delete: true, Clause: nil}}, Options{}); err == nil {
		t.Fatalf("expected deleted [] error")
	}
	// Even when orig already contains [], deleting emitted [] must reject!
	if _, err := Verify(1, [][]int32{{}}, []Step{{Clause: nil}, {Delete: true, Clause: nil}}, Options{}); err == nil {
		t.Fatalf("expected deleted terminal [] error even with [] in orig")
	}
	// Adding [] twice and deleting once keeps one active derived [].
	if res, err := Verify(1, orig, []Step{{Clause: nil}, {Clause: nil}, {Delete: true, Clause: nil}}, Options{}); err != nil || !res.Valid {
		t.Fatalf("expected duplicate [] with one delete to pass: %+v %v", res, err)
	}
}

func TestDRATBoundsTimeoutAndVerifyModel(t *testing.T) {
	nv, cs := phpCNF(4, 3)
	steps := miniRUP(nv, cs)
	if _, err := Verify(nv, cs, steps, Options{Deadline: time.Now().Add(-time.Second)}); err == nil {
		t.Fatalf("expected deadline error")
	}
	if _, err := Verify(nv, cs, steps, Options{MaxSteps: 1}); err == nil {
		t.Fatalf("expected MaxSteps error")
	}
	if _, err := Verify(nv, cs, steps, Options{MaxPropSteps: 1}); err == nil {
		t.Fatalf("expected MaxPropSteps error")
	}
	// VerifyModel
	satOrig := [][]int32{{lit(0, false), lit(1, true)}, {lit(1, false)}}
	if err := VerifyModel(2, satOrig, []bool{true, true}); err != nil {
		t.Fatalf("expected valid model: %v", err)
	}
	if err := VerifyModel(2, satOrig, []bool{false, false}); err == nil {
		t.Fatalf("expected unsatisfied model error")
	}
	if err := VerifyModel(2, satOrig, []bool{true}); err == nil {
		t.Fatalf("expected bad model length error")
	}
	if err := VerifyModel(2, [][]int32{{lit(5, false)}}, []bool{true, true}); err == nil {
		t.Fatalf("expected OOB literal error")
	}
}

func TestDRATLOCCeiling(t *testing.T) {
	total := 0
	for _, f := range []string{"contract.go", "drat.go"} {
		data, err := os.ReadFile(filepath.Join(".", f))
		if err != nil {
			t.Fatalf("read %s: %v", f, err)
		}
		total += bytes.Count(data, []byte{'\n'})
	}
	if total > 300 {
		t.Fatalf("internal/drat non-test LOC = %d > 300", total)
	}
}

func TestDRATRATLoopDeadline(t *testing.T) {
	// Construct a formula where step 1 is a valid RAT clause (p ∨ a) whose pivot ¬p
	// appears in >1024 distinct clauses with tautological resolvents (so BCP is never
	// invoked inside the RAT occurrence loop).
	const occCount = 1025
	nv := 2 + occCount
	p, a := lit(0, false), lit(1, false)
	orig := make([][]int32, 0, occCount)
	for k := range occCount {
		orig = append(orig, []int32{p ^ 1, a ^ 1, lit(2+k, false)})
	}
	steps := []Step{
		{Clause: []int32{p, p ^ 1}}, // tautology at i=0
		{Clause: []int32{p, a}},     // RAT at i=1 (i&1023 != 0)
		{Clause: nil},
	}
	// Without a deadline, step 1 passes RAT and fails only at the unprovable empty clause.
	if _, err := Verify(nv, orig, steps, Options{}); err == nil || !strings.Contains(err.Error(), "empty clause not RUP") {
		t.Fatalf("unexpected non-deadline error: %v", err)
	}
	// With an expired deadline, Verify aborts cleanly with a deadline error.
	if _, err := Verify(nv, orig, steps, Options{Deadline: time.Now().Add(-time.Second)}); err == nil || !strings.Contains(err.Error(), "deadline") {
		t.Fatalf("expected deadline error, got %v", err)
	}
}
