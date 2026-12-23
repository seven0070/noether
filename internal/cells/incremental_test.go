package cells

import (
	"encoding/json"
	"os"
	"reflect"
	"sort"
	"strings"
	"testing"

	"noether/internal/kernel"
)

func TestMain(m *testing.M) {
	os.Setenv("NOETHER_LEDGER", "off") // keep tests hermetic: no ledger reads/writes
	os.Exit(m.Run())
}

const meshSrc = `fn f(x: Int) -> Int { x + 1 }
fn g(x: Int) -> Int { f(x) * 2 }
fn h(x: Int) -> Int { x - 1 }
let a = g(3)
let b = h(3)
println(a)
println(b)
`

func mustFull(t *testing.T, src string) MeshReport {
	t.Helper()
	rep, err := AnalyzeIncremental(nil, "mem.noe", []byte(src))
	if err != nil {
		t.Fatalf("full analysis: %v", err)
	}
	return rep
}

func mustInc(t *testing.T, prev MeshReport, src string, cross bool) MeshReport {
	t.Helper()
	rep, err := AnalyzeIncremental(prev.Snapshot(), "mem.noe", []byte(src), IncrementalOptions{CrossCheck: cross})
	if err != nil {
		t.Fatalf("incremental analysis: %v", err)
	}
	return rep
}

func cellByName(t *testing.T, rep MeshReport, name string) Cell {
	t.Helper()
	for _, c := range rep.Cells {
		if c.Name == name {
			return c
		}
	}
	t.Fatalf("no cell named %q in %v", name, names(rep))
	return Cell{}
}

func names(rep MeshReport) []string {
	var out []string
	for _, c := range rep.Cells {
		out = append(out, c.Name)
	}
	return out
}

// signature = per-cell (name, status, code) used for incremental-vs-full equality.
func signature(rep MeshReport) []string {
	var out []string
	for _, c := range rep.Cells {
		name := c.Name
		if strings.HasPrefix(name, "expr@") {
			name = "expr" // statement names embed line numbers, which legitimately shift
		}
		out = append(out, name+"|"+string(c.Status)+"|"+c.Code)
	}
	out = append(out, "overall="+string(rep.OverallStatus))
	return out
}

func setOf(xs []string) map[string]bool {
	m := map[string]bool{}
	for _, x := range xs {
		m[x] = true
	}
	return m
}

func TestDependencyGraphFromASTReferences(t *testing.T) {
	rep := mustFull(t, meshSrc)
	want := map[string][]string{
		"f":       nil,
		"g":       {"f"},
		"h":       nil,
		"a":       {"g"},
		"b":       {"h"},
		"expr@L6": {"a"},
		"expr@L7": {"b"},
	}
	for name, deps := range want {
		c := cellByName(t, rep, name)
		if !reflect.DeepEqual(c.Deps, deps) && !(len(c.Deps) == 0 && len(deps) == 0) {
			t.Errorf("cell %s deps = %v, want %v", name, c.Deps, deps)
		}
	}
	wantWave := map[string]int{"f": 0, "h": 0, "g": 1, "b": 1, "a": 2, "expr@L6": 3, "expr@L7": 2}
	for name, w := range wantWave {
		if got := cellByName(t, rep, name).Wave; got != w {
			t.Errorf("cell %s wave = %d, want %d", name, got, w)
		}
	}
	// Topological wave ordering: every dependency sits in a strictly earlier wave.
	waveOf := map[string]int{}
	for _, c := range rep.Cells {
		waveOf[c.Name] = c.Wave
	}
	for _, c := range rep.Cells {
		for _, d := range c.Deps {
			if waveOf[d] >= c.Wave {
				t.Errorf("%s (wave %d) depends on %s (wave %d)", c.Name, c.Wave, d, waveOf[d])
			}
		}
	}
	if len(rep.Waves) != 4 || !setOf(rep.Waves[0])["f"] || !setOf(rep.Waves[0])["h"] {
		t.Errorf("unexpected wave layout: %v", rep.Waves)
	}
	if rep.OverallStatus != kernel.StatusChecked || rep.RefutedCells != 0 {
		t.Errorf("clean program should be CHECKED, got %s refuted=%d", rep.OverallStatus, rep.RefutedCells)
	}
}

func TestDependencyGraphIsScopeAware(t *testing.T) {
	src := "fn f(x: Int) -> Int { x + 1 }\n" +
		"fn shadow(f: Int) -> Int { f * 2 }\n" + // parameter f shadows fn f: NO edge
		"fn local(x: Int) -> Int {\n  let f = x\n  f + 1\n}\n" + // local let f shadows fn f
		"fn real(x: Int) -> Int { f(x) }\n"
	rep := mustFull(t, src)
	for _, n := range []string{"shadow", "local"} {
		if d := cellByName(t, rep, n).Deps; len(d) != 0 {
			t.Errorf("%s must not depend on f (shadowed), got %v", n, d)
		}
	}
	if d := cellByName(t, rep, "real").Deps; !reflect.DeepEqual(d, []string{"f"}) {
		t.Errorf("real deps = %v, want [f]", d)
	}
}

func TestMutualRecursionSharesWave(t *testing.T) {
	src := "fn even(n: Int) -> Bool { if n == 0 { true } else { odd(n - 1) } }\n" +
		"fn odd(n: Int) -> Bool { if n == 0 { false } else { even(n - 1) } }\n" +
		"let r = even(4)\n"
	rep := mustFull(t, src)
	e, o, r := cellByName(t, rep, "even"), cellByName(t, rep, "odd"), cellByName(t, rep, "r")
	if e.Wave != o.Wave || r.Wave <= e.Wave {
		t.Errorf("waves even=%d odd=%d r=%d: cycle members must share a wave and r must come after", e.Wave, o.Wave, r.Wave)
	}
}

func TestIncrementalEditDirtiesTransitiveDependentsOnly(t *testing.T) {
	prev := mustFull(t, meshSrc)
	if len(prev.DirtyCells) != prev.TotalCells || prev.CheckerRuns != 1 {
		t.Fatalf("first analysis should check everything once: dirty=%d total=%d runs=%d", len(prev.DirtyCells), prev.TotalCells, prev.CheckerRuns)
	}
	edited := strings.Replace(meshSrc, "x + 1", "x + 2", 1) // edit f only
	inc := mustInc(t, prev, edited, true)

	dirty, reused := setOf(inc.DirtyCells), setOf(inc.ReusedCells)
	for _, n := range []string{"f", "g", "a", "expr@L6"} {
		if !dirty[n] {
			t.Errorf("%s must be dirty after editing f; dirty=%v", n, inc.DirtyCells)
		}
	}
	for _, n := range []string{"h", "b", "expr@L7"} {
		if !reused[n] || dirty[n] {
			t.Errorf("unrelated %s must be reused; reused=%v dirty=%v", n, inc.ReusedCells, inc.DirtyCells)
		}
	}
	if inc.FullRecheck {
		t.Errorf("a body edit must not force a full recheck: %s", inc.FullRecheckReason)
	}
	if inc.LateDirty != 0 {
		t.Errorf("cross-check found %d stale reused cells", inc.LateDirty)
	}
	if !reflect.DeepEqual(signature(inc), signature(mustFull(t, edited))) {
		t.Errorf("incremental result differs from full analysis:\n inc=%v\nfull=%v", signature(inc), signature(mustFull(t, edited)))
	}
	// Only dirty cells + their dependency prelude reach the checker (f,g,a,println(a) + deps), not h/b.
	if inc.CheckedCells >= inc.TotalCells {
		t.Errorf("checker saw %d of %d cells; expected a strict subset", inc.CheckedCells, inc.TotalCells)
	}
}

func TestIncrementalEditOfLeafDoesNotDirtyDependencies(t *testing.T) {
	prev := mustFull(t, meshSrc)
	inc := mustInc(t, prev, strings.Replace(meshSrc, "let b = h(3)", "let b = h(4)", 1), true)
	if got := setOf(inc.DirtyCells); !got["b"] || !got["expr@L7"] || len(got) != 2 {
		t.Errorf("dirty = %v, want exactly b and println(b)", inc.DirtyCells)
	}
	if !setOf(inc.ReusedCells)["h"] || !setOf(inc.ReusedCells)["f"] {
		t.Errorf("dependencies/unrelated must be reused: %v", inc.ReusedCells)
	}
}

func TestIncrementalWhitespaceAndCommentEditsReuseEverything(t *testing.T) {
	prev := mustFull(t, meshSrc)
	noisy := "// a comment\n\n" + strings.ReplaceAll(meshSrc, "x + 1", "x   +   1") + "\n// trailing\n"
	inc := mustInc(t, prev, noisy, true)
	if len(inc.DirtyCells) != 0 {
		t.Errorf("cosmetic edits must not dirty any cell, dirty=%v", inc.DirtyCells)
	}
	if inc.CheckerRuns != 1 { // only the cross-check run; the incremental path itself ran no checker
		t.Errorf("checker runs = %d (1 expected: cross-check only)", inc.CheckerRuns)
	}
	if len(inc.ReusedCells) != prev.TotalCells {
		t.Errorf("reused %d of %d", len(inc.ReusedCells), prev.TotalCells)
	}
	noCross := mustInc(t, prev, noisy, false)
	if noCross.CheckerRuns != 0 || noCross.CheckedCells != 0 {
		t.Errorf("pure reuse must not invoke the checker: runs=%d checked=%d", noCross.CheckerRuns, noCross.CheckedCells)
	}
	if !reflect.DeepEqual(signature(noCross), signature(prev)) {
		t.Errorf("reused signature drifted: %v vs %v", signature(noCross), signature(prev))
	}
}

func TestContentHashIsNormalizedAST(t *testing.T) {
	a := cellByName(t, mustFull(t, "fn f(x: Int) -> Int { x + 1 }\n"), "f").ContentHash
	b := cellByName(t, mustFull(t, "// doc\nfn   f( x : Int )->Int {\n   x+1\n}\n"), "f").ContentHash
	c := cellByName(t, mustFull(t, "fn f(x: Int) -> Int { x + 2 }\n"), "f").ContentHash
	if a == "" || a != b {
		t.Errorf("hash must ignore whitespace/comments: %q vs %q", a, b)
	}
	if a == c {
		t.Errorf("hash must change when the AST changes")
	}
}

const unitSrc = `let a = 10 [m]
let b = 5 [s]
let c = a + 1 [m]
let d = c
let u = 7
println(u)
println(d)
`

func TestMonotoneRefutedPropagationIncremental(t *testing.T) {
	prev := mustFull(t, unitSrc)
	if prev.OverallStatus != kernel.StatusChecked || prev.RefutedCells != 0 {
		t.Fatalf("baseline should be clean: %v", signature(prev))
	}
	// Introduce a unit mismatch in c: c REFUTED, d (depends on c) and println(d) inherit; u/println(u) stay CHECKED.
	bad := strings.Replace(unitSrc, "let c = a + 1 [m]", "let c = a + b", 1)
	inc := mustInc(t, prev, bad, true)
	if inc.OverallStatus != kernel.StatusRefuted {
		t.Fatalf("a single REFUTED cell must dominate overall, got %s: %v", inc.OverallStatus, signature(inc))
	}
	if cellByName(t, inc, "c").Code == "" || cellByName(t, inc, "c").Status != kernel.StatusRefuted {
		t.Errorf("c should be the root-cause REFUTED cell: %+v", cellByName(t, inc, "c"))
	}
	if cellByName(t, inc, "d").Status != kernel.StatusRefuted || cellByName(t, inc, "d").Code != "" {
		t.Errorf("d must inherit REFUTED without its own error code: %+v", cellByName(t, inc, "d"))
	}
	if cellByName(t, inc, "expr@L7").Status != kernel.StatusRefuted {
		t.Errorf("println(d) must inherit REFUTED transitively")
	}
	if cellByName(t, inc, "u").Status != kernel.StatusChecked || cellByName(t, inc, "expr@L6").Status != kernel.StatusChecked {
		t.Errorf("independent cells must stay CHECKED")
	}
	if !setOf(inc.ReusedCells)["u"] || !setOf(inc.ReusedCells)["a"] || !setOf(inc.ReusedCells)["b"] {
		t.Errorf("independent cells must be reused: %v", inc.ReusedCells)
	}
	if !reflect.DeepEqual(signature(inc), signature(mustFull(t, bad))) || inc.LateDirty != 0 {
		t.Errorf("incremental != full:\n%v\n%v (late=%d)", signature(inc), signature(mustFull(t, bad)), inc.LateDirty)
	}

	// Edit an UNRELATED cell while the file is refuted: REFUTED must persist (reused from cache).
	still := mustInc(t, inc, strings.Replace(bad, "let u = 7", "let u = 8", 1), true)
	if still.OverallStatus != kernel.StatusRefuted || cellByName(t, still, "c").Status != kernel.StatusRefuted {
		t.Errorf("REFUTED must survive unrelated edits: %v", signature(still))
	}
	if !setOf(still.ReusedCells)["c"] {
		t.Errorf("refuted c is unchanged and should be reused from cache: %v", still.ReusedCells)
	}

	// Repair c: the REFUTED status must clear for c, d and println(d) and overall returns to CHECKED.
	fixed := mustInc(t, still, unitSrc, true)
	if fixed.OverallStatus != kernel.StatusChecked || fixed.RefutedCells != 0 {
		t.Errorf("repair should clear REFUTED: %v", signature(fixed))
	}
}

func TestTheoremDoesNotMaskRefutedCell(t *testing.T) {
	src := "let a = 10 [m]\nlet b = 5 [s]\nlet c = a + b\ntheorem t(x: Int) { x + 0 == x }\n"
	rep := mustFull(t, src)
	if rep.OverallStatus != kernel.StatusRefuted {
		t.Fatalf("PROVED theorem must not mask REFUTED cell: %v", signature(rep))
	}
}

func TestGlobalContextChangeForcesFullRecheck(t *testing.T) {
	prev := mustFull(t, meshSrc)
	inc := mustInc(t, prev, "type Pair = { a: Int, b: Int }\n"+meshSrc, true)
	if !inc.FullRecheck || len(inc.ReusedCells) != 0 {
		t.Errorf("adding a type declaration must invalidate everything: full=%v reused=%v", inc.FullRecheck, inc.ReusedCells)
	}
	if !reflect.DeepEqual(signature(inc)[1:], signature(mustFull(t, "type Pair = { a: Int, b: Int }\n"+meshSrc))[1:]) {
		t.Errorf("full recheck result drifted")
	}
}

func TestRemovedDefinitionDirtiesItsReferencers(t *testing.T) {
	prev := mustFull(t, meshSrc)
	// delete fn h entirely: b and println(b) now reference an undefined name.
	removed := strings.Replace(meshSrc, "fn h(x: Int) -> Int { x - 1 }\n", "", 1)
	inc := mustInc(t, prev, removed, true)
	if !setOf(inc.DirtyCells)["b"] {
		t.Errorf("b referenced removed fn h and must be re-checked: dirty=%v", inc.DirtyCells)
	}
	if inc.OverallStatus != kernel.StatusRefuted || inc.LateDirty != 0 {
		t.Errorf("undefined reference must be REFUTED (late=%d): %v", inc.LateDirty, signature(inc))
	}
	if !reflect.DeepEqual(signature(inc), signature(mustFull(t, removed))) {
		t.Errorf("incremental != full after deletion")
	}
}

func TestUnparsableSourceThenRecovery(t *testing.T) {
	prev := mustFull(t, meshSrc)
	broken := mustInc(t, prev, "let x = (1 + 2\nprintln(x)\n", false)
	if broken.OverallStatus != kernel.StatusRefuted || broken.Parsed {
		t.Fatalf("syntax error must be REFUTED and unparsed: %+v", broken)
	}
	rec := mustInc(t, broken, meshSrc, true)
	if !rec.FullRecheck || rec.OverallStatus != kernel.StatusChecked {
		t.Errorf("recovery after unusable snapshot must be a full recheck: %+v", rec.FullRecheckReason)
	}
}

func TestIncrementalMatchesFullOnEditChain(t *testing.T) {
	variants := []string{
		meshSrc,
		strings.Replace(meshSrc, "f(x) * 2", "f(x) * 3", 1),
		strings.Replace(meshSrc, "let a = g(3)", "let a = g(3) + h(1)", 1), // new edge a -> h
		strings.Replace(meshSrc, "let a = g(3)", "let a = g(3) + zzz", 1),  // undefined
		meshSrc,
		strings.Replace(meshSrc, "println(a)\n", "", 1), // delete a stmt
		strings.Replace(meshSrc, "fn h(x: Int) -> Int { x - 1 }", "fn h(x: Int) -> Int { x - 1 }\nfn extra(y: Int) -> Int { h(y) }", 1),
		"let q = 1\n" + meshSrc, // insert at top, shifts every line
	}
	cur := mustFull(t, variants[0])
	for i := 1; i < len(variants); i++ {
		inc := mustInc(t, cur, variants[i], true)
		if inc.LateDirty != 0 {
			t.Errorf("variant %d: cross-check found %d stale reused cells (dependency tracking unsound)", i, inc.LateDirty)
		}
		full := mustFull(t, variants[i])
		if a, b := signature(inc), signature(full); !reflect.DeepEqual(a, b) {
			t.Errorf("variant %d: incremental != full\n inc=%v\nfull=%v", i, a, b)
		}
		cur = inc
	}
}

func TestSnapshotJSONRoundTrip(t *testing.T) {
	rep := mustFull(t, meshSrc)
	raw, err := json.Marshal(rep.Snapshot())
	if err != nil {
		t.Fatal(err)
	}
	var snap Snapshot
	if err := json.Unmarshal(raw, &snap); err != nil {
		t.Fatal(err)
	}
	inc, err := AnalyzeIncremental(&snap, "mem.noe", []byte(meshSrc))
	if err != nil {
		t.Fatal(err)
	}
	if len(inc.DirtyCells) != 0 || inc.CheckerRuns != 0 {
		t.Errorf("identical source from a persisted snapshot must reuse everything: dirty=%v runs=%d", inc.DirtyCells, inc.CheckerRuns)
	}
	keys := []string{}
	for _, c := range snap.Cells {
		keys = append(keys, c.Key)
	}
	sort.Strings(keys)
	if len(keys) == 0 || keys[0] == "" {
		t.Errorf("snapshot cells need stable keys: %v", keys)
	}
}
