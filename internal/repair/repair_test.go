package repair

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"noether/internal/kernel"
)

const keplerFile = "../../testdata/fail/01_unit_mismatch_kepler.noe"

func TestMain(m *testing.M) {
	os.Setenv("NOETHER_LEDGER", "off")
	os.Exit(m.Run())
}

var (
	binOnce sync.Once
	binPath string
	binErr  string
)

// testBin returns a noether binary: bin/noether if present, else a temp build of ./cmd/noether
// (CGO_ENABLED=0, stdlib only). Tests that need the run/VC stage skip when neither is possible.
func testBin(t *testing.T) string {
	t.Helper()
	binOnce.Do(func() {
		if p := locateNoether("", "."); p != "" {
			binPath = p
			return
		}
		dir, err := os.MkdirTemp("", "noether-test-bin-*")
		if err != nil {
			binErr = err.Error()
			return
		}
		out := filepath.Join(dir, "noether")
		cmd := exec.Command("go", "build", "-o", out, "./cmd/noether")
		cmd.Dir = "../.."
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
		if b, err := cmd.CombinedOutput(); err != nil {
			binErr = err.Error() + ": " + string(b)
			return
		}
		binPath = out
	})
	if binPath == "" {
		t.Skipf("no noether binary available: %s", binErr)
	}
	return binPath
}

func writeTemp(t *testing.T, name, src string) string {
	t.Helper()
	p := filepath.Join(t.TempDir(), name)
	if err := os.WriteFile(p, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func readFile(t *testing.T, p string) string {
	t.Helper()
	b, err := os.ReadFile(p)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func attempt(t *testing.T, src string, opts Options) (Result, string) {
	t.Helper()
	opts.NoetherBin = testBin(t)
	p := writeTemp(t, "case.noe", src)
	res, err := AttemptWith(p, opts)
	if err != nil {
		t.Fatalf("AttemptWith: %v", err)
	}
	if got := readFile(t, p); got != src && !opts.Apply {
		t.Fatalf("dry run mutated the original file:\n%s", got)
	}
	return res, p
}

func wantRepaired(t *testing.T, res Result) {
	t.Helper()
	if !res.Repaired || res.Verdict != VerdictRepaired {
		t.Fatalf("expected REPAIRED, got verdict=%s repaired=%v refusals=%v remaining=%v rounds=%+v", res.Verdict, res.Repaired, res.Refusals, res.Remaining, res.Rounds)
	}
	if res.BeforeStatus != kernel.StatusRefuted || res.AfterStatus != kernel.StatusChecked || res.AfterRefuted != 0 {
		t.Fatalf("status transition: before=%s(%d) after=%s(%d), want REFUTED -> CHECKED(0)", res.BeforeStatus, res.BeforeRefuted, res.AfterStatus, res.AfterRefuted)
	}
	if !res.GuardOK {
		t.Fatalf("soundness guard must be intact")
	}
}

func wantRefused(t *testing.T, res Result, src string, p string, needle string) {
	t.Helper()
	if res.Repaired || res.Verdict != VerdictUnrepairable {
		t.Fatalf("expected UNREPAIRABLE, got verdict=%s repaired=%v patched=%q", res.Verdict, res.Repaired, res.PatchedSource)
	}
	if res.AfterStatus != kernel.StatusRefuted || res.BeforeStatus != kernel.StatusRefuted {
		t.Fatalf("a refused repair must stay REFUTED, got before=%s after=%s", res.BeforeStatus, res.AfterStatus)
	}
	if res.PatchedSource != "" || res.Applied {
		t.Fatalf("nothing may be offered or written for an unrepairable file")
	}
	if needle != "" && !strings.Contains(strings.Join(res.Refusals, "\n"), needle) {
		t.Fatalf("refusals %v should mention %q", res.Refusals, needle)
	}
	if got := readFile(t, p); got != src {
		t.Fatalf("original file was modified:\n%s", got)
	}
}

// ---- Class 1: dimensional mismatch ------------------------------------------------

func TestAutoRepairKeplerDimensionMismatch(t *testing.T) {
	// Real failing test file in Noether: missing mass factor m in gravitational potential energy.
	orig := readFile(t, keplerFile)
	res, err := Attempt(keplerFile)
	if err != nil {
		t.Fatalf("Attempt failed: %v", err)
	}
	wantRepaired(t, res)
	if len(res.Patches) != 1 || res.Patches[0].Class != "dim-mismatch" {
		t.Fatalf("patches: %+v", res.Patches)
	}
	if !strings.Contains(res.NewLine, "0.5 * m * v^2 - m * G * M / r") {
		t.Fatalf("expected the physically correct fix (- m * G * M / r), got %q", res.NewLine)
	}
	if readFile(t, keplerFile) != orig {
		t.Fatalf("Attempt must be a dry run and leave testdata untouched")
	}
}

func TestDimFactorInferenceFromInScopeUnits(t *testing.T) {
	src := "let a: Qty[L] = 1.0 [m]\nlet t: Qty[T] = 2.0 [s]\nlet v: Qty[L/T] = 3.0 [m/s]\nlet b = a + t\nprintln(b)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if !strings.Contains(res.PatchedSource, "a + v * t") {
		t.Fatalf("expected inferred velocity factor, got:\n%s", res.PatchedSource)
	}
}

func TestDimMismatchWithNoInScopeFactorIsRefused(t *testing.T) {
	src := "let a: Qty[L] = 1.0 [m]\nlet t: Qty[T] = 2.0 [s]\nlet b = a + t\n"
	res, p := attempt(t, src, Options{})
	wantRefused(t, res, src, p, "E_DIM_MISMATCH")
}

// ---- Class 2: undefined identifier ---------------------------------------------------

func TestMisspelledIdentifierRepairedByLevenshtein(t *testing.T) {
	src := "let mass: Qty[M] = 2.0 [kg]\nlet g: Qty[L/T^2] = 9.8 [m/s^2]\nlet h: Qty[L] = 3.0 [m]\nlet e = mas * g * h\nprintln(e)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if res.Patches[0].Class != "undefined-identifier" || !strings.Contains(res.PatchedSource, "let e = mass * g * h") {
		t.Fatalf("unexpected repair: %+v\n%s", res.Patches, res.PatchedSource)
	}
}

func TestAmbiguousIdentifierIsNotGuessed(t *testing.T) {
	src := "let mass: Qty[M] = 2.0 [kg]\nlet mask: Qty[M] = 3.0 [kg]\nlet e = mas + mass\n"
	res, p := attempt(t, src, Options{})
	wantRefused(t, res, src, p, "AMBIGUOUS")
}

func TestWrongCandidateIsRolledBack(t *testing.T) {
	// mas -> mat introduces a NEW dimension error and must be rolled back; mas -> mass verifies.
	src := "let mass: Qty[M] = 2.0 [kg]\nlet mat: Qty[L] = 1.0 [m]\nlet e = mas + mass\nprintln(e)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if !strings.Contains(res.PatchedSource, "let e = mass + mass") {
		t.Fatalf("wrong repair:\n%s", res.PatchedSource)
	}
	rolled := strings.Join(res.Rounds[0].RolledBack, "\n")
	if !strings.Contains(rolled, "mat") || !strings.Contains(rolled, "introduced new error") {
		t.Fatalf("mat candidate should have been rolled back for introducing an error, got %q", rolled)
	}
}

// ---- Class 3: syntax --------------------------------------------------------------------

func TestMissingClosingParenRepaired(t *testing.T) {
	src := "let x = (1 + 2\nprintln(x)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if res.Patches[0].Class != "missing-delimiter" || !strings.HasPrefix(res.PatchedSource, "let x = (1 + 2)\n") {
		t.Fatalf("unexpected: %+v\n%s", res.Patches, res.PatchedSource)
	}
}

func TestMissingClosingBraceAtEOFRepaired(t *testing.T) {
	src := "fn f(x: Int) -> Int {\n  x + 1\n\nprintln(f(1))\n"
	// closing brace position inside the file is ambiguous -> must refuse...
	res, p := attempt(t, src, Options{})
	wantRefused(t, res, src, p, "")
	// ...but a brace missing exactly at EOF is unambiguous.
	src2 := "fn f(x: Int) -> Int {\n  x + 1\n"
	res2, _ := attempt(t, src2, Options{})
	wantRepaired(t, res2)
	if !strings.Contains(res2.PatchedSource, "x + 1\n}") {
		t.Fatalf("unexpected:\n%s", res2.PatchedSource)
	}
}

func TestDoubledOperatorRepairedMixedOperatorRefused(t *testing.T) {
	res, _ := attempt(t, "let x = 3 + + 4\nprintln(x)\n", Options{})
	wantRepaired(t, res)
	if !strings.Contains(res.PatchedSource, "let x = 3 + 4") || res.Patches[0].Class != "doubled-operator" {
		t.Fatalf("unexpected:\n%s %+v", res.PatchedSource, res.Patches)
	}
	// "+*" could mean either operator: refuse rather than guess.
	src := "fn f(a: Int) -> Int { a +* 2 }\nprintln(f(1))\n"
	res2, p := attempt(t, src, Options{})
	wantRefused(t, res2, src, p, "E_PARSE")
}

func TestLosslessTypeWideningRepaired(t *testing.T) {
	res, _ := attempt(t, "let x: Int = 1.5\nprintln(x)\n", Options{})
	wantRepaired(t, res)
	if res.Patches[0].Class != "type-widen" || !strings.Contains(res.PatchedSource, "let x: Rat = 1.5") {
		t.Fatalf("unexpected:\n%s %+v", res.PatchedSource, res.Patches)
	}
}

func TestDivisionByZeroIsNotPapered(t *testing.T) {
	src := "let x = 4 / 0\nprintln(x)\n"
	res, p := attempt(t, src, Options{})
	wantRefused(t, res, src, p, "division by zero")
}

// ---- Class 4: multi-error, multi-round ---------------------------------------------------------

const multiSrc = "let m: Qty[M] = 1.0 [kg]\n" +
	"let v: Qty[L/T] = 10.0 [m/s]\n" +
	"let G: Qty[L^3/(M*T^2)] = 6.674e-11 [m^3/(kg*s^2)]\n" +
	"let M: Qty[M] = 5.972e24 [kg]\n" +
	"let r: Qty[L] = 6.371e6 [m]\n" +
	"let g: Qty[L/T^2] = 9.8 [m/s^2]\n" +
	"let h: Qty[L] = 3.0 [m]\n" +
	"let E = 0.5 * m * v^2 - G * M / r\n" + // error 1: Kepler missing mass factor
	"let U = m * g * hh\n" + // error 2: misspelled identifier
	"println(E)\nprintln(U)\n"

func TestMultiErrorFileRepairedAcrossTwoRounds(t *testing.T) {
	res, _ := attempt(t, multiSrc, Options{})
	wantRepaired(t, res)
	if len(res.Patches) != 2 || len(res.Rounds) != 2 {
		t.Fatalf("expected exactly 2 rounds/patches, got %d/%d: %+v", len(res.Rounds), len(res.Patches), res.Rounds)
	}
	if res.Patches[0].Class != "dim-mismatch" || res.Patches[1].Class != "undefined-identifier" {
		t.Fatalf("classes: %s, %s", res.Patches[0].Class, res.Patches[1].Class)
	}
	for _, rd := range res.Rounds {
		if rd.Accepted == nil || rd.ErrorsAfter >= rd.ErrorsBefore {
			t.Fatalf("each round must strictly reduce errors: %+v", rd)
		}
	}
	if !strings.Contains(res.PatchedSource, "- m * G * M / r") || !strings.Contains(res.PatchedSource, "m * g * h\n") {
		t.Fatalf("patched source wrong:\n%s", res.PatchedSource)
	}
	// exactly the two broken lines changed
	a, b := strings.Split(multiSrc, "\n"), strings.Split(res.PatchedSource, "\n")
	diff := 0
	for i := range a {
		if a[i] != b[i] {
			diff++
		}
	}
	if len(a) != len(b) || diff != 2 {
		t.Fatalf("expected exactly 2 changed lines, got %d", diff)
	}
}

func TestSyntaxErrorMasksLaterErrorsThenBothRepaired(t *testing.T) {
	// round 1 fixes the paren (unmasking the undefined name), round 2 fixes the name.
	src := "let mass: Qty[M] = 2.0 [kg]\nlet x = (mass * 2.0\nlet y = masss * 1.0\nprintln(x)\nprintln(y)\n"
	res, _ := attempt(t, src, Options{})
	wantRepaired(t, res)
	if len(res.Patches) != 2 || res.Patches[0].Class != "missing-delimiter" || res.Patches[1].Class != "undefined-identifier" {
		t.Fatalf("patches: %+v", res.Patches)
	}
}

func TestMaxRoundsBoundsTheLoopAndKeepsFileRefuted(t *testing.T) {
	res, p := attempt(t, multiSrc, Options{MaxRounds: 1, Apply: true})
	if res.Repaired || res.Verdict != VerdictUnrepairable || res.AfterStatus != kernel.StatusRefuted || res.Applied {
		t.Fatalf("one round cannot fix two errors: %+v", res)
	}
	if len(res.Rounds) != 1 || !strings.Contains(res.Rounds[0].Note, "round limit") {
		t.Fatalf("rounds: %+v", res.Rounds)
	}
	if readFile(t, p) != multiSrc {
		t.Fatalf("partial progress must never be written to the original")
	}
}

// ---- HARD SOUNDNESS GUARD -----------------------------------------------------------------------

func TestSoundnessGuardFalseAssertIsNeverWeakened(t *testing.T) {
	src := "assert(1 == 2)\nprintln(1)\n"
	res, p := attempt(t, src, Options{Apply: true})
	wantRefused(t, res, src, p, "protected")
	if len(res.Patches) != 0 {
		t.Fatalf("no patch may be produced: %+v", res.Patches)
	}
}

func TestSoundnessGuardFalseAssertEqNotEdited(t *testing.T) {
	src := "let x: Int = 2\nassert_eq(x, 3)\n"
	res, p := attempt(t, src, Options{Apply: true})
	wantRefused(t, res, src, p, "protected")
}

func TestSoundnessGuardFalseTheoremIsNeverWeakened(t *testing.T) {
	src := "theorem t { 1 == 2 } by decide;\n"
	res, p := attempt(t, src, Options{Apply: true})
	wantRefused(t, res, src, p, "protected")
}

func TestSoundnessGuardDoesNotRenameInsideSpecifications(t *testing.T) {
	// A Levenshtein match exists, but the typo lives inside an assert / theorem: refuse.
	src := "let mass: Qty[M] = 2.0 [kg]\nassert(mas == mass)\n"
	res, p := attempt(t, src, Options{Apply: true})
	wantRefused(t, res, src, p, "protected")

	src2 := "theorem t(x: Int) { x + 0 == xx } by decide;\n"
	res2, p2 := attempt(t, src2, Options{Apply: true})
	wantRefused(t, res2, src2, p2, "protected")
}

func TestSoundnessGuardFixableErrorPlusFalseAssert(t *testing.T) {
	// The dimension error is fixable, but once fixed the false assert surfaces. The file must end up
	// UNREPAIRABLE (REFUTED), the assert untouched, and nothing written even with Apply.
	src := "let a: Qty[L] = 1.0 [m]\nlet t: Qty[T] = 2.0 [s]\nlet v: Qty[L/T] = 3.0 [m/s]\nlet b = a + t\nassert(1 == 2)\n"
	res, p := attempt(t, src, Options{Apply: true})
	wantRefused(t, res, src, p, "protected")
	if len(res.Rounds) == 0 || res.Rounds[0].Accepted == nil {
		t.Fatalf("the genuine dimension fix should still have been explored in round 1: %+v", res.Rounds)
	}
}

func TestSoundnessGuardRejectsCandidatesThatTouchProtectedText(t *testing.T) {
	before := strings.Split("let a = 1\nassert(a == 1)\n", "\n")
	after := strings.Split("let a = 1\nassert(a == 2)\n", "\n")
	if equalStrings(protectedFragments(before), protectedFragments(after)) {
		t.Fatalf("changing an assert expectation must change the protected fragments")
	}
	if !equalStrings(protectedFragments(before), protectedFragments(strings.Split("let   a = 2\nassert(a  ==  1)\n", "\n"))) {
		t.Fatalf("whitespace-only differences are not semantic edits")
	}
}

func TestProtectedRegionDetection(t *testing.T) {
	src := strings.Split("let a = 1\n"+ // 1
		"theorem t(x: Int)\n  requires x > 0 {\n  x + 1 > x\n} by decide;\n"+ // 2-5
		"fn f(x: Int) -> Int\n  ensures result > x\n{ x + 1 }\n"+ // 6-8 (ensures on 7)
		"assert_eq(\n  f(1),\n  2\n)\n"+ // 9-12
		"println(\"assert(1 == 2)\") // assert(x)\n", "\n") // 13: only a string/comment mention
	prot := protectedLines(src)
	for _, l := range []int{2, 3, 4, 5, 7, 9, 10, 11, 12} {
		if !prot[l] {
			t.Errorf("line %d should be protected", l)
		}
	}
	for _, l := range []int{1, 6, 8, 13} {
		if prot[l] {
			t.Errorf("line %d must not be protected", l)
		}
	}
}

// ---- Apply semantics ----------------------------------------------------------------------------------

func TestApplyWritesOnlyAfterVerifiedRepair(t *testing.T) {
	src := "let x = (1 + 2\nprintln(x)\n"
	res, p := attempt(t, src, Options{Apply: true})
	wantRepaired(t, res)
	if !res.Applied || readFile(t, p) != res.PatchedSource || readFile(t, p) == src {
		t.Fatalf("Apply should write the verified patch: applied=%v", res.Applied)
	}
	// repaired file now verifies clean and a second attempt is a no-op
	again, err := AttemptWith(p, Options{NoetherBin: testBin(t)})
	if err != nil || again.Verdict != VerdictClean || again.Repaired {
		t.Fatalf("repaired file should be CLEAN: %+v %v", again, err)
	}
	if info, _ := os.Stat(p); info.Mode().Perm() != 0o644 {
		t.Fatalf("file mode must be preserved, got %v", info.Mode().Perm())
	}
}

func TestDryRunNeverWrites(t *testing.T) {
	src := "let x = (1 + 2\nprintln(x)\n"
	res, p := attempt(t, src, Options{})
	wantRepaired(t, res)
	if res.Applied || readFile(t, p) != src {
		t.Fatalf("dry run must not write")
	}
}

func TestCleanFileIsLeftAlone(t *testing.T) {
	src := "let x = 1 + 2\nassert(x == 3)\nprintln(x)\n"
	res, p := attempt(t, src, Options{Apply: true})
	if res.Verdict != VerdictClean || res.Repaired || res.Applied || len(res.Patches) != 0 || readFile(t, p) != src {
		t.Fatalf("clean file: %+v", res)
	}
}

// ---- unit tests of helpers -------------------------------------------------------------------------------

func TestLevenshtein(t *testing.T) {
	cases := []struct {
		a, b string
		d    int
	}{{"", "", 0}, {"mas", "mass", 1}, {"masss", "mass", 1}, {"kitten", "sitting", 3}, {"hh", "h", 1}, {"abc", "xyz", 3}, {"flaw", "lawn", 2}}
	for _, c := range cases {
		if got := levenshtein(c.a, c.b); got != c.d {
			t.Errorf("levenshtein(%q,%q)=%d want %d", c.a, c.b, got, c.d)
		}
		if levenshtein(c.a, c.b) != levenshtein(c.b, c.a) {
			t.Errorf("levenshtein must be symmetric for %q,%q", c.a, c.b)
		}
	}
	if maxEditDistance("ab") != 1 || maxEditDistance("velocity") != 2 {
		t.Errorf("edit-distance budget")
	}
}

func TestParseDimDiffAndVectors(t *testing.T) {
	d := parseDimDiff(map[string]string{"L": "+1", "T": "-1", "M": "+1/2"})
	if len(d) != 3 || d["T"] != (rat{-1, 1}) || d["M"] != (rat{1, 2}) {
		t.Fatalf("parse: %v", d)
	}
	if !d.plus(d.negate()).equal(dimVec{}) {
		t.Fatalf("v + (-v) must be dimensionless")
	}
	if parseDimDiff(map[string]string{"L": "x"}) != nil {
		t.Fatalf("garbage exponents must be rejected")
	}
}

func TestAcceptCandidateRollbackRules(t *testing.T) {
	tgt := Diag{Code: "E_UNDEFINED", Message: "undefined identifier \"a\"", Stage: 1}
	other := Diag{Code: "E_DIM_MISMATCH", Message: "x", Stage: 1}
	later := Diag{Code: "E_RUNTIME_ASSERT", Message: "assertion failed", Stage: 2}
	before := Outcome{Diags: []Diag{tgt}}
	if ok, _ := acceptCandidate(before, Outcome{}, tgt); !ok {
		t.Errorf("clearing the target must be accepted")
	}
	if ok, why := acceptCandidate(before, Outcome{Diags: []Diag{tgt}}, tgt); ok || !strings.Contains(why, "still present") {
		t.Errorf("unchanged target must be rejected: %s", why)
	}
	if ok, why := acceptCandidate(before, Outcome{Diags: []Diag{other}}, tgt); ok || !strings.Contains(why, "introduced") {
		t.Errorf("swapping one error for another same-stage error must be rolled back: %s", why)
	}
	if ok, _ := acceptCandidate(before, Outcome{Diags: []Diag{later}}, tgt); !ok {
		t.Errorf("a later-stage error that was merely masked is not an introduced error")
	}
}
