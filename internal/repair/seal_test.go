package repair

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/kernel"
	"noether/internal/sandbox"
)

const failDir = "../../testdata/fail/"

func requireSeal(t *testing.T) {
	t.Helper()
	if _, err := SealStatus(); err != nil {
		t.Skipf("bwrap filesystem sandbox unavailable on this host (repair correctly fails closed): %v", err)
	}
}

func hostLeakState(p string) (exists bool, mod int64) {
	st, err := os.Stat(p)
	if err != nil {
		return false, 0
	}
	return true, st.ModTime().UnixNano()
}

func tmpRepairDirs(t *testing.T) map[string]bool {
	t.Helper()
	m := map[string]bool{}
	for _, pat := range []string{"noether-repair-*", "noether-sbx-*"} {
		ms, _ := filepath.Glob(filepath.Join(os.TempDir(), pat))
		for _, p := range ms {
			m[p] = true
		}
	}
	return m
}

// The confirmed leak: repair of the plot_svg escape fixture used to write
// /tmp/noether-should-never-exist.svg on the HOST and print "SANDBOX CLEAN".
func TestEscapeFixturesAreRefusedAndNeverTouchTheHost(t *testing.T) {
	requireSeal(t)
	const hostPath = "/tmp/noether-should-never-exist.svg"
	existed, mod := hostLeakState(hostPath)
	for _, fx := range []string{"14_sandbox_escape_plot_svg.noe", "14b_sandbox_escape_import.noe"} {
		p := failDir + fx
		orig := readFile(t, p)
		for _, apply := range []bool{false, true} { // --apply must not rewrite an escape either
			// work on a copy so Apply can never touch the repo fixture
			cp := writeTemp(t, fx, orig)
			res, err := AttemptWith(cp, Options{NoetherBin: testBin(t), Apply: apply})
			if err != nil {
				t.Fatalf("%s: %v", fx, err)
			}
			if res.Repaired || res.Applied || res.PatchedSource != "" || res.Verdict != VerdictUnrepairable || res.Refusal != "escape" {
				t.Fatalf("%s apply=%v: escape must be UNREPAIRABLE, got %+v", fx, apply, res)
			}
			if res.BeforeStatus != kernel.StatusRefuted || res.AfterStatus != kernel.StatusRefuted || len(res.Escape) == 0 {
				t.Fatalf("%s: escape must stay REFUTED with findings: %+v", fx, res)
			}
			if got := readFile(t, cp); got != orig {
				t.Fatalf("%s: escape fixture was edited (the offending call was 'repaired' away):\n%s", fx, got)
			}
		}
	}
	if now, nmod := hostLeakState(hostPath); now != existed || nmod != mod {
		t.Fatalf("HOST FILE %s was created/modified by repair", hostPath)
	}
}

func TestEscapeVariantsRefusedBeforeAnyExecution(t *testing.T) {
	requireSeal(t)
	dir := t.TempDir()
	leak := filepath.Join(dir, "leak.svg")
	secret := filepath.Join(dir, "secret.noe")
	os.WriteFile(secret, []byte("let s = 1\n"), 0o644)
	cases := map[string]string{
		"direct":    "plot_svg(\"" + leak + "\", \"<svg/>\")\n",
		"aliased":   "let f = plot_svg\nf(\"" + leak + "\", \"<svg/>\")\n",
		"absimport": "import \"" + secret + "\"\nprintln(1)\n",
		"dotdot":    "import \"../secret\"\nprintln(1)\n",
		"home":      "import \"~/x.noe\"\nprintln(1)\n",
		"withbug":   "let m: Qty[M] = 1.0 [kg]\nlet x = m + 2.0 [s]\nplot_svg(\"" + leak + "\", \"<svg/>\")\n",
	}
	for name, src := range cases {
		res, p := attempt(t, src, Options{Apply: true})
		if res.Repaired || res.Refusal != "escape" || res.Verdict != VerdictUnrepairable || res.AfterStatus != kernel.StatusRefuted {
			t.Fatalf("%s: want escape refusal, got %+v", name, res)
		}
		if readFile(t, p) != src {
			t.Fatalf("%s: file modified", name)
		}
		if _, err := os.Stat(leak); err == nil {
			t.Fatalf("%s: host file %s created", name, leak)
		}
	}
}

func TestEscapeInImportedSiblingAndSymlinkedImportRefused(t *testing.T) {
	requireSeal(t)
	dir := t.TempDir()
	leak := filepath.Join(dir, "leak.svg")
	os.WriteFile(filepath.Join(dir, "lib.noe"), []byte("plot_svg(\""+leak+"\", \"<svg/>\")\nlet v = 1\n"), 0o644)
	main := filepath.Join(dir, "main.noe")
	os.WriteFile(main, []byte("import \"./lib.noe\" as lib\nprintln(1)\n"), 0o644)
	res, err := AttemptWith(main, Options{NoetherBin: testBin(t)})
	if err != nil || res.Refusal != "escape" || res.Repaired {
		t.Fatalf("escape in imported sibling must be refused: %+v err=%v", res, err)
	}
	if _, err := os.Stat(leak); err == nil {
		t.Fatal("host file created via imported sibling")
	}
	// symlinked import
	dir2 := t.TempDir()
	os.WriteFile(filepath.Join(dir2, "target.txt"), []byte("x"), 0o644)
	if err := os.Symlink(filepath.Join(dir2, "target.txt"), filepath.Join(dir2, "evil.noe")); err != nil {
		t.Skip(err)
	}
	m2 := filepath.Join(dir2, "m.noe")
	os.WriteFile(m2, []byte("import \"./evil.noe\" as e\nprintln(1)\n"), 0o644)
	res, err = AttemptWith(m2, Options{NoetherBin: testBin(t)})
	if err != nil || res.Refusal != "escape" {
		t.Fatalf("symlinked import must be refused: %+v err=%v", res, err)
	}
}

// Inside the sealed verifier the host does not exist at all (screen bypassed on purpose).
func TestSealedVerifierCannotSeeHostCanaryOrWriteHost(t *testing.T) {
	requireSeal(t)
	bin := testBin(t)
	dir := t.TempDir()
	canary := filepath.Join(dir, "host-canary.noe")
	os.WriteFile(canary, []byte("let CANARY_SECRET = 42\n"), 0o600)
	leak := filepath.Join(dir, "leak.svg")

	v := sealedVerifier{bin: bin, timeout: 60e9}

	// 1. importing the canary by absolute host path: invisible inside the sandbox
	f1 := filepath.Join(t.TempDir(), "imp.noe")
	os.WriteFile(f1, []byte("import \""+canary+"\"\nprintln(1)\n"), 0o600)
	o1, err := v.Verify(f1)
	if err != nil {
		t.Fatal(err)
	}
	if len(o1.Diags) == 0 {
		t.Fatalf("canary import must fail inside the sealed sandbox, got clean outcome")
	}
	for _, d := range o1.Diags {
		if strings.Contains(d.Message, "CANARY_SECRET") || d.Code == "E_PARSE_SYNTAX" {
			t.Fatalf("host canary content visible inside the sandbox: %+v", d)
		}
	}

	// 2. plot_svg with a host path: the interpreter denies it (--sandbox) ...
	f2 := filepath.Join(t.TempDir(), "plot.noe")
	os.WriteFile(f2, []byte("plot_svg(\""+leak+"\", \"<svg/>\")\n"), 0o600)
	o2, err := v.Verify(f2)
	if err != nil {
		t.Fatal(err)
	}
	if len(escapeDiags(o2)) == 0 {
		t.Fatalf("interpreter-level denial (E_SANDBOX_DENIED) expected, got %+v", o2.Diags)
	}
	// ... and even WITHOUT that flag the bwrap layer alone keeps the write off the host.
	sr := sandbox.RunInSandbox(sandbox.SandboxSpec{Argv: []string{bin, "run", "--json", filepath.Base(f2)}, Inputs: []string{f2}})
	if !sr.IsolationMode.IsBwrapFS() {
		t.Fatalf("not sealed: %s", sr.IsolationMode)
	}
	if _, err := os.Stat(leak); err == nil {
		t.Fatalf("host file %s created even though the program ran in the sandbox", leak)
	}
	if _, err := os.Stat(canary); err != nil {
		t.Fatal("canary vanished")
	}
}

func TestRepairFailsClosedWithoutBwrapFilesystemSandbox(t *testing.T) {
	bin := testBin(t)
	for _, m := range []sandbox.IsolationMode{sandbox.ModeTempdirFallback, sandbox.ModeUserNetPidPrlimit, sandbox.ModeBwrapPrlimit} {
		p := writeTemp(t, "k.noe", readFile(t, keplerFile))
		res, err := AttemptWith(p, Options{NoetherBin: bin, SandboxMode: m})
		var se *SealError
		if !errors.As(err, &se) {
			t.Fatalf("mode %s: want *SealError, got err=%v res=%+v", m, err, res)
		}
		if !strings.Contains(err.Error(), "repair cannot run sealed") || res.Repaired || res.PatchedSource != "" {
			t.Fatalf("mode %s: bad fail-closed result: %v %+v", m, err, res)
		}
	}
	// no usable noether binary is also a seal failure, never a host-side fallback
	p := writeTemp(t, "k.noe", readFile(t, keplerFile))
	t.Setenv("NOETHER_BIN", "")
	if _, err := AttemptWith(p, Options{NoetherBin: "/nonexistent/noether", SandboxMode: ""}); err != nil {
		var se *SealError
		if !errors.As(err, &se) {
			t.Fatalf("unexpected error type %v", err)
		}
	}
}

func TestRepairSealedAndLeavesNoTempDirs(t *testing.T) {
	requireSeal(t)
	d := filepath.Join(t.TempDir(), "iso-tmp")
	os.MkdirAll(d, 0o755)
	t.Setenv("TMPDIR", d)
	before := tmpRepairDirs(t)
	res, err := AttemptWith(keplerFile, Options{NoetherBin: testBin(t)})
	if err != nil || !res.Repaired || !res.Sealed || !strings.Contains(res.SandboxMode, "bwrap-fs") {
		t.Fatalf("kepler must be repaired SEALED: %+v err=%v", res, err)
	}
	for p := range tmpRepairDirs(t) {
		if !before[p] {
			t.Errorf("leaked temp dir %s", p)
		}
	}
}

func TestCertificatesAreNeverRepaired(t *testing.T) {
	for _, f := range []string{"05_tampered_rup_cert.json", "07_tampered_grobner_cert.json", "08_forged_smt_farkas_cert.json", "10_bad_ode_enclosure_cert.json"} {
		orig := readFile(t, failDir+f)
		cp := writeTemp(t, f, orig)
		res, err := AttemptWith(cp, Options{NoetherBin: testBin(t), Apply: true})
		if err != nil || res.Repaired || res.Applied || res.Refusal != "not-source" || res.Verdict != VerdictUnrepairable {
			t.Fatalf("%s: %+v err=%v", f, res, err)
		}
		if res.AfterStatus == kernel.StatusChecked || res.AfterStatus == kernel.StatusProved {
			t.Fatalf("%s: inflated status %s", f, res.AfterStatus)
		}
		if readFile(t, cp) != orig {
			t.Fatalf("%s modified", f)
		}
	}
}

func TestScreenEscapeAcceptsOrdinaryPrograms(t *testing.T) {
	ok := "import \"./lib.noe\" as lib\n// plot_svg is only mentioned in a comment\nlet s = \"plot_svg\"\nprintln(s)\n"
	if f := ScreenEscape("a.noe", ok); len(f) != 0 {
		t.Fatalf("false positive: %v", f)
	}
}
