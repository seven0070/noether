package transval

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/codegen"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

// Exact Rat, Complex and Qty programs are validated differentially (interpreter vs compiled binary)
// and come out CHECKED - never PROVED - with sealed, verifiable packages.
func TestValidateExactNumbersChecked(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	cases := []struct{ name, src, wantOut string }{
		{"rat.noe", "let a = 1/3\nprintln(a, a + 1/6, 7 / 2, (2/3) ^ 3, floor(7/2))\nassert_eq(a * 3, 1)\n", "1/3 1/2 7/2 8/27 3\n"},
		{"cx.noe", "let z = complex(1, 2)\nprintln(z * z, z / complex(3, 4), c_abs2(z))\nlet f = complex_f64(1.5f, 2.0f)\nprintln(f * f)\n", "-3+4i 11/25+2/25i 5\n-1.75+6i\n"},
		{"qty.noe", "let d = 3 [km]\nlet t = 2 [hr]\nprintln(d / t, d + 500 [m], (d to [m]))\nassert_eq(1 [km], 1000 [m])\n", ""},
	}
	var files []string
	for _, c := range cases {
		files = append(files, write(t, dir, c.name, c.src))
	}
	pkgDir := filepath.Join(dir, "pkgs")
	br, err := ValidateBatch(bin, files, pkgDir)
	if err != nil {
		t.Fatalf("ValidateBatch: %v\n%+v", err, br)
	}
	if br.OverallStatus != kernel.StatusChecked || br.Checked != 3 || br.Refuted != 0 || br.Unknown != 0 {
		t.Fatalf("aggregate = %+v", br)
	}
	for i, r := range br.Reports {
		if !r.Equivalent || r.VerifiedStatus != kernel.StatusChecked || r.VerifiedStatus == kernel.StatusProved {
			t.Errorf("%s: %+v", cases[i].name, r)
		}
		if cases[i].wantOut != "" && r.CompiledOutput != cases[i].wantOut {
			t.Errorf("%s: compiled output %q want %q", cases[i].name, r.CompiledOutput, cases[i].wantOut)
		}
		if r.RefOutput != r.CompiledOutput || r.RefOutput == "" {
			t.Errorf("%s: ref %q vs compiled %q", cases[i].name, r.RefOutput, r.CompiledOutput)
		}
		if r.PackagePath == "" {
			t.Errorf("%s: no package sealed", cases[i].name)
			continue
		}
		pkg, err := pkgcert.ReadJSON(r.PackagePath)
		if err != nil || pkgcert.Verify(pkg) != nil || pkg.OverallStatus != kernel.StatusChecked {
			t.Errorf("%s: sealed package invalid: %v", cases[i].name, err)
		}
	}
}

// A mis-implemented exact-number backend is caught: tampering with the generated Rat arithmetic is REFUTED.
func TestRefutedWhenRatBackendTampered(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	f := write(t, dir, "r.noe", "println(1/3 + 1/6)\n")
	rep, err := Validate(bin, f, "")
	if err != nil || rep.VerifiedStatus != kernel.StatusChecked {
		t.Fatalf("untampered: %+v err=%v", rep, err)
	}
	cg, err := compileForTest(f)
	if err != nil {
		t.Fatal(err)
	}
	bad := strings.Replace(cg, "func noeRAdd(", "func noeRAddOrig(", 1)
	if bad == cg {
		t.Skip("generated runtime has no noeRAdd to tamper with")
	}
	bad += "\nfunc noeRAdd(a, b *noebig.Rat) *noebig.Rat { return noebig.NewRat(1, 1) }\n"
	rep, err = ValidateGoSource(bin, f, bad, "")
	if err == nil || rep.VerifiedStatus != kernel.StatusRefuted {
		t.Fatalf("tampered Rat arithmetic must be REFUTED, got %+v err=%v", rep, err)
	}
}

// Programs with local imports are validated as one unit; the digest and package cover every module.
func TestValidateMultiFileImport(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	if err := os.MkdirAll(filepath.Join(dir, "lib"), 0o755); err != nil {
		t.Fatal(err)
	}
	write(t, dir, "lib/ratlib.noe", "pub fn third(x: Rat) -> Rat { x / 3 }\nprintln(\"ratlib loaded\")\n")
	write(t, dir, "mid.noe", "import \"lib/ratlib\"\npub fn sixth(x: Rat) -> Rat { third(x) / 2 }\n")
	main := write(t, dir, "main.noe", "import \"lib/ratlib\"\nimport mid\nprintln(third(1), sixth(1), third(sixth(2)))\n")
	pkgPath := filepath.Join(dir, "main.pkg.json")
	rep, err := Validate(bin, main, pkgPath)
	if err != nil || rep.VerifiedStatus != kernel.StatusChecked {
		t.Fatalf("multi-file program must be CHECKED: %+v err=%v", rep, err)
	}
	if rep.CompiledOutput != "ratlib loaded\n1/3 1/6 1/9\n" || rep.RefOutput != rep.CompiledOutput {
		t.Fatalf("output = %q / %q", rep.RefOutput, rep.CompiledOutput)
	}
	if strings.Join(rep.Modules, ",") != "lib/ratlib.noe,mid.noe,main.noe" {
		t.Fatalf("modules = %v", rep.Modules)
	}
	pkg, err := pkgcert.ReadJSON(pkgPath)
	if err != nil || pkgcert.Verify(pkg) != nil {
		t.Fatalf("sealed package invalid: %v", err)
	}
	// The source digest covers the imported files: editing one changes the report digest.
	write(t, dir, "lib/ratlib.noe", "pub fn third(x: Rat) -> Rat { x / 3 }\nprintln(\"ratlib loaded!\")\n")
	rep2, err := Validate(bin, main, "")
	if err != nil || rep2.VerifiedStatus != kernel.StatusChecked {
		t.Fatalf("edited program: %+v err=%v", rep2, err)
	}
	if rep2.SourceSHA256 == rep.SourceSHA256 {
		t.Fatal("source digest must change when an imported module changes")
	}
	// A single-file program still digests exactly its own bytes.
	single := write(t, dir, "single.noe", "println(1)\n")
	rs, _ := Validate(bin, single, "")
	if len(rs.Modules) != 1 || rs.SourceSHA256 != sha256Hex([]byte("println(1)\n")) {
		t.Fatalf("single-file digest changed: %+v", rs)
	}
}

// Unsupported constructs inside an imported module make the whole program UNKNOWN (codegen refuses),
// and a cross-module name clash is UNKNOWN too, never a silent miscompile.
func TestValidateImportedUnsupportedIsUnknown(t *testing.T) {
	bin := noetherBin(t)
	dir := t.TempDir()
	write(t, dir, "lam.noe", "pub fn k(n: Int) -> Int { let f = |x: Int| x + 1\n f(n) }\n")
	a := write(t, dir, "a.noe", "import lam\nprintln(k(1))\n")
	write(t, dir, "base.noe", "pub fn dbl(x: Int) -> Int { x * 2 }\n")
	b := write(t, dir, "b.noe", "import base\nfn dbl(x: Int) -> Int { x * 3 }\nprintln(dbl(1))\n")
	br, err := ValidateBatch(bin, []string{a, b}, "")
	if err != nil {
		t.Fatal(err)
	}
	wantDetail := []string{"unsupported", "defined in both"}
	for i, r := range br.Reports {
		if r.VerifiedStatus != kernel.StatusUnknown || !strings.Contains(r.Detail, wantDetail[i]) {
			t.Errorf("%s must be UNKNOWN (%q): %+v", r.File, wantDetail[i], r)
		}
	}
}

func compileForTest(f string) (string, error) {
	cg, err := codegen.EmitGo(f)
	if err != nil {
		return "", err
	}
	return cg.GoSource, nil
}
