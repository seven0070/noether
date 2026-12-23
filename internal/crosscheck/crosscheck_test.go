package crosscheck

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

var (
	repoRoot  string
	goVerify  string // freshly built cmd/noether-verify (the minimal-TCB standalone checker)
	noetherEx string // freshly built cmd/noether (used only to generate real artifacts)
	pyScript  string
)

func TestMain(m *testing.M) {
	os.Exit(func() int {
		var err error
		if repoRoot, err = filepath.Abs("../.."); err != nil {
			panic(err)
		}
		pyScript = filepath.Join(repoRoot, "tools", "verify_py", "noether_verify.py")
		dir, err := os.MkdirTemp("", "noether-crosscheck-test-*")
		if err != nil {
			panic(err)
		}
		defer os.RemoveAll(dir)
		// NOETHER_BUILD_ROOT lets a run build the two binaries from a clean snapshot of the tree when
		// other packages are mid-edit; the Python verifier and the test fixtures always come from this tree.
		buildRoot := repoRoot
		if v := os.Getenv("NOETHER_BUILD_ROOT"); v != "" {
			buildRoot = v
		}
		goVerify = filepath.Join(dir, "noether-verify")
		noetherEx = filepath.Join(dir, "noether")
		for _, b := range [][2]string{{goVerify, "./cmd/noether-verify"}, {noetherEx, "./cmd/noether"}} {
			cmd := exec.Command("go", "build", "-o", b[0], b[1])
			cmd.Dir = buildRoot
			cmd.Env = append(os.Environ(), "CGO_ENABLED=0", "GOTOOLCHAIN=local")
			if out, err := cmd.CombinedOutput(); err != nil {
				if b[0] == noetherEx {
					// Tests that need real artifacts from cmd/noether are SKIPPED (visibly), never passed.
					fmt.Fprintf(os.Stderr, "WARNING: cmd/noether does not build (%v); tests needing it will skip\n%s\n", err, out)
					noetherEx = ""
					continue
				}
				panic("go build " + b[1] + " failed: " + err.Error() + "\n" + string(out))
			}
		}
		return m.Run()
	}())
}

func needPython(t testing.TB) {
	t.Helper()
	if _, err := exec.LookPath(PythonBin); err != nil {
		t.Skipf("%s not available: the Python verifier cannot run here (this is NOT a pass of the cross-check)", PythonBin)
	}
	if _, err := os.Stat(pyScript); err != nil {
		t.Fatalf("python verifier missing: %v", err)
	}
}

func write(t testing.TB, path string, data []byte) string {
	t.Helper()
	if err := os.WriteFile(path, data, 0o644); err != nil {
		t.Fatal(err)
	}
	return path
}

// genCert makes a real certificate by running the freshly built noether binary on a repo file.
func genCert(t testing.TB, verb, noe, out string) string {
	t.Helper()
	if noetherEx == "" {
		t.Skip("cmd/noether did not build in this tree; cannot generate a real certificate (NOT a pass)")
	}
	cmd := exec.Command(noetherEx, verb, "--cert="+out, noe)
	cmd.Dir = repoRoot
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("noether %s %s: %v\n%s", verb, noe, err, b)
	}
	return out
}

func mustAgree(t *testing.T, rep Report, err error, want string) {
	t.Helper()
	if err != nil {
		t.Fatalf("unexpected error: %v\n%+v", err, rep)
	}
	if !rep.Agreed || rep.Disagreement || rep.Status != want {
		t.Fatalf("want Agreed status %s, got %+v", want, rep)
	}
	if want == StatusAgreedValid && (rep.Go.Exit != 0 || rep.Python.Exit != 0) {
		t.Fatalf("exit codes: %+v", rep)
	}
	if want == StatusAgreedInvalid && (rep.Go.Exit != 1 || rep.Python.Exit != 1) {
		t.Fatalf("exit codes: %+v", rep)
	}
}

func mustPartial(t *testing.T, rep Report, err error, goOutcome string) {
	t.Helper()
	if err != nil {
		t.Fatalf("unexpected error: %v\n%+v", err, rep)
	}
	if rep.Agreed || rep.Disagreement || rep.Status != StatusPartialUnsupported ||
		rep.Python.Exit != 3 || rep.Python.Outcome != OutcomeUnsupported || rep.Go.Outcome != goOutcome {
		t.Fatalf("want honest PARTIAL_UNSUPPORTED (go=%s), got %+v", goOutcome, rep)
	}
	if strings.Contains(strings.ToLower(rep.Detail), "both verifiers independently") {
		t.Fatalf("detail must not claim agreement: %q", rep.Detail)
	}
}

// ---------------------------------------------------------------- DIMACS + DRAT

const validCNF = "../../discoveries/proofs/track_c/wr2_shift_0_n9.cnf"
const validDRAT = "../../discoveries/proofs/track_c/wr2_shift_0_n9.drat"

func TestDRATValidCommittedProof(t *testing.T) {
	needPython(t)
	rep, err := CrossCheckDRAT(goVerify, pyScript, validCNF, validDRAT)
	mustAgree(t, rep, err, StatusAgreedValid)
	if !rep.BothValid() || rep.BothInvalid() {
		t.Fatalf("BothValid helpers wrong: %+v", rep)
	}
}

// php43 writes PHP(4,3) and a real solver-produced DRAT proof for it.
func php43(t testing.TB, dir string) (cnf, drat string) {
	t.Helper()
	if noetherEx == "" {
		t.Skip("cmd/noether did not build in this tree (NOT a pass)")
	}
	cnf, drat = filepath.Join(dir, "php43.cnf"), filepath.Join(dir, "php43.drat")
	for _, argv := range [][]string{
		{"export-cnf", "--kind=php", "--n=4", "--m=3", "--out=" + cnf},
		{"solve-dimacs", "--mode=v3", "--drat=" + drat, cnf},
	} {
		cmd := exec.Command(noetherEx, argv...)
		cmd.Dir = repoRoot
		if b, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("noether %v: %v\n%s", argv, err, b)
		}
	}
	return cnf, drat
}

func TestDRATValidPHP43(t *testing.T) {
	needPython(t)
	cnf, drat := php43(t, t.TempDir())
	rep, err := CrossCheckDRAT(goVerify, pyScript, cnf, drat)
	mustAgree(t, rep, err, StatusAgreedValid)
}

func TestDRATTamperedBothReject(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	cnf, drat := php43(t, dir)
	orig, err := os.ReadFile(drat)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimRight(string(orig), "\n"), "\n")
	if len(lines) < 3 {
		t.Fatalf("proof unexpectedly short: %q", orig)
	}
	join := func(ls []string) []byte { return []byte(strings.Join(ls, "\n") + "\n") }

	// Mutations that must be rejected by BOTH verifiers (each is checked independently, then compared).
	definite := map[string][]byte{
		"forged-empty-clause-only": []byte("0\n"),
		"no-empty-clause":          join(lines[:len(lines)-1]),
		"empty-proof":              []byte(""),
		"junk-lemma":               []byte("99 0\n0\n"),
		"tautology-then-empty":     []byte("1 -1 0\n0\n"),
		"truncated-mid-clause":     []byte(lines[0][:len(lines[0])/2] + "\n"),
	}
	for name, data := range definite {
		rep, err := CrossCheckDRAT(goVerify, pyScript, cnf, write(t, filepath.Join(dir, name+".drat"), data))
		if name == "truncated-mid-clause" || name == "empty-proof" || name == "no-empty-clause" || name == "junk-lemma" || name == "forged-empty-clause-only" || name == "tautology-then-empty" {
			mustAgree(t, rep, err, StatusAgreedInvalid)
		}
	}

	// Exhaustive single mutations: every dropped lemma and every flipped literal. A mutation may
	// (legitimately) still be a valid proof, so we do not insist each is rejected - but Go and
	// Python must NEVER disagree, and at least one of each family must be rejected by both.
	var droppedRejected, flippedRejected, total int
	check := func(name string, data []byte) bool {
		rep, err := CrossCheckDRAT(goVerify, pyScript, cnf, write(t, filepath.Join(dir, name+".drat"), data))
		total++
		if err != nil || rep.Disagreement || !rep.Agreed {
			t.Fatalf("%s: verifiers disagree or failed: %v\n%+v", name, err, rep)
		}
		return rep.Status == StatusAgreedInvalid
	}
	for i := range lines {
		ls := append(append([]string{}, lines[:i]...), lines[i+1:]...)
		if check(fmt.Sprintf("drop%d", i), join(ls)) {
			droppedRejected++
		}
		fields := strings.Fields(lines[i])
		for j, f := range fields {
			if f == "0" {
				continue
			}
			mf := append([]string{}, fields...)
			if strings.HasPrefix(f, "-") {
				mf[j] = f[1:]
			} else {
				mf[j] = "-" + f
			}
			ls := append([]string{}, lines...)
			ls[i] = strings.Join(mf, " ")
			if check(fmt.Sprintf("flip%d_%d", i, j), join(ls)) {
				flippedRejected++
			}
		}
	}
	if droppedRejected == 0 || flippedRejected == 0 {
		t.Fatalf("expected at least one rejected dropped-lemma and flipped-literal mutation; dropped=%d flipped=%d of %d", droppedRejected, flippedRejected, total)
	}
	t.Logf("DRAT mutation differential: %d mutants, dropped-lemma rejected=%d, flipped-literal rejected=%d, zero disagreements", total, droppedRejected, flippedRejected)
}

// ---------------------------------------------------------------- cert/v1

func TestCertValidSelfcheck(t *testing.T) {
	needPython(t)
	cert := genCert(t, "prove", "bootstrap/noether_selfcheck.noe", filepath.Join(t.TempDir(), "selfcheck.cert.json"))
	rep, err := CrossCheckCert(goVerify, pyScript, cert)
	mustAgree(t, rep, err, StatusAgreedValid)
}

func loadCert(t testing.TB, path string) *kernel.Cert {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	c, err := kernel.UnmarshalCert(b)
	if err != nil {
		t.Fatal(err)
	}
	return c
}

func saveCert(t testing.TB, path string, c *kernel.Cert) string {
	t.Helper()
	b, err := kernel.MarshalCert(c)
	if err != nil {
		t.Fatal(err)
	}
	return write(t, path, b)
}

// checkedCert is a genuine kernel-accepted CHECKED certificate (a runtime check that passed).
func checkedCert(t testing.TB) *kernel.Cert {
	t.Helper()
	ob, err := kernel.NewObligation("o1", diag.Span{File: "x.noe", Line: 1, Col: 1}, kernel.StatusChecked, kernel.RuleRuntimeCheck,
		"x > 0", kernel.RuntimeCheckEvidence{Contract: "x > 0", Passed: true})
	if err != nil {
		t.Fatal(err)
	}
	c := kernel.FinalizeCert(strings.Repeat("a", 64), []kernel.Obligation{ob})
	if err := kernel.Verify(c); err != nil {
		t.Fatalf("fixture cert must verify: %v", err)
	}
	return c
}

func TestCertTamperedBothReject(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	good := genCert(t, "prove", "bootstrap/noether_selfcheck.noe", filepath.Join(dir, "good.cert.json"))
	raw, _ := os.ReadFile(good)

	// 0. sanity: the fixtures themselves are valid.
	rep, err := CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, "checked.cert.json"), checkedCert(t)))
	mustAgree(t, rep, err, StatusAgreedValid)

	// 1. corrupted digest.
	var c struct {
		D string `json:"kernel_digest_sha256"`
	}
	_ = json.Unmarshal(raw, &c)
	flip := map[byte]byte{'0': '1'}
	bad := []byte(c.D)
	if r, ok := flip[bad[0]]; ok {
		bad[0] = r
	} else {
		bad[0] = '0'
	}
	rep, err = CrossCheckCert(goVerify, pyScript, write(t, filepath.Join(dir, "bad-digest.json"),
		bytes.Replace(raw, []byte(c.D), bad, 1)))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 2. status promotion CHECKED -> PROVED, digest NOT recomputed (caught by the digest).
	ch := checkedCert(t)
	cb, _ := kernel.MarshalCert(ch)
	promoted := bytes.ReplaceAll(cb, []byte(`"CHECKED"`), []byte(`"PROVED"`))
	if bytes.Equal(promoted, cb) {
		t.Fatal("promotion mutation did nothing")
	}
	rep, err = CrossCheckCert(goVerify, pyScript, write(t, filepath.Join(dir, "promote-stale-digest.json"), promoted))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 3. status promotion with a RECOMPUTED digest (only the semantic/lattice checks can catch this).
	pc := checkedCert(t)
	pc.OverallStatus = kernel.StatusProved
	pc.Obligations[0].Status = kernel.StatusProved
	pc.KernelDigestSHA256 = kernel.ComputeDigest(pc)
	rep, err = CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, "promote-fresh-digest.json"), pc))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 4. overall_status promoted above its weakest obligation, digest recomputed.
	oc := checkedCert(t)
	oc.OverallStatus = kernel.StatusProved
	oc.KernelDigestSHA256 = kernel.ComputeDigest(oc)
	rep, err = CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, "overall-promoted.json"), oc))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 5. mutated evidence, digest not recomputed.
	ec := loadCert(t, good)
	ec.Obligations[0].Evidence = json.RawMessage(`{"lhs":"((a + b) * (a + b))","rhs":"((a ^ 2) + (b ^ 2))"}`)
	staleEv := saveCert(t, filepath.Join(dir, "evidence-stale.json"), ec)
	rep, err = CrossCheckCert(goVerify, pyScript, staleEv)
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 6. mutated evidence (a FALSE polynomial identity), digest recomputed: the kernel must refuse the math itself.
	ec.KernelDigestSHA256 = kernel.ComputeDigest(ec)
	rep, err = CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, "evidence-fresh.json"), ec))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 7. goal rewritten to a different theorem, digest recomputed.
	gc := loadCert(t, good)
	gc.Obligations[0].Goal = "theorem forged: ((a + b) * (a + b)) == (a ^ 2) + (b ^ 2)"
	gc.KernelDigestSHA256 = kernel.ComputeDigest(gc)
	rep, err = CrossCheckCert(goVerify, pyScript, saveCert(t, filepath.Join(dir, "goal-forged.json"), gc))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// 8. garbage / truncated JSON.
	rep, err = CrossCheckCert(goVerify, pyScript, write(t, filepath.Join(dir, "trunc.json"), raw[:len(raw)/2]))
	mustAgree(t, rep, err, StatusAgreedInvalid)
}

func TestCertUnsupportedRulesAreHonestlyPartial(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	// IntervalBound + SOS used to be Python-unsupported; the Python verifier now checks them itself.
	sos := genCert(t, "run", "examples/02_sos_and_quintic_root.noe", filepath.Join(dir, "sos.cert.json"))
	rep, err := CrossCheckCert(goVerify, pyScript, sos)
	mustAgree(t, rep, err, StatusAgreedValid)
	// cert/v2 with rules Python still abstains on (SmtUnsat, BmcCert k_induction).
	v2 := genCert(t, "run", "examples/13_bmc_protocol_and_lia_synth.noe", filepath.Join(dir, "bmc.cert.json"))
	rep, err = CrossCheckCert(goVerify, pyScript, v2)
	mustPartial(t, rep, err, OutcomeValid)
	if c := loadCert(t, v2); c.Schema != kernel.SchemaV2 {
		t.Fatalf("fixture should be cert/v2, got %s", c.Schema)
	}
	if !strings.Contains(rep.Python.Output, "SmtUnsat") && !strings.Contains(rep.Python.Output, "BmcCert") {
		t.Errorf("python should name the rules it did not check: %q", rep.Python.Output)
	}
	// Grobner/MatCert example (cert/v2) is now fully checked by Python.
	g := genCert(t, "run", "examples/08_grobner_geometry_proof.noe", filepath.Join(dir, "groebner.cert.json"))
	rep, err = CrossCheckCert(goVerify, pyScript, g)
	mustAgree(t, rep, err, StatusAgreedValid)
	// An unsupported-rule cert is still checked structurally by Python: tamper its digest and BOTH reject.
	raw, _ := os.ReadFile(v2)
	c := loadCert(t, v2)
	bad := bytes.Replace(raw, []byte(c.KernelDigestSHA256), []byte(strings.Repeat("0", 64)), 1)
	rep, err = CrossCheckCert(goVerify, pyScript, write(t, filepath.Join(dir, "bmc-bad-digest.json"), bad))
	mustAgree(t, rep, err, StatusAgreedInvalid)
}

// ---------------------------------------------------------------- noether.pkg/v1

func sealPkg(t testing.TB, dir, name, noe, certPath string) (string, *pkgcert.Package) {
	t.Helper()
	src, err := os.ReadFile(filepath.Join(repoRoot, noe))
	if err != nil {
		t.Fatal(err)
	}
	pkg, err := pkgcert.Build(name, src, nil, loadCert(t, certPath))
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(dir, name+".pkg.json")
	if err := pkgcert.WriteJSON(p, pkg); err != nil {
		t.Fatal(err)
	}
	return p, pkg
}

func TestPkgValidAndTampered(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	cert := genCert(t, "prove", "bootstrap/noether_selfcheck.noe", filepath.Join(dir, "selfcheck.cert.json"))
	good, pkg := sealPkg(t, dir, "selfcheck", "bootstrap/noether_selfcheck.noe", cert)

	rep, err := CrossCheckPkg(goVerify, pyScript, good)
	mustAgree(t, rep, err, StatusAgreedValid)
	if !strings.Contains(rep.Go.Method, "no --pkg mode") {
		t.Errorf("Go-side method must disclose that noether-verify has no --pkg mode: %q", rep.Go.Method)
	}

	mutate := func(name string, f func(p *pkgcert.Package)) string {
		c := *pkg
		cc := *pkg.Cert
		cc.Obligations = append([]kernel.Obligation(nil), pkg.Cert.Obligations...)
		c.Cert = &cc
		f(&c)
		out := filepath.Join(dir, name+".pkg.json")
		if err := pkgcert.WriteJSON(out, &c); err != nil {
			t.Fatal(err)
		}
		return out
	}
	cases := map[string]func(p *pkgcert.Package){
		"source-edited":         func(p *pkgcert.Package) { p.Source += "\n// evil\n" },
		"source-hash-forged":    func(p *pkgcert.Package) { p.SourceSHA256 = strings.Repeat("0", 64) },
		"pkg-status-mismatch":   func(p *pkgcert.Package) { p.OverallStatus = kernel.StatusUnknown },
		"cert-digest-corrupted": func(p *pkgcert.Package) { p.Cert.KernelDigestSHA256 = strings.Repeat("f", 64) },
		"cert-evidence-mutated": func(p *pkgcert.Package) {
			p.Cert.Obligations[0].Evidence = json.RawMessage(`{"lhs":"((a + b) * (a + b))","rhs":"((a ^ 2) + (b ^ 2))"}`)
		},
		"cert-evidence-mutated-fresh-digest": func(p *pkgcert.Package) {
			p.Cert.Obligations[0].Evidence = json.RawMessage(`{"lhs":"((a + b) * (a + b))","rhs":"((a ^ 2) + (b ^ 2))"}`)
			p.Cert.KernelDigestSHA256 = kernel.ComputeDigest(p.Cert)
		},
		"cert-missing":      func(p *pkgcert.Package) { p.Cert = nil },
		"schema-downgraded": func(p *pkgcert.Package) { p.Schema = "noether.pkg/v0" },
	}
	for name, f := range cases {
		rep, err := CrossCheckPkg(goVerify, pyScript, mutate(name, f))
		if err != nil || !rep.Agreed || rep.Status != StatusAgreedInvalid {
			t.Errorf("%s: want AGREED_INVALID, got err=%v %+v", name, err, rep)
		}
	}
	// CHECKED -> PROVED promotion inside a sealed package, with digest and overall_status all
	// recomputed/rewritten consistently: only the rule-level semantics can reject it.
	chkSrc := []byte("assert(1 > 0)\n")
	chkPkg, err := pkgcert.Build("chk", chkSrc, nil, checkedCert(t))
	if err != nil {
		t.Fatal(err)
	}
	chkPath := filepath.Join(dir, "chk.pkg.json")
	if err := pkgcert.WriteJSON(chkPath, chkPkg); err != nil {
		t.Fatal(err)
	}
	rep, err = CrossCheckPkg(goVerify, pyScript, chkPath)
	mustAgree(t, rep, err, StatusAgreedValid)
	if rep.Go.Exit != 0 || chkPkg.OverallStatus != kernel.StatusChecked {
		t.Fatalf("fixture must be a valid CHECKED package: %+v", rep)
	}
	chkPkg.OverallStatus = kernel.StatusProved
	chkPkg.Cert.OverallStatus = kernel.StatusProved
	chkPkg.Cert.Obligations[0].Status = kernel.StatusProved
	chkPkg.Cert.KernelDigestSHA256 = kernel.ComputeDigest(chkPkg.Cert)
	if err := pkgcert.WriteJSON(filepath.Join(dir, "chk-promoted.pkg.json"), chkPkg); err != nil {
		t.Fatal(err)
	}
	rep, err = CrossCheckPkg(goVerify, pyScript, filepath.Join(dir, "chk-promoted.pkg.json"))
	mustAgree(t, rep, err, StatusAgreedInvalid)

	// Truncated JSON.
	raw, _ := os.ReadFile(good)
	rep, err = CrossCheckPkg(goVerify, pyScript, write(t, filepath.Join(dir, "trunc.pkg.json"), raw[:len(raw)/3]))
	mustAgree(t, rep, err, StatusAgreedInvalid)
}

func TestPkgFromRealPackCommand(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	out := filepath.Join(dir, "packed.pkg.json")
	cmd := exec.Command(noetherEx, "pack", "bootstrap/noether_selfcheck.noe", "--out="+out)
	cmd.Dir = repoRoot
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("noether pack: %v\n%s", err, b)
	}
	rep, err := CrossCheckPkg(goVerify, pyScript, out)
	mustAgree(t, rep, err, StatusAgreedValid)
}

func TestPkgUnsupportedRuleIsHonestlyPartial(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	cert := genCert(t, "run", "examples/13_bmc_protocol_and_lia_synth.noe", filepath.Join(dir, "bmc.cert.json"))
	p, _ := sealPkg(t, dir, "bmc", "examples/13_bmc_protocol_and_lia_synth.noe", cert)
	rep, err := CrossCheckPkg(goVerify, pyScript, p)
	mustPartial(t, rep, err, OutcomeValid)
	// ... while a package whose certificate uses only rules Python re-implements is fully agreed.
	scert := genCert(t, "run", "examples/02_sos_and_quintic_root.noe", filepath.Join(dir, "sos.cert.json"))
	sp, _ := sealPkg(t, dir, "sos", "examples/02_sos_and_quintic_root.noe", scert)
	rep, err = CrossCheckPkg(goVerify, pyScript, sp)
	mustAgree(t, rep, err, StatusAgreedValid)
}

// ---------------------------------------------------------------- harness behaviour (fake verifiers)

func fakeBin(t testing.TB, dir, name string, exit int) string {
	t.Helper()
	p := filepath.Join(dir, name)
	write(t, p, []byte(fmt.Sprintf("#!/bin/sh\necho fake verifier %d\nexit %d\n", exit, exit)))
	if err := os.Chmod(p, 0o755); err != nil {
		t.Fatal(err)
	}
	return p
}

// A lying Go verifier that says VALID on a tampered cert must be exposed as a DISAGREEMENT with an error.
func TestDisagreementIsReportedAndErrors(t *testing.T) {
	needPython(t)
	dir := t.TempDir()
	cert := genCert(t, "prove", "bootstrap/noether_selfcheck.noe", filepath.Join(dir, "c.json"))
	c := loadCert(t, cert)
	raw, _ := os.ReadFile(cert)
	tampered := write(t, filepath.Join(dir, "t.json"), bytes.Replace(raw, []byte(c.KernelDigestSHA256), []byte(strings.Repeat("1", 64)), 1))

	rep, err := CrossCheckCert(fakeBin(t, dir, "liar-go-valid", 0), pyScript, tampered)
	if err == nil || !errors.Is(err, ErrDisagreement) || !rep.Disagreement || rep.Agreed || rep.Status != StatusDisagreement {
		t.Fatalf("want Disagreement+error, got err=%v %+v", err, rep)
	}
	if rep.Go.Exit != 0 || rep.Python.Exit != 1 {
		t.Fatalf("exits: %+v", rep)
	}
	// And the reverse: Go says INVALID on a good cert while Python says VALID.
	rep, err = CrossCheckCert(fakeBin(t, dir, "liar-go-invalid", 1), pyScript, cert)
	if err == nil || !errors.Is(err, ErrDisagreement) || !rep.Disagreement || rep.Agreed {
		t.Fatalf("want Disagreement+error, got err=%v %+v", err, rep)
	}
	// Same through the DRAT and package entry points.
	rep, err = CrossCheckDRAT(fakeBin(t, dir, "liar-go-invalid", 1), pyScript, validCNF, validDRAT)
	if err == nil || !rep.Disagreement {
		t.Fatalf("drat: want Disagreement+error, got err=%v %+v", err, rep)
	}
	pk, _ := sealPkg(t, dir, "selfcheck", "bootstrap/noether_selfcheck.noe", cert)
	rep, err = CrossCheckPkg(fakeBin(t, dir, "liar-go-invalid", 1), pyScript, pk)
	if err == nil || !rep.Disagreement {
		t.Fatalf("pkg: want Disagreement+error, got err=%v %+v", err, rep)
	}
}

// A Python verifier that abstains (3) never yields Agreed, even if Go says VALID; usage/internal
// errors (2, 4) and spawn failures are errors, not verdicts.
func TestExitCodeMapping(t *testing.T) {
	dir := t.TempDir()
	goOK := fakeBin(t, dir, "go0", 0)
	goBad := fakeBin(t, dir, "go1", 1)
	artifact := write(t, filepath.Join(dir, "a.json"), []byte("{}"))
	pyPath := func(exit int) string { return fakeBin(t, dir, fmt.Sprintf("py%d", exit), exit) }

	// The fake "python" is invoked as <PythonBin> <script> ...; use /bin/sh as the interpreter.
	old := PythonBin
	PythonBin = "/bin/sh"
	defer func() { PythonBin = old }()

	for _, tc := range []struct {
		goBin     string
		pyExit    int
		status    string
		agreed    bool
		wantError bool
	}{
		{goOK, 0, StatusAgreedValid, true, false},
		{goBad, 1, StatusAgreedInvalid, true, false},
		{goOK, 3, StatusPartialUnsupported, false, false},
		{goBad, 3, StatusPartialUnsupported, false, false},
		{goOK, 1, StatusDisagreement, false, true},
		{goBad, 0, StatusDisagreement, false, true},
		{goOK, 2, StatusError, false, true},
		{goOK, 4, StatusError, false, true},
		{goOK, 7, StatusError, false, true},
	} {
		rep, err := CrossCheckCert(tc.goBin, pyPath(tc.pyExit), artifact)
		if rep.Status != tc.status || rep.Agreed != tc.agreed || (err != nil) != tc.wantError {
			t.Errorf("go=%s py=%d: want %s agreed=%v err=%v; got err=%v %+v", filepath.Base(tc.goBin), tc.pyExit, tc.status, tc.agreed, tc.wantError, err, rep)
		}
	}
	// Go exit 3 is NOT "unsupported" (only Python may abstain): it is an error.
	rep, err := CrossCheckCert(fakeBin(t, dir, "go3", 3), pyPath(0), artifact)
	if err == nil || rep.Agreed || rep.Status != StatusError {
		t.Errorf("go exit 3 must be an error, got err=%v %+v", err, rep)
	}
}

func TestMissingInputsAreErrors(t *testing.T) {
	dir := t.TempDir()
	if rep, err := CrossCheckCert(filepath.Join(dir, "nope"), pyScript, filepath.Join(dir, "x")); err == nil || rep.Agreed {
		t.Fatalf("missing Go verifier must error: %+v %v", rep, err)
	}
	if rep, err := CrossCheckDRAT(goVerify, pyScript, filepath.Join(dir, "x.cnf"), filepath.Join(dir, "x.drat")); err == nil || rep.Agreed {
		t.Fatalf("missing inputs must error: %+v %v", rep, err)
	}
	if rep, err := CrossCheckPkg(goVerify, pyScript, dir); err == nil || rep.Agreed {
		t.Fatalf("directory as package must error: %+v %v", rep, err)
	}
}

// The cross-check must never litter the tree with Python bytecode.
func TestNoPycacheLeftBehind(t *testing.T) {
	needPython(t)
	if _, err := CrossCheckDRAT(goVerify, pyScript, validCNF, validDRAT); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(filepath.Dir(pyScript), "__pycache__")); err == nil {
		t.Fatal("__pycache__ created next to the Python verifier; PYTHONDONTWRITEBYTECODE must be set")
	}
}
