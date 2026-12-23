package rattlebridge

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/kernel"
)

func TestTranslateCoreWithContractsAndADT(t *testing.T) {
	src := "type Point = { x: Int, y: Int }\ntype OptInt = Boxed(Int) | Empty\n\nfn add_pos(a: Int, b: Int) -> Int\n  requires a >= 0 && b >= 0\n  ensures a + b >= a\n{\n  return a + b\n}\n\nfn unwrap_or(o: OptInt, d: Int) -> Int {\n  match o {\n    Boxed(v) => v,\n    Empty => d,\n  }\n}\n\nlet p = Point { x: 3, y: 4 }\nprintln(p.x + p.y, add_pos(3, 4), unwrap_or(Boxed(7), 0))"
	res, err := TranslateSource("sample.noe", src)
	if err != nil {
		t.Fatalf("TranslateSource failed: %v", err)
	}
	if res.CheckerStatus != kernel.StatusUnknown {
		t.Fatalf("TranslateSource must default to UNKNOWN, got %s", res.CheckerStatus)
	}
	if !res.HasContracts {
		t.Fatalf("expected HasContracts=true")
	}
	for _, want := range []string{
		"#![targets(\"x86_64-linux\")]",
		"pub struct Point {",
		"pub enum OptInt {",
		"requires { ((a >= 0) && (b >= 0)) }",
		"ensures { ((a + b) >= a) }",
		"OptInt::Boxed(v) => v",
		"pub fn main() {",
	} {
		if !strings.Contains(res.RattleSource, want) {
			t.Errorf("missing %q in RattleSource:\n%s", want, res.RattleSource)
		}
	}
}

func TestTranslateAndCheckNoBinaryIsUnknownNotProved(t *testing.T) {
	noe := writeSampleNoe(t)
	res, err := TranslateAndCheck(noe)
	if err != nil {
		t.Fatalf("TranslateAndCheck failed: %v", err)
	}
	if res.CheckerStatus == kernel.StatusProved || res.CheckerStatus == kernel.StatusCertified {
		t.Fatalf("Rattle result must NEVER be PROVED or CERTIFIED, got %s", res.CheckerStatus)
	}
	if res.CheckerPath == "" && res.CheckerStatus != kernel.StatusUnknown {
		t.Fatalf("when no Rattle binary is present, status must be UNKNOWN, got %s", res.CheckerStatus)
	}
	t.Logf("rattlebridge status=%s path=%q note=%s", res.CheckerStatus, res.CheckerPath, res.CheckerNote)
}

func TestTranslateRejectsUnsupportedSym(t *testing.T) {
	if _, err := TranslateSource("sym.noe", "sym x\nprintln(1)\n"); err == nil {
		t.Fatal("expected sym declaration to be rejected by rattlebridge")
	}
}

func writeFakeRattleInstall(t *testing.T, script string, withLogicHashes, withStdIface, withStdContracts, withStdTheorems bool) string {
	t.Helper()
	binDir := t.TempDir()
	p := filepath.Join(binDir, "rattle")
	if err := os.WriteFile(p, []byte("#!/bin/sh\n"+script+"\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	if withLogicHashes {
		if err := os.WriteFile(filepath.Join(binDir, "logic-hashes"), []byte("Prim 0000\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if withStdIface {
		for _, nm := range []string{"std.rti", "alloc.rti", "core.rti"} {
			if err := os.WriteFile(filepath.Join(binDir, nm), []byte("fake-rti"), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	if withStdContracts {
		for _, nm := range []string{"std.contracts", "alloc.contracts", "core.contracts"} {
			if err := os.WriteFile(filepath.Join(binDir, nm), []byte("fake-contracts"), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	if withStdTheorems {
		for _, nm := range []string{"std.theorem", "alloc.theorem", "core.theorem"} {
			if err := os.WriteFile(filepath.Join(binDir, nm), []byte("fake-theorem"), 0o644); err != nil {
				t.Fatal(err)
			}
		}
	}
	return binDir
}

func writeSampleNoe(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	p := filepath.Join(dir, "sample.noe")
	if err := os.WriteFile(p, []byte("fn sq(x: Int) -> Int { x * x }\nprintln(sq(4))\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestMissingLogicHashesOrStdlibSkipsInvocationAndStaysUnknown(t *testing.T) {
	noe := writeSampleNoe(t)
	cases := []struct {
		name            string
		withLogicHashes bool
		withStdIface    bool
		withStdContract bool
		withStdTheorem  bool
		wantSubstr      string
	}{
		{"missing_logic_hashes", false, true, true, true, "--logic-hashes"},
		{"missing_stdlib_interface", true, false, true, true, "--interface"},
		{"missing_stdlib_contracts", true, true, false, true, "--contracts"},
		{"missing_stdlib_theorems", true, true, true, false, ".theorem"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			binDir := writeFakeRattleInstall(t, `echo "error: should not be invoked" >&2; exit 1`, tc.withLogicHashes, tc.withStdIface, tc.withStdContract, tc.withStdTheorem)
			res, err := TranslateAndCheck(noe, binDir)
			if err != nil {
				t.Fatalf("TranslateAndCheck error: %v", err)
			}
			if res.CheckerStatus != kernel.StatusUnknown {
				t.Fatalf("%s: got %s, want UNKNOWN (note=%s)", tc.name, res.CheckerStatus, res.CheckerNote)
			}
			if len(res.CheckerCommands) != 0 {
				t.Fatalf("%s: must not invoke rattle when prerequisites are missing, ran %v", tc.name, res.CheckerCommands)
			}
			if !strings.Contains(res.CheckerNote, tc.wantSubstr) {
				t.Fatalf("%s: note %q missing %q", tc.name, res.CheckerNote, tc.wantSubstr)
			}
		})
	}
}

func TestFakeRattleUsageAndUnknownSubcommandStayUnknown(t *testing.T) {
	noe := writeSampleNoe(t)
	cases := []struct {
		name   string
		script string
	}{
		{"unknown_step", "echo \"error: unknown step contracts\" >&2; exit 1"},
		{"usage_error", "echo \"usage: rattle STEP --crate-name NAME --output FILE\" >&2; exit 2"},
		{"missing_logic_hashes_err", "echo \"error: this step needs --logic-hashes\" >&2; exit 1"},
		{"crash_sigsegv", "exit 139"},
		{"panic_ice", "echo \"thread 'main' panicked at compiler/cli\" >&2; exit 101"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			binDir := writeFakeRattleInstall(t, tc.script, true, true, true, true)
			res, err := TranslateAndCheck(noe, binDir)
			if err != nil {
				t.Fatalf("TranslateAndCheck error: %v", err)
			}
			if res.CheckerStatus != kernel.StatusUnknown {
				t.Fatalf("%s: got %s, want UNKNOWN (note=%s)", tc.name, res.CheckerStatus, res.CheckerNote)
			}
		})
	}
}

func TestFakeRattleTimeoutStaysUnknown(t *testing.T) {
	old := CheckTimeout
	CheckTimeout = 100 * time.Millisecond
	defer func() { CheckTimeout = old }()
	noe := writeSampleNoe(t)
	binDir := writeFakeRattleInstall(t, "sleep 5", true, true, true, true)
	res, err := TranslateAndCheck(noe, binDir)
	if err != nil {
		t.Fatalf("TranslateAndCheck error: %v", err)
	}
	if res.CheckerStatus != kernel.StatusUnknown {
		t.Fatalf("timeout: got %s, want UNKNOWN (note=%s)", res.CheckerStatus, res.CheckerNote)
	}
}

func TestFakeRattleContractAndVerdictRejectionsAreRefuted(t *testing.T) {
	noe := writeSampleNoe(t)
	cases := []struct {
		name   string
		script string
	}{
		{"contract_rejection", "if [ \"$1\" = \"contracts\" ]; then echo \"error: contract violation in main.rt:4: ensures clause failed\" >&2; exit 1; fi; exit 0"},
		{"verdict_rejection", "if [ \"$1\" = \"verdict\" ]; then echo \"error: verdict rejected: open goal in sq\" >&2; exit 1; fi; exit 0"},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			binDir := writeFakeRattleInstall(t, tc.script, true, true, true, true)
			res, err := TranslateAndCheck(noe, binDir)
			if err != nil {
				t.Fatalf("TranslateAndCheck error: %v", err)
			}
			if res.CheckerStatus != kernel.StatusRefuted {
				t.Fatalf("%s: got %s, want REFUTED (note=%s)", tc.name, res.CheckerStatus, res.CheckerNote)
			}
		})
	}
}

func TestFakeRattleSuccessAndVerdictDependencyOrder(t *testing.T) {
	noe := writeSampleNoe(t)
	logFile := filepath.Join(t.TempDir(), "invocations.log")
	script := "echo \"$@\" >> \"" + logFile + "\"\ncase \"$1\" in\n  contracts|theorem|verdict) exit 0 ;;\n  *) echo \"error: unknown step $1\" >&2; exit 1 ;;\nesac"
	binDir := writeFakeRattleInstall(t, script, true, true, true, true)
	res, err := TranslateAndCheck(noe, binDir)
	if err != nil {
		t.Fatalf("TranslateAndCheck error: %v", err)
	}
	if res.CheckerStatus != kernel.StatusChecked {
		t.Fatalf("success: got %s, want CHECKED (note=%s)", res.CheckerStatus, res.CheckerNote)
	}
	if res.CheckerStatus == kernel.StatusProved || res.CheckerStatus == kernel.StatusCertified {
		t.Fatalf("Rattle success must never be PROVED or CERTIFIED")
	}
	if len(res.CheckerCommands) != 3 {
		t.Fatalf("expected 3 Rattle pipeline commands, got %d: %v", len(res.CheckerCommands), res.CheckerCommands)
	}
	gotLog, err := os.ReadFile(logFile)
	if err != nil {
		t.Fatal(err)
	}
	lines := strings.Split(strings.TrimSpace(string(gotLog)), "\n")
	if len(lines) != 3 {
		t.Fatalf("expected 3 invocations in log, got %d: %q", len(lines), string(gotLog))
	}
	// All 3 steps must pass --library-crates core,alloc,std and --logic-hashes.
	for i, line := range lines {
		for _, want := range []string{"--crate-name sample", "--library-crates core,alloc,std", "--logic-hashes "} {
			if !strings.Contains(line, want) {
				t.Errorf("step %d missing %q: %q", i, want, line)
			}
		}
	}
	// Verdict step must pass stdlib theorems dependencies-first, then the program theorem last.
	verdictLine := lines[2]
	idxCore := strings.Index(verdictLine, "core.theorem")
	idxAlloc := strings.Index(verdictLine, "alloc.theorem")
	idxStd := strings.Index(verdictLine, "std.theorem")
	idxProg := strings.Index(verdictLine, "sample.theorem")
	if idxCore < 0 || idxAlloc < 0 || idxStd < 0 || idxProg < 0 {
		t.Fatalf("verdict missing expected theorem inputs: %q", verdictLine)
	}
	if !(idxCore < idxAlloc && idxAlloc < idxStd && idxStd < idxProg) {
		t.Fatalf("verdict theorem order wrong (want core < alloc < std < sample): %q", verdictLine)
	}
	t.Logf("verdict cmd: %s", res.CheckerCommands[2])
}
