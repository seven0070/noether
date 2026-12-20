package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/kernel"
	"noether/internal/sat/rup"
)

const testSourceSHA = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

func writeTestCertV1(t *testing.T, path string) *kernel.Cert {
	t.Helper()
	ev, err := json.Marshal(kernel.ReflEvidence{Expr: "x"})
	if err != nil {
		t.Fatal(err)
	}
	c := kernel.FinalizeCert(testSourceSHA, []kernel.Obligation{
		{
			ID:       "obl-1",
			Status:   kernel.StatusProved,
			Rule:     kernel.RuleRefl,
			Goal:     "x == x",
			Evidence: ev,
		},
	})
	if err := kernel.WriteJSON(path, c); err != nil {
		t.Fatal(err)
	}
	return c
}

func writeTestCertV2(t *testing.T, path string) *kernel.Cert {
	t.Helper()
	ev, err := json.Marshal(kernel.SatModelEvidence{
		NumVars: 2,
		Clauses: []rup.Clause{{rup.Lit(0, false), rup.Lit(1, false)}},
		Model:   []bool{true, false},
	})
	if err != nil {
		t.Fatal(err)
	}
	c := kernel.FinalizeCertV2(testSourceSHA, []kernel.Obligation{
		{
			ID:       "obl-v2-1",
			Status:   kernel.StatusProved,
			Rule:     kernel.RuleSatModel,
			Goal:     "sat(x0 | x1)",
			Evidence: ev,
		},
	})
	if err := kernel.WriteJSON(path, c); err != nil {
		t.Fatal(err)
	}
	return c
}

func writeFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatal(err)
	}
}

func execRun(args ...string) (int, string, string) {
	var outBuf, errBuf bytes.Buffer
	code := run(args, &outBuf, &errBuf)
	return code, outBuf.String(), errBuf.String()
}

func TestCertMode(t *testing.T) {
	dir := t.TempDir()
	v1Path := filepath.Join(dir, "valid_v1.cert.json")
	c1 := writeTestCertV1(t, v1Path)

	v2Path := filepath.Join(dir, "valid_v2.cert.json")
	writeTestCertV2(t, v2Path)

	// Valid cert/v1 (text & JSON).
	code, out, stderr := execRun("--cert", v1Path)
	if code != 0 || !strings.Contains(out, "VALID cert") {
		t.Fatalf("valid v1 failed: code=%d out=%q err=%q", code, out, stderr)
	}
	code, out, stderr = execRun("--cert", v1Path, "--json")
	if code != 0 {
		t.Fatalf("valid v1 json failed: code=%d err=%q", code, stderr)
	}
	var rep verifyReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid json output: %v\n%s", err, out)
	}
	if !rep.Valid || rep.Mode != "cert" || rep.Schema != kernel.SchemaV1 || rep.Digest != c1.KernelDigestSHA256 {
		t.Fatalf("unexpected cert v1 report: %+v", rep)
	}

	// Valid cert/v2.
	code, out, stderr = execRun("--cert", v2Path, "--json")
	if code != 0 {
		t.Fatalf("valid v2 failed: code=%d out=%q err=%q", code, out, stderr)
	}
	rep = verifyReport{}
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid json output: %v", err)
	}
	if !rep.Valid || rep.Schema != kernel.SchemaV2 {
		t.Fatalf("unexpected cert v2 report: %+v", rep)
	}

	// Tampered digest.
	raw, err := os.ReadFile(v1Path)
	if err != nil {
		t.Fatal(err)
	}
	tampered := strings.Replace(string(raw), c1.KernelDigestSHA256, strings.Repeat("a", 64), 1)
	tamperedPath := filepath.Join(dir, "tampered.cert.json")
	writeFile(t, tamperedPath, tampered)

	code, out, _ = execRun("--cert", tamperedPath, "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 for tampered cert, got %d (out=%q)", code, out)
	}
	rep = verifyReport{}
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid json output on tampered cert: %v", err)
	}
	if rep.Valid || rep.Error == "" {
		t.Fatalf("expected invalid report with error, got %+v", rep)
	}

	// Missing cert file.
	code, _, _ = execRun("--cert", filepath.Join(dir, "missing.cert.json"))
	if code != 1 {
		t.Fatalf("expected exit 1 for missing cert, got %d", code)
	}
}

func TestDIMACSDRATMode(t *testing.T) {
	dir := t.TempDir()

	// PHP(2,1): 2 pigeons, 1 hole (UNSAT via pure RUP).
	cnf := "p cnf 2 3\n1 0\n2 0\n-1 -2 0\n"
	rupProof := "0\n"
	cnfPath := filepath.Join(dir, "php21.cnf")
	dratPath := filepath.Join(dir, "php21.drat")
	writeFile(t, cnfPath, cnf)
	writeFile(t, dratPath, rupProof)

	code, out, stderr := execRun("--dimacs", cnfPath, "--drat", dratPath, "--json")
	if code != 0 {
		t.Fatalf("valid RUP DRAT failed: code=%d out=%q err=%q", code, out, stderr)
	}
	var rep verifyReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid json: %v\n%s", err, out)
	}
	if !rep.Valid || rep.Mode != "drat" || rep.Status != "UNSAT" || rep.RUPSteps < 1 {
		t.Fatalf("unexpected drat report: %+v", rep)
	}

	// Genuine RAT + RUP UNSAT proof on PHP(3,2) (vars 1..6) with fresh var 7:
	// "7 0" is NOT RUP (no DL-0 conflict under -7), so it exercises the RAT checker.
	php32 := strings.Join([]string{
		"p cnf 7 9",
		"1 2 0", "3 4 0", "5 6 0",
		"-1 -3 0", "-1 -5 0", "-3 -5 0",
		"-2 -4 0", "-2 -6 0", "-4 -6 0",
	}, "\n") + "\n"
	php32Path := filepath.Join(dir, "php32_rat.cnf")
	ratProofPath := filepath.Join(dir, "php32_rat.drat")
	writeFile(t, php32Path, php32)
	writeFile(t, ratProofPath, "7 0\n1 0\n0\n")

	code, out, stderr = execRun("--dimacs", php32Path, "--drat", ratProofPath, "--json")
	if code != 0 {
		t.Fatalf("valid RAT DRAT failed: code=%d out=%q err=%q", code, out, stderr)
	}
	rep = verifyReport{}
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid json: %v\n%s", err, out)
	}
	if !rep.Valid || rep.RATSteps < 1 || rep.RUPSteps < 1 {
		t.Fatalf("expected RATSteps>=1 and RUPSteps>=1, got %+v", rep)
	}

	// Dangling delete strictly rejected by default, allowed with flag.
	danglePath := filepath.Join(dir, "dangle.drat")
	writeFile(t, danglePath, "d 1 2 0\n0\n")

	code, out, _ = execRun("--dimacs", cnfPath, "--drat", danglePath, "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 on dangling delete, got %d (out=%q)", code, out)
	}
	code, out, stderr = execRun("--dimacs", cnfPath, "--drat", danglePath, "--allow-dangling-delete", "--json")
	if code != 0 {
		t.Fatalf("expected exit 0 with --allow-dangling-delete, got %d (out=%q err=%q)", code, out, stderr)
	}
	rep = verifyReport{}
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid json: %v", err)
	}
	if !rep.Valid || !rep.AllowDanglingDel {
		t.Fatalf("unexpected dangling-delete report: %+v", rep)
	}

	// Missing terminal empty clause.
	badDRATPath := filepath.Join(dir, "bad.drat")
	writeFile(t, badDRATPath, "1 2 0\n")
	code, _, _ = execRun("--dimacs", cnfPath, "--drat", badDRATPath)
	if code != 1 {
		t.Fatalf("expected exit 1 for DRAT missing empty clause, got %d", code)
	}

	satCNFPath := filepath.Join(dir, "sat.cnf")
	writeFile(t, satCNFPath, "p cnf 2 1\n1 2 0\n")
	fakeProof := filepath.Join(dir, "fake.drat")
	writeFile(t, fakeProof, "0\n")
	code, out, _ = execRun("--dimacs", satCNFPath, "--drat", fakeProof, "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 for invalid DRAT on SAT formula, got %d (out=%q)", code, out)
	}

	// Text output check.
	code, out, _ = execRun("--dimacs", cnfPath, "--drat", dratPath)
	if code != 0 || !strings.Contains(out, "VALID drat") {
		t.Fatalf("expected VALID drat text output, got code=%d out=%q", code, out)
	}
}

func TestDIMACSModelMode(t *testing.T) {
	dir := t.TempDir()
	cnfPath := filepath.Join(dir, "sat.cnf")
	writeFile(t, cnfPath, "p cnf 3 2\n1 2 0\n-2 3 0\n")

	cases := []struct {
		name     string
		body     string
		wantCode int
	}{
		{"bool_array_valid", `[true, false, true]`, 0},
		{"bool_object_valid", `{"model": [false, true, true]}`, 0},
		{"signed_ints_valid", `[1, -2, 3]`, 0},
		{"signed_ints_reordered_valid", `{"model": [3, -1, 2]}`, 0},
		{"bool_array_unsat", `[false, false, false]`, 1},
		{"signed_ints_unsat", `[-1, 2, -3]`, 1},
		{"wrong_length", `[true, false]`, 1},
		{"signed_zero_rejected", `[0, 1, 2]`, 1},
		{"signed_dup_rejected", `[1, 1, 2]`, 1},
		{"signed_missing_var", `[1, -2]`, 1},
		{"signed_oob", `[1, -2, 4]`, 1},
		{"unknown_key_rejected", `{"model": [true, false, true], "extra": 1}`, 1},
		{"dup_key_rejected", `{"model": [true, false, true], "MODEL": [true, false, true]}`, 1},
		{"trailing_garbage_rejected", `[true, false, true] true`, 1},
		{"null_model_rejected", `{"model": null}`, 1},
		{"bool_array_null_elem_rejected", `[true, null, false]`, 1},
		{"bool_array_all_null_rejected", `[null, null, null]`, 1},
		{"bool_object_null_elem_rejected", `{"model": [true, null, false]}`, 1},
		{"bool_object_all_null_rejected", `{"model": [null, null, null]}`, 1},
		{"signed_ints_null_elem_rejected", `[1, null, 3]`, 1},
		{"empty_file_rejected", `   `, 1},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			mp := filepath.Join(dir, tc.name+".model.json")
			writeFile(t, mp, tc.body)
			code, out, stderr := execRun("--dimacs", cnfPath, "--model", mp, "--json")
			if code != tc.wantCode {
				t.Fatalf("%s: got code=%d want=%d out=%q err=%q", tc.name, code, tc.wantCode, out, stderr)
			}
			var rep verifyReport
			if err := json.Unmarshal([]byte(out), &rep); err != nil {
				t.Fatalf("%s: invalid json: %v\n%s", tc.name, err, out)
			}
			if rep.Valid != (tc.wantCode == 0) {
				t.Fatalf("%s: rep.Valid=%v mismatch with wantCode=%d", tc.name, rep.Valid, tc.wantCode)
			}
			if tc.wantCode == 0 && rep.Status != "SAT" {
				t.Fatalf("%s: expected status SAT, got %q", tc.name, rep.Status)
			}
		})
	}
}

func TestBatchMode(t *testing.T) {
	dir := t.TempDir()
	goodDir := filepath.Join(dir, "good")
	if err := os.MkdirAll(goodDir, 0o755); err != nil {
		t.Fatal(err)
	}

	// 1. Valid cert.
	writeTestCertV1(t, filepath.Join(goodDir, "a.cert.json"))
	// 2. Valid UNSAT pair.
	writeFile(t, filepath.Join(goodDir, "b_unsat.cnf"), "p cnf 2 3\n1 0\n2 0\n-1 -2 0\n")
	writeFile(t, filepath.Join(goodDir, "b_unsat.drat"), "0\n")
	// 3. Valid SAT pair (nested subdir).
	writeFile(t, filepath.Join(goodDir, "sub", "c_sat.cnf"), "p cnf 2 1\n1 -2 0\n")
	writeFile(t, filepath.Join(goodDir, "sub", "c_sat.model.json"), `[true, true]`)

	// Directory batch — all valid.
	code, out, stderr := execRun("--batch", goodDir, "--json")
	if code != 0 {
		t.Fatalf("good batch failed: code=%d out=%q err=%q", code, out, stderr)
	}
	var br batchReport
	if err := json.Unmarshal([]byte(out), &br); err != nil {
		t.Fatalf("invalid batch json: %v\n%s", err, out)
	}
	if !br.Valid || br.Total != 3 || br.Passed != 3 || br.Failed != 0 {
		t.Fatalf("unexpected good batch report: %+v", br)
	}

	// Text output check.
	code, out, _ = execRun("--batch", goodDir)
	if code != 0 || !strings.Contains(out, "VALID batch") || !strings.Contains(out, "total=3 passed=3 failed=0") {
		t.Fatalf("unexpected text batch output: code=%d out=%q", code, out)
	}

	// Manifest batch — all valid.
	manifestPath := filepath.Join(goodDir, "manifest.txt")
	manifest := strings.Join([]string{
		"# sample manifest",
		"",
		"a.cert.json",
		"b_unsat.cnf b_unsat.drat",
		"sub/c_sat.cnf\tsub/c_sat.model.json",
	}, "\n") + "\n"
	writeFile(t, manifestPath, manifest)

	code, out, stderr = execRun("--batch", manifestPath, "--json")
	if code != 0 {
		t.Fatalf("manifest batch failed: code=%d out=%q err=%q", code, out, stderr)
	}
	br = batchReport{}
	if err := json.Unmarshal([]byte(out), &br); err != nil {
		t.Fatalf("invalid manifest json: %v", err)
	}
	if !br.Valid || br.Total != 3 || br.Passed != 3 || br.Failed != 0 {
		t.Fatalf("unexpected manifest report: %+v", br)
	}

	// Mixed batch with one tampered model + one orphan DRAT.
	badDir := filepath.Join(dir, "bad")
	writeTestCertV1(t, filepath.Join(badDir, "ok.cert.json"))
	writeFile(t, filepath.Join(badDir, "bad.cnf"), "p cnf 2 1\n1 2 0\n")
	writeFile(t, filepath.Join(badDir, "bad.model.json"), `[false, false]`)
	writeFile(t, filepath.Join(badDir, "orphan.drat"), "0\n")

	code, out, _ = execRun("--batch", badDir, "--json")
	if code != 1 {
		t.Fatalf("expected exit 1 for bad batch, got %d (out=%q)", code, out)
	}
	br = batchReport{}
	if err := json.Unmarshal([]byte(out), &br); err != nil {
		t.Fatalf("invalid bad batch json: %v", err)
	}
	if br.Valid || br.Total != 3 || br.Passed != 1 || br.Failed != 2 {
		t.Fatalf("unexpected bad batch report: %+v", br)
	}

	// Empty directory fails with exit 1.
	emptyDir := filepath.Join(dir, "empty")
	if err := os.MkdirAll(emptyDir, 0o755); err != nil {
		t.Fatal(err)
	}
	code, _, _ = execRun("--batch", emptyDir)
	if code != 1 {
		t.Fatalf("expected exit 1 for empty batch dir, got %d", code)
	}
}

func TestTCBInfoMode(t *testing.T) {
	code, out, stderr := execRun("--tcb-info", "--json")
	if code != 0 {
		t.Fatalf("tcb-info json failed: code=%d err=%q", code, stderr)
	}
	var rep tcbInfoReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("invalid tcb-info json: %v\n%s", err, out)
	}
	if !rep.ZeroExtDeps || rep.ExternalDeps != 0 || len(rep.SHA256) != 64 {
		t.Fatalf("unexpected tcb-info report: %+v", rep)
	}
	exeBytes, err := os.ReadFile(rep.Executable)
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(exeBytes)
	if got := hex.EncodeToString(sum[:]); got != rep.SHA256 {
		t.Fatalf("executable SHA-256 mismatch: got %s want %s", rep.SHA256, got)
	}

	wantPkgs := map[string]bool{
		"noether/cmd/noether-verify": true,
		"noether/internal/diag":      true,
		"noether/internal/drat":      true,
		"noether/internal/kernel":    true,
		"noether/internal/num":       true,
		"noether/internal/sat/rup":   true,
	}
	if len(rep.Packages) != len(wantPkgs) {
		t.Fatalf("unexpected TCB package count: %v", rep.Packages)
	}
	for _, p := range rep.Packages {
		if !wantPkgs[p] {
			t.Fatalf("unexpected TCB package %q", p)
		}
	}

	// Text output check.
	code, out, _ = execRun("--tcb-info")
	if code != 0 || !strings.Contains(out, rep.SHA256) || !strings.Contains(out, "zero_external_deps=true") {
		t.Fatalf("unexpected tcb-info text output: code=%d out=%q", code, out)
	}
}

func TestUsageExitCode2(t *testing.T) {
	cases := [][]string{
		{},
		{"--unknown-flag"},
		{"positional"},
		{"--cert", "a.json", "--tcb-info"},
		{"--dimacs", "a.cnf"},
		{"--drat", "a.drat"},
		{"--model", "a.json"},
		{"--dimacs", "a.cnf", "--drat", "a.drat", "--model", "a.json"},
		{"--cert", "a.json", "--allow-dangling-delete"},
	}
	for _, args := range cases {
		code, _, _ := execRun(args...)
		if code != 2 {
			t.Fatalf("args %v: got exit code %d, want 2", args, code)
		}
	}
}

func TestBinaryExitCodesAndTCBHash(t *testing.T) {
	dir := t.TempDir()
	bin := filepath.Join(dir, "noether-verify")
	build := exec.Command("go", "build", "-o", bin, ".")
	build.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("go build failed: %v\n%s", err, string(out))
	}

	// Exit 2 on no args.
	cmd := exec.Command(bin)
	if err := cmd.Run(); err == nil || cmd.ProcessState.ExitCode() != 2 {
		t.Fatalf("expected exit 2, got err=%v code=%d", err, cmd.ProcessState.ExitCode())
	}

	// Exit 0 on --tcb-info and SHA-256 matches built binary.
	out, err := exec.Command(bin, "--tcb-info", "--json").Output()
	if err != nil {
		t.Fatalf("binary --tcb-info failed: %v", err)
	}
	var rep tcbInfoReport
	if err := json.Unmarshal(out, &rep); err != nil {
		t.Fatalf("invalid json: %v\n%s", err, string(out))
	}
	binBytes, err := os.ReadFile(bin)
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(binBytes)
	if rep.SHA256 != hex.EncodeToString(sum[:]) {
		t.Fatalf("binary SHA-256 mismatch: rep=%s disk=%s", rep.SHA256, hex.EncodeToString(sum[:]))
	}

	// Exit 0 on valid cert, Exit 1 on missing cert.
	certPath := filepath.Join(dir, "ok.cert.json")
	writeTestCertV1(t, certPath)
	if err := exec.Command(bin, "--cert", certPath).Run(); err != nil {
		t.Fatalf("binary --cert valid failed: %v", err)
	}
	cmdBad := exec.Command(bin, "--cert", filepath.Join(dir, "nope.cert.json"))
	if err := cmdBad.Run(); err == nil || cmdBad.ProcessState.ExitCode() != 1 {
		t.Fatalf("expected exit 1, got err=%v code=%d", err, cmdBad.ProcessState.ExitCode())
	}
}

func TestDIMACSShortHeaderNoPanic(t *testing.T) {
	dir := t.TempDir()
	dratPath := filepath.Join(dir, "empty.drat")
	writeFile(t, dratPath, "0\n")

	for _, tc := range []struct {
		name string
		cnf  string
	}{
		{"p_only", "p\n"},
		{"p_cnf", "p cnf\n"},
		{"p_cnf_2", "p cnf 2\n"},
		{"p_cnf_1_padded", "  p   cnf   1  \n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cnfPath := filepath.Join(dir, tc.name+".cnf")
			writeFile(t, cnfPath, tc.cnf)
			code, out, stderr := execRun("--dimacs", cnfPath, "--drat", dratPath, "--json")
			if code != 1 {
				t.Fatalf("%s: expected exit 1, got %d (out=%q err=%q)", tc.name, code, out, stderr)
			}
			var rep verifyReport
			if err := json.Unmarshal([]byte(out), &rep); err != nil {
				t.Fatalf("%s: invalid json: %v\n%s", tc.name, err, out)
			}
			if rep.Valid || !strings.Contains(rep.Error, "bad header") {
				t.Fatalf("%s: expected bad header error, got %+v", tc.name, rep)
			}
		})
	}
}
