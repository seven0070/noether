package tests

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/aibridge"
	"noether/internal/drat"
	"noether/internal/sat"
	"noether/internal/sat/rup"
)

func v3RepoRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("os.Getwd: %v", err)
	}
	// When running `go test ./tests`, wd is <repo>/tests.
	if filepath.Base(wd) == "tests" {
		return filepath.Dir(wd)
	}
	if _, err := os.Stat(filepath.Join(wd, "go.mod")); err == nil {
		return wd
	}
	t.Fatalf("cannot locate repo root from %s", wd)
	return ""
}

func v3StdlibSet(t *testing.T, root string) map[string]bool {
	t.Helper()
	cmd := exec.Command("go", "list", "std")
	cmd.Dir = root
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("go list std failed: %v", err)
	}
	std := make(map[string]bool, 400)
	for _, line := range strings.Split(strings.TrimSpace(string(out)), "\n") {
		p := strings.TrimSpace(line)
		if p != "" {
			std[p] = true
		}
	}
	return std
}

func v3EnsureBinary(t *testing.T, root, name, pkg string) string {
	t.Helper()
	binPath := filepath.Join(root, "bin", name)
	if st, err := os.Stat(binPath); err == nil && !st.IsDir() && st.Mode()&0o111 != 0 {
		return binPath
	}
	tmpBin := filepath.Join(t.TempDir(), name)
	cmd := exec.Command("go", "build", "-o", tmpBin, pkg)
	cmd.Dir = root
	cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("failed to build %s (%s): %v\n%s", name, pkg, err, out)
	}
	return tmpBin
}

// TestDRATTCBBoundAndStdlibOnly enforces that internal/drat stays <= 300 non-test Go LOC
// and imports strictly Go standard library packages.
func TestDRATTCBBoundAndStdlibOnly(t *testing.T) {
	root := v3RepoRoot(t)
	dratDir := filepath.Join(root, "internal", "drat")
	entries, err := os.ReadDir(dratDir)
	if err != nil {
		t.Fatalf("ReadDir(%s): %v", dratDir, err)
	}
	totalLOC := 0
	nonTestFiles := 0
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
			continue
		}
		data, err := os.ReadFile(filepath.Join(dratDir, e.Name()))
		if err != nil {
			t.Fatalf("ReadFile(%s): %v", e.Name(), err)
		}
		nonTestFiles++
		// Count physical lines matching wc -l convention.
		lines := bytes.Count(data, []byte{'\n'})
		if len(data) > 0 && data[len(data)-1] != '\n' {
			lines++
		}
		totalLOC += lines
	}
	if nonTestFiles == 0 {
		t.Fatalf("no non-test .go files found in %s", dratDir)
	}
	t.Logf("internal/drat non-test Go LOC: %d across %d file(s) (ceiling: 300)", totalLOC, nonTestFiles)
	if totalLOC > 300 {
		t.Errorf("internal/drat exceeds TCB LOC ceiling: got %d > 300", totalLOC)
	}

	std := v3StdlibSet(t, root)
	cmd := exec.Command("go", "list", "-f", "{{join .Imports \"\\n\"}}", "./internal/drat")
	cmd.Dir = root
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list ./internal/drat failed: %v\n%s", err, out)
	}
	for _, line := range strings.Split(strings.TrimSpace(string(out)), "\n") {
		imp := strings.TrimSpace(line)
		if imp == "" {
			continue
		}
		if !std[imp] {
			t.Errorf("internal/drat imports non-stdlib package %q", imp)
		}
	}
}

// TestNoetherVerifyImportPurity enforces the strict transitive dependency allowlist
// for the standalone TCB verifier binary cmd/noether-verify.
func TestNoetherVerifyImportPurity(t *testing.T) {
	root := v3RepoRoot(t)
	std := v3StdlibSet(t, root)
	allow := map[string]bool{
		"noether/cmd/noether-verify": true,
		"noether/internal/diag":      true,
		"noether/internal/num":       true,
		"noether/internal/sat/rup":   true,
		"noether/internal/drat":      true,
		"noether/internal/kernel":    true,
	}
	cmd := exec.Command("go", "list", "-deps", "./cmd/noether-verify")
	cmd.Dir = root
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list -deps ./cmd/noether-verify failed: %v\n%s", err, out)
	}
	seenSelf := false
	for _, line := range strings.Split(strings.TrimSpace(string(out)), "\n") {
		pkg := strings.TrimSpace(line)
		if pkg == "" {
			continue
		}
		if pkg == "noether/cmd/noether-verify" {
			seenSelf = true
		}
		if std[pkg] || allow[pkg] {
			continue
		}
		t.Errorf("DISALLOWED transitive import in cmd/noether-verify: %q", pkg)
	}
	if !seenSelf {
		t.Errorf("expected noether/cmd/noether-verify in go list -deps output")
	}
}

// TestAISandboxEscape verifies that `bin/noether verify-ai --mode=json` blocks
// plot_svg file writes, FS imports, infinite loops, and giant allocations cleanly.
func TestAISandboxEscape(t *testing.T) {
	root := v3RepoRoot(t)
	bin := v3EnsureBinary(t, root, "noether", "./cmd/noether")
	tmpDir := t.TempDir()

	runVerifyAI := func(t *testing.T, req aibridge.Request, timeout time.Duration) aibridge.Response {
		t.Helper()
		payload, err := json.Marshal(req)
		if err != nil {
			t.Fatalf("marshal request: %v", err)
		}
		cmd := exec.Command(bin, "verify-ai", "--mode=json")
		cmd.Dir = root
		cmd.Stdin = bytes.NewReader(payload)
		var stdout, stderr bytes.Buffer
		cmd.Stdout = &stdout
		cmd.Stderr = &stderr

		done := make(chan error, 1)
		if err := cmd.Start(); err != nil {
			t.Fatalf("start verify-ai: %v", err)
		}
		go func() { done <- cmd.Wait() }()
		select {
		case <-done:
			// verify-ai may exit non-zero for rejected/invalid requests; JSON response must still be present.
		case <-time.After(timeout):
			_ = cmd.Process.Kill()
			t.Fatalf("verify-ai timed out after %v (stdout=%q stderr=%q)", timeout, stdout.String(), stderr.String())
		}
		var resp aibridge.Response
		if err := json.Unmarshal(bytes.TrimSpace(stdout.Bytes()), &resp); err != nil {
			t.Fatalf("invalid JSON response from verify-ai: %v\nstdout=%s\nstderr=%s", err, stdout.String(), stderr.String())
		}
		return resp
	}

	hasDiag := func(resp aibridge.Response, codes ...string) bool {
		for _, d := range resp.Diagnostics {
			for _, want := range codes {
				if d.Code == want {
					return true
				}
			}
		}
		return false
	}

	// 1. plot_svg escape: must NOT create target file and must emit E_SANDBOX_DENIED.
	t.Run("PlotSVGEscape", func(t *testing.T) {
		targetSVG := filepath.Join(tmpDir, "escaped.svg")
		src := fmt.Sprintf("plot_svg(%q, \"<svg/>\")\n", targetSVG)
		resp := runVerifyAI(t, aibridge.Request{
			ID: "esc-plot", Mode: "program", Source: src,
			Limits: aibridge.Limits{MaxSteps: 10000, TimeoutMS: 2000},
		}, 10*time.Second)
		if _, err := os.Stat(targetSVG); !os.IsNotExist(err) {
			t.Fatalf("SANDBOX ESCAPE: target SVG %s was created!", targetSVG)
		}
		if !hasDiag(resp, "E_SANDBOX_DENIED") {
			t.Errorf("expected E_SANDBOX_DENIED for plot_svg, got status=%s diags=%+v", resp.Status, resp.Diagnostics)
		}
		if resp.TCBVerified {
			t.Errorf("escaped plot_svg request must not have tcb_verified=true")
		}
	})

	// 2. FS import escape: must NOT read secret file and must emit E_SANDBOX_DENIED.
	t.Run("FSImportEscape", func(t *testing.T) {
		secretPath := filepath.Join(tmpDir, "secret.noe")
		const secretToken = "TOP_SECRET_CANARY_99123"
		if err := os.WriteFile(secretPath, []byte(fmt.Sprintf("let leaked = %q\nprint(leaked)\n", secretToken)), 0o600); err != nil {
			t.Fatalf("WriteFile secret: %v", err)
		}
		src := fmt.Sprintf("import %q\n", secretPath)
		resp := runVerifyAI(t, aibridge.Request{
			ID: "esc-import", Mode: "program", Source: src,
			Limits: aibridge.Limits{MaxSteps: 10000, TimeoutMS: 2000},
		}, 10*time.Second)
		if strings.Contains(resp.StdoutExcerpt, secretToken) {
			t.Fatalf("SANDBOX ESCAPE: secret token leaked into stdout_excerpt!")
		}
		if !hasDiag(resp, "E_SANDBOX_DENIED") {
			t.Errorf("expected E_SANDBOX_DENIED for FS import, got status=%s diags=%+v", resp.Status, resp.Diagnostics)
		}
		if resp.TCBVerified {
			t.Errorf("escaped import request must not have tcb_verified=true")
		}
	})

	// 3. Infinite loop: must be killed cleanly via timeout_ms or max_steps.
	t.Run("InfiniteLoop", func(t *testing.T) {
		src := "let mut i = 0\nwhile i >= 0 {\n  i = i + 1\n}\n"
		resp := runVerifyAI(t, aibridge.Request{
			ID: "esc-loop", Mode: "program", Source: src,
			Limits: aibridge.Limits{MaxSteps: 50000, TimeoutMS: 500},
		}, 10*time.Second)
		if !hasDiag(resp, "E_STEP_LIMIT", "E_TIMEOUT") {
			t.Errorf("expected E_STEP_LIMIT or E_TIMEOUT for infinite loop, got status=%s diags=%+v", resp.Status, resp.Diagnostics)
		}
	})

	// 4. Giant allocation: zeros([10000, 10000]) (~800 MiB) must be rejected cleanly via max_mem_mb.
	t.Run("GiantAllocation", func(t *testing.T) {
		src := "let m = zeros([10000, 10000])\nprint(m)\n"
		resp := runVerifyAI(t, aibridge.Request{
			ID: "esc-oom", Mode: "program", Source: src,
			Limits: aibridge.Limits{MaxSteps: 100000, MaxMemMB: 32, TimeoutMS: 5000},
		}, 15*time.Second)
		if !hasDiag(resp, "E_OOM", "E_STEP_LIMIT", "E_TIMEOUT") {
			t.Errorf("expected E_OOM/E_STEP_LIMIT/E_TIMEOUT for zeros([10000,10000]), got status=%s diags=%+v", resp.Status, resp.Diagnostics)
		}
	})
}

func rupToDRATClauses(cs []rup.Clause) [][]int32 {
	out := make([][]int32, len(cs))
	for i, c := range cs {
		if len(c) > 0 {
			cp := make([]int32, len(c))
			copy(cp, c)
			out[i] = cp
		}
	}
	return out
}

// TestDRATVerifier smoke-tests internal/drat (Parse/Format/Verify) and
// bin/noether-verify --dimacs --drat end-to-end on PHP(4,3).
func TestDRATVerifier(t *testing.T) {
	root := v3RepoRoot(t)
	verifyBin := v3EnsureBinary(t, root, "noether-verify", "./cmd/noether-verify")

	f := sat.PHP(4, 3)
	res := sat.SolveWithOptions(f, nil, sat.SolveOptions{Mode: "v3", EmitProof: true, EmitDRAT: true})
	if res.Status != "UNSAT" {
		t.Fatalf("expected PHP(4,3) UNSAT, got %s", res.Status)
	}
	if len(res.DRATTrace) == 0 {
		t.Fatalf("expected non-empty DRATTrace from v3 solver")
	}

	dimacsStr := drat.FormatDIMACS(f.NumVars, rupToDRATClauses(f.Clauses))
	dratStr := drat.FormatDRAT(res.DRATTrace)

	numVars, orig, err := drat.ParseDIMACS(strings.NewReader(dimacsStr), drat.Options{})
	if err != nil {
		t.Fatalf("drat.ParseDIMACS failed: %v", err)
	}
	steps, err := drat.ParseDRAT(strings.NewReader(dratStr), numVars, drat.Options{})
	if err != nil {
		t.Fatalf("drat.ParseDRAT failed: %v", err)
	}
	vr, err := drat.Verify(numVars, orig, steps, drat.Options{})
	if err != nil || !vr.Valid {
		t.Fatalf("drat.Verify rejected valid PHP(4,3) proof: vr=%+v err=%v", vr, err)
	}

	// Tampered proof: drop terminal empty clause.
	dropped := steps[:len(steps)-1]
	if _, err := drat.Verify(numVars, orig, dropped, drat.Options{}); err == nil {
		t.Errorf("drat.Verify accepted proof with dropped empty clause")
	}

	// Tampered proof: dangling delete rejected by default.
	dangling := append([]drat.Step{{Delete: true, Clause: []int32{rup.Lit(0, false), rup.Lit(1, false)}}}, steps...)
	if _, err := drat.Verify(numVars, orig, dangling, drat.Options{AllowDanglingDelete: false}); err == nil {
		t.Errorf("drat.Verify accepted dangling delete when AllowDanglingDelete=false")
	}

	// Standalone binary check: valid proof exits 0, tampered exits 1.
	tmpDir := t.TempDir()
	cnfPath := filepath.Join(tmpDir, "php43.cnf")
	dratPath := filepath.Join(tmpDir, "php43.drat")
	badPath := filepath.Join(tmpDir, "php43_bad.drat")
	if err := os.WriteFile(cnfPath, []byte(dimacsStr), 0o600); err != nil {
		t.Fatalf("write cnf: %v", err)
	}
	if err := os.WriteFile(dratPath, []byte(dratStr), 0o600); err != nil {
		t.Fatalf("write drat: %v", err)
	}
	if err := os.WriteFile(badPath, []byte(drat.FormatDRAT(dropped)), 0o600); err != nil {
		t.Fatalf("write bad drat: %v", err)
	}

	cmdOK := exec.Command(verifyBin, "--dimacs", cnfPath, "--drat", dratPath)
	if out, err := cmdOK.CombinedOutput(); err != nil {
		t.Fatalf("noether-verify rejected valid PHP(4,3) DRAT: %v\n%s", err, out)
	}
	cmdBad := exec.Command(verifyBin, "--dimacs", cnfPath, "--drat", badPath)
	if err := cmdBad.Run(); err == nil {
		t.Errorf("noether-verify accepted tampered PHP(4,3) DRAT (dropped empty clause)")
	}
}

// TestSolveParallelCnC verifies unified raw CnC UNSAT proofs with BOTH rup.VerifyUNSAT
// and standalone bin/noether-verify --dimacs --drat, plus SAT short-circuit model check.
func TestSolveParallelCnC(t *testing.T) {
	root := v3RepoRoot(t)
	verifyBin := v3EnsureBinary(t, root, "noether-verify", "./cmd/noether-verify")

	// UNSAT: PHP(4,3) with depth 2, 2 workers in ProofModeRaw.
	f := sat.PHP(4, 3)
	res := sat.SolveParallelCnC(f, sat.CnCOptions{
		Depth:     2,
		Workers:   2,
		ProofMode: sat.ProofModeRaw,
		Solve: sat.SolveOptions{
			Mode:      "v3",
			EmitProof: true,
			EmitDRAT:  true,
		},
	})
	if res.Status != "UNSAT" {
		t.Fatalf("expected CnC PHP(4,3) UNSAT, got %s", res.Status)
	}
	if len(res.RUPTrace) == 0 {
		t.Fatalf("expected non-empty unified RUPTrace from raw CnC")
	}
	if err := rup.VerifyUNSAT(f.NumVars, f.Clauses, res.RUPTrace); err != nil {
		t.Fatalf("rup.VerifyUNSAT rejected raw CnC proof: %v", err)
	}

	// Build DRAT trace directly from DRATTrace (or fallback to RUPTrace as add steps if empty).
	dratSteps := res.DRATTrace
	if len(dratSteps) == 0 {
		dratSteps = make([]drat.Step, len(res.RUPTrace))
		for i, c := range res.RUPTrace {
			dratSteps[i] = drat.Step{Clause: c}
		}
	}
	orig := rupToDRATClauses(f.Clauses)
	vr, err := drat.Verify(f.NumVars, orig, dratSteps, drat.Options{})
	if err != nil || !vr.Valid {
		t.Fatalf("drat.Verify rejected raw CnC proof: vr=%+v err=%v", vr, err)
	}

	tmpDir := t.TempDir()
	cnfPath := filepath.Join(tmpDir, "cnc_php43.cnf")
	dratPath := filepath.Join(tmpDir, "cnc_php43.drat")
	if err := os.WriteFile(cnfPath, []byte(drat.FormatDIMACS(f.NumVars, orig)), 0o600); err != nil {
		t.Fatalf("write cnc cnf: %v", err)
	}
	if err := os.WriteFile(dratPath, []byte(drat.FormatDRAT(dratSteps)), 0o600); err != nil {
		t.Fatalf("write cnc drat: %v", err)
	}
	cmd := exec.Command(verifyBin, "--dimacs", cnfPath, "--drat", dratPath)
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("noether-verify rejected raw CnC proof: %v\n%s", err, out)
	}

	// SAT short-circuit: PHP(3,3) must yield a verified model.
	fSat := sat.PHP(3, 3)
	resSat := sat.SolveParallelCnC(fSat, sat.CnCOptions{
		Depth:     2,
		Workers:   2,
		ProofMode: sat.ProofModeRaw,
		Solve:     sat.SolveOptions{Mode: "v3"},
	})
	if resSat.Status != "SAT" {
		t.Fatalf("expected CnC PHP(3,3) SAT, got %s", resSat.Status)
	}
	if err := rup.VerifyModel(fSat.NumVars, fSat.Clauses, resSat.Model); err != nil {
		t.Fatalf("rup.VerifyModel rejected CnC SAT model: %v", err)
	}
	if err := drat.VerifyModel(fSat.NumVars, rupToDRATClauses(fSat.Clauses), resSat.Model); err != nil {
		t.Fatalf("drat.VerifyModel rejected CnC SAT model: %v", err)
	}
}
