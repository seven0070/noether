package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/drat"
	"noether/internal/kernel"
)

func runCLIWithStdin(t *testing.T, bin, stdin string, args ...string) (int, string, string) {
	t.Helper()
	cmd := exec.Command(bin, args...)
	cmd.Stdin = strings.NewReader(stdin)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	code := 0
	if err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			code = ee.ExitCode()
		} else {
			t.Fatalf("exec %v failed: %v", args, err)
		}
	}
	return code, stdout.String(), stderr.String()
}

func TestVerifyAISubcommand(t *testing.T) {
	bin := buildTestCLI(t)

	// 1) --mode=json valid conjecture -> PROVED + tcb_verified=true
	reqOK := `{"id":"t-ok","mode":"conjecture","source":"theorem add_comm(x: Int) { x + 1 == 1 + x } by auto\n","strict":true}`
	code, stdout, stderr := runCLIWithStdin(t, bin, reqOK, "verify-ai", "--mode=json")
	if code != 0 {
		t.Fatalf("verify-ai json ok: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	var resp struct {
		ID          string `json:"id"`
		Status      string `json:"status"`
		CertValid   bool   `json:"cert_valid"`
		TCBVerified bool   `json:"tcb_verified"`
		Diagnostics []struct {
			Code string `json:"code"`
		} `json:"diagnostics"`
	}
	if err := json.Unmarshal([]byte(stdout), &resp); err != nil {
		t.Fatalf("verify-ai json invalid output: %v\n%s", err, stdout)
	}
	if resp.ID != "t-ok" || resp.Status != "PROVED" || !resp.CertValid || !resp.TCBVerified {
		t.Fatalf("verify-ai json unexpected response: %+v", resp)
	}

	// 2) --mode=json invalid JSON -> INVALID + E_INVALID_REQUEST
	code, stdout, stderr = runCLIWithStdin(t, bin, `{"id":"bad","mode":"program","id":"dup"}`, "verify-ai", "--mode=json")
	if code != 0 {
		t.Fatalf("verify-ai dup key: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	if err := json.Unmarshal([]byte(stdout), &resp); err != nil {
		t.Fatalf("verify-ai dup key invalid json: %v\n%s", err, stdout)
	}
	if resp.Status != "INVALID" {
		t.Fatalf("verify-ai dup key: want INVALID, got %+v", resp)
	}

	// 3) --mode=json sandbox escape (plot_svg) -> E_SANDBOX_DENIED, no file written
	target := filepath.Join(t.TempDir(), "escape.svg")
	escReq := `{"id":"esc","mode":"program","source":"plot_svg(\"` + filepath.ToSlash(target) + `\", \"<svg/>\")\n","strict":true}`
	code, stdout, stderr = runCLIWithStdin(t, bin, escReq, "verify-ai", "--mode=json")
	if code != 0 {
		t.Fatalf("verify-ai sandbox escape: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	if !strings.Contains(stdout, "E_SANDBOX_DENIED") {
		t.Fatalf("verify-ai sandbox escape missing E_SANDBOX_DENIED: %s", stdout)
	}
	if _, err := os.Stat(target); !os.IsNotExist(err) {
		t.Fatalf("verify-ai sandbox escape created %s", target)
	}

	// 3b) --mode=auto routes single JSON request cleanly
	code, stdout, stderr = runCLIWithStdin(t, bin, reqOK, "verify-ai", "--mode=auto")
	if code != 0 || !strings.Contains(stdout, `"PROVED"`) {
		t.Fatalf("verify-ai auto json failed: code=%d stderr=%s out=%s", code, stderr, stdout)
	}

	// 4) --mode=ndjson (2 requests -> 2 response lines)
	nd := strings.Join([]string{
		`{"id":"nd-1","mode":"conjecture","source":"theorem a { 2 + 2 == 4 } by poly\n","strict":true}`,
		`{"id":"nd-2","mode":"conjecture","source":"theorem b(x: Int) { x >= 0 } by auto\n","strict":true}`,
	}, "\n") + "\n"
	code, stdout, stderr = runCLIWithStdin(t, bin, nd, "verify-ai", "--mode=ndjson")
	if code != 0 {
		t.Fatalf("verify-ai ndjson: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	lines := strings.Split(strings.TrimSpace(stdout), "\n")
	if len(lines) != 2 {
		t.Fatalf("verify-ai ndjson: want 2 lines, got %d:\n%s", len(lines), stdout)
	}
	if !strings.Contains(lines[0], `"PROVED"`) || !strings.Contains(lines[1], `"REFUTED"`) {
		t.Fatalf("verify-ai ndjson unexpected verdicts:\n%s", stdout)
	}

	// 5) --mode=rpc (JSON-RPC 2.0)
	rpcReq := `{"jsonrpc":"2.0","id":7,"method":"verify","params":{"id":"rpc-7","mode":"conjecture","source":"theorem r { 3 * 3 == 9 } by poly\n","strict":true}}` + "\n"
	code, stdout, stderr = runCLIWithStdin(t, bin, rpcReq, "verify-ai", "--mode=rpc")
	if code != 0 {
		t.Fatalf("verify-ai rpc: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	if !strings.Contains(stdout, `"jsonrpc":"2.0"`) || !strings.Contains(stdout, `"PROVED"`) {
		t.Fatalf("verify-ai rpc unexpected output: %s", stdout)
	}

	// 6) --demo-loop text and --json
	code, stdout, stderr = runCLI(t, bin, "verify-ai", "--demo-loop")
	if code != 0 {
		t.Fatalf("verify-ai --demo-loop: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	if !strings.Contains(stdout, "REFUTED") || !strings.Contains(stdout, "PROVED") || !strings.Contains(stdout, "tcb_verified=true") {
		t.Fatalf("verify-ai --demo-loop unexpected output:\n%s", stdout)
	}
	code, stdout, stderr = runCLI(t, bin, "verify-ai", "--demo-loop", "--json")
	if code != 0 || !json.Valid([]byte(stdout)) {
		t.Fatalf("verify-ai --demo-loop --json failed: code=%d stderr=%s out=%s", code, stderr, stdout)
	}

	// 7) invalid mode -> exit 2
	code, _, _ = runCLI(t, bin, "verify-ai", "--mode=bogus")
	if code != 2 {
		t.Fatalf("verify-ai --mode=bogus: want exit 2, got %d", code)
	}

	// 8) verified swarm session and independent batch
	trace := filepath.Join(t.TempDir(), "swarm.jsonl")
	code, stdout, stderr = runCLI(t, bin, "verify-ai", "--swarm", "--trace", trace)
	if code != 0 {
		t.Fatalf("verify-ai --swarm: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	if !strings.Contains(stdout, "halt=complete") || !strings.Contains(stdout, "tcb_verified=true") || !strings.Contains(stdout, "REFUTED") || !strings.Contains(stdout, "PROVED") {
		t.Fatalf("verify-ai --swarm unexpected output:\n%s", stdout)
	}
	traceBytes, readErr := os.ReadFile(trace)
	if readErr != nil || !strings.Contains(string(traceBytes), `"role":"assessor"`) || !strings.Contains(string(traceBytes), `"role":"verifier"`) {
		t.Fatalf("verify-ai --swarm trace missing roles: %v\n%s", readErr, traceBytes)
	}
	code, _, stderr = runCLI(t, bin, "verify-ai", "--swarm", "--demo-loop")
	if code != 2 {
		t.Fatalf("verify-ai --swarm --demo-loop: want exit 2, got %d (stderr=%s)", code, stderr)
	}
	code, stdout, stderr = runCLI(t, bin, "verify-ai", "--swarm", "--max-turns=6")
	if code != 0 || !strings.Contains(stdout, "halt=complete") || !strings.Contains(stdout, "turns=6") {
		t.Fatalf("verify-ai --swarm --max-turns=6: code=%d stderr=%s out=%s", code, stderr, stdout)
	}
	code, _, stderr = runCLI(t, bin, "verify-ai", "--swarm", "--max-turns=0")
	if code != 2 {
		t.Fatalf("verify-ai --swarm --max-turns=0: want exit 2, got %d (stderr=%s)", code, stderr)
	}
	code, _, stderr = runCLI(t, bin, "verify-ai", "--trace", trace)
	if code != 2 {
		t.Fatalf("verify-ai --trace without --swarm: want exit 2, got %d (stderr=%s)", code, stderr)
	}
	batchIn := reqOK + "\n" + `{"id":"bad","mode":"program","id":"dup"}` + "\n"
	code, stdout, stderr = runCLIWithStdin(t, bin, batchIn, "verify-ai", "--batch", "--workers=2")
	if code != 0 {
		t.Fatalf("verify-ai --batch: want exit 0, got %d (stderr=%s)", code, stderr)
	}
	lines = strings.Split(strings.TrimSpace(stdout), "\n")
	if len(lines) != 2 || !strings.Contains(lines[0], `"PROVED"`) || !strings.Contains(lines[1], `"INVALID"`) {
		t.Fatalf("verify-ai --batch unexpected output:\n%s", stdout)
	}
}

func TestExportCNFSubcommand(t *testing.T) {
	bin := buildTestCLI(t)
	dir := t.TempDir()

	cases := []struct {
		name string
		args []string
	}{
		{"php", []string{"--kind=php", "--n=4", "--m=3"}},
		{"schur", []string{"--kind=schur", "--n=13", "--colors=3", "--weak"}},
		{"rado", []string{"--kind=rado", "--n=9", "--colors=2", "--a=1", "--b=1", "--c=1", "--d=0", "--distinct"}},
		{"vdw", []string{"--kind=vdw", "--n=9", "--colors=2", "--k=3"}},
		{"vdw_asym", []string{"--kind=vdw_asym", "--n=18", "--ks=3,4"}},
		{"ramsey", []string{"--kind=ramsey", "--n=6", "--r=3", "--s=3"}},
	}

	for _, tc := range cases {
		out := filepath.Join(dir, tc.name+".cnf")
		args := append([]string{"export-cnf"}, tc.args...)
		args = append(args, "--out="+out)
		code, _, stderr := runCLI(t, bin, args...)
		if code != 0 {
			t.Fatalf("export-cnf %s failed: code=%d stderr=%s", tc.name, code, stderr)
		}
		f, err := os.Open(out)
		if err != nil {
			t.Fatalf("export-cnf %s open: %v", tc.name, err)
		}
		nv, clauses, perr := drat.ParseDIMACS(f, drat.Options{})
		f.Close()
		if perr != nil || nv <= 0 || len(clauses) == 0 {
			t.Fatalf("export-cnf %s invalid DIMACS: nv=%d clauses=%d err=%v", tc.name, nv, len(clauses), perr)
		}
	}

	// Missing required flags -> exit 2
	code, _, _ := runCLI(t, bin, "export-cnf", "--kind=php")
	if code != 2 {
		t.Fatalf("export-cnf missing --out: want exit 2, got %d", code)
	}
}

func TestSolveDIMACSSubcommand(t *testing.T) {
	bin := buildTestCLI(t)
	dir := t.TempDir()

	// 1) SAT: Schur(13,3)
	satCNF := filepath.Join(dir, "schur13.cnf")
	modelJSON := filepath.Join(dir, "schur13.model.json")
	if code, _, stderr := runCLI(t, bin, "export-cnf", "--kind=schur", "--n=13", "--colors=3", "--out="+satCNF); code != 0 {
		t.Fatalf("export schur13 failed: %s", stderr)
	}
	code, stdout, stderr := runCLI(t, bin, "solve-dimacs", "--mode=v3", "--model="+modelJSON, "--json", satCNF)
	if code != 0 {
		t.Fatalf("solve-dimacs SAT failed: code=%d stderr=%s", code, stderr)
	}
	var rep solveDIMACSReport
	if err := json.Unmarshal([]byte(stdout), &rep); err != nil {
		t.Fatalf("solve-dimacs SAT invalid json: %v\n%s", err, stdout)
	}
	if rep.Status != "SAT" || rep.ModelPath != modelJSON {
		t.Fatalf("solve-dimacs SAT unexpected report: %+v", rep)
	}
	mdata, err := os.ReadFile(modelJSON)
	if err != nil {
		t.Fatalf("read model: %v", err)
	}
	var mw struct {
		Model []bool `json:"model"`
	}
	if err := json.Unmarshal(mdata, &mw); err != nil {
		t.Fatalf("parse model json: %v", err)
	}
	fSAT, _ := os.Open(satCNF)
	nv, cls, err := drat.ParseDIMACS(fSAT, drat.Options{})
	fSAT.Close()
	if err != nil {
		t.Fatalf("parse sat cnf: %v", err)
	}
	if err := drat.VerifyModel(nv, cls, mw.Model); err != nil {
		t.Fatalf("model failed drat.VerifyModel: %v", err)
	}

	// 2) UNSAT v3: PHP(4,3) + DRAT verified
	unsatCNF := filepath.Join(dir, "php43.cnf")
	dratFile := filepath.Join(dir, "php43.drat")
	if code, _, stderr := runCLI(t, bin, "export-cnf", "--kind=php", "--n=4", "--m=3", "--out="+unsatCNF); code != 0 {
		t.Fatalf("export php43 failed: %s", stderr)
	}
	code, stdout, stderr = runCLI(t, bin, "solve-dimacs", "--mode=v3", "--drat="+dratFile, "--json", unsatCNF)
	if code != 0 {
		t.Fatalf("solve-dimacs UNSAT v3 failed: code=%d stderr=%s", code, stderr)
	}
	if err := json.Unmarshal([]byte(stdout), &rep); err != nil {
		t.Fatalf("solve-dimacs UNSAT invalid json: %v\n%s", err, stdout)
	}
	if rep.Status != "UNSAT" || rep.ProofClauses == 0 {
		t.Fatalf("solve-dimacs UNSAT unexpected report: %+v", rep)
	}
	verifyDRATPair(t, unsatCNF, dratFile)

	// 3) UNSAT CnC: W(2,3)=9 + DRAT verified
	vdwCNF := filepath.Join(dir, "vdw23_9.cnf")
	vdwDRAT := filepath.Join(dir, "vdw23_9.drat")
	if code, _, stderr := runCLI(t, bin, "export-cnf", "--kind=vdw", "--n=9", "--colors=2", "--k=3", "--out="+vdwCNF); code != 0 {
		t.Fatalf("export vdw failed: %s", stderr)
	}
	code, stdout, stderr = runCLI(t, bin, "solve-dimacs", "--mode=cnc", "--workers=2", "--depth=2", "--drat="+vdwDRAT, "--json", vdwCNF)
	if code != 0 {
		t.Fatalf("solve-dimacs UNSAT cnc failed: code=%d stderr=%s", code, stderr)
	}
	if err := json.Unmarshal([]byte(stdout), &rep); err != nil {
		t.Fatalf("solve-dimacs cnc invalid json: %v\n%s", err, stdout)
	}
	if rep.Status != "UNSAT" || rep.CubesTotal <= 0 || rep.ProofMode != "raw" {
		t.Fatalf("solve-dimacs cnc unexpected report: %+v", rep)
	}
	verifyDRATPair(t, vdwCNF, vdwDRAT)

	// 4) Invalid mode -> exit 2
	code, _, _ = runCLI(t, bin, "solve-dimacs", "--mode=invalid", unsatCNF)
	if code != 2 {
		t.Fatalf("solve-dimacs --mode=invalid: want exit 2, got %d", code)
	}
}

func TestDiscoverSubcommand(t *testing.T) {
	bin := buildTestCLI(t)
	outDir := filepath.Join(t.TempDir(), "disc")

	code, stdout, stderr := runCLI(t, bin, "discover", "--track=c", "--out-dir="+outDir, "--limit=1", "--raw")
	if code != 0 {
		t.Fatalf("discover failed: code=%d stdout=%s stderr=%s", code, stdout, stderr)
	}

	resultsPath := filepath.Join(outDir, "results.json")
	data, err := os.ReadFile(resultsPath)
	if err != nil {
		t.Fatalf("read results.json: %v", err)
	}
	var entries []discoveryEntry
	if err := json.Unmarshal(data, &entries); err != nil {
		t.Fatalf("parse results.json: %v", err)
	}
	if len(entries) != 2 {
		t.Fatalf("want 2 entries (SAT + UNSAT pair), got %d", len(entries))
	}
	for _, e := range entries {
		if e.ProofMode != "raw" {
			t.Errorf("entry %s: want proof_mode=raw, got %q", e.ID, e.ProofMode)
		}
		cert, err := kernel.ReadJSON(e.CertPath)
		if err != nil {
			t.Fatalf("read cert %s: %v", e.CertPath, err)
		}
		if err := kernel.Verify(cert); err != nil {
			t.Fatalf("verify cert %s: %v", e.CertPath, err)
		}
		if e.Verdict == "UNSAT" {
			verifyDRATPair(t, e.CNFPath, e.DRATPath)
		} else {
			mdata, err := os.ReadFile(e.ModelPath)
			if err != nil {
				t.Fatalf("read model %s: %v", e.ModelPath, err)
			}
			var mw struct {
				Model []bool `json:"model"`
			}
			if err := json.Unmarshal(mdata, &mw); err != nil {
				t.Fatalf("parse model %s: %v", e.ModelPath, err)
			}
			cf, _ := os.Open(e.CNFPath)
			nv, cls, err := drat.ParseDIMACS(cf, drat.Options{})
			cf.Close()
			if err != nil {
				t.Fatalf("parse cnf %s: %v", e.CNFPath, err)
			}
			if err := drat.VerifyModel(nv, cls, mw.Model); err != nil {
				t.Fatalf("verify model %s: %v", e.ModelPath, err)
			}
		}
	}
}

func verifyDRATPair(t *testing.T, cnfPath, dratPath string) {
	t.Helper()
	cf, err := os.Open(cnfPath)
	if err != nil {
		t.Fatalf("open cnf %s: %v", cnfPath, err)
	}
	nv, cls, err := drat.ParseDIMACS(cf, drat.Options{})
	cf.Close()
	if err != nil {
		t.Fatalf("parse cnf %s: %v", cnfPath, err)
	}
	df, err := os.Open(dratPath)
	if err != nil {
		t.Fatalf("open drat %s: %v", dratPath, err)
	}
	steps, err := drat.ParseDRAT(df, nv, drat.Options{})
	df.Close()
	if err != nil {
		t.Fatalf("parse drat %s: %v", dratPath, err)
	}
	res, err := drat.Verify(nv, cls, steps, drat.Options{})
	if err != nil || !res.Valid {
		t.Fatalf("drat.Verify(%s, %s) failed: valid=%t err=%v", cnfPath, dratPath, res.Valid, err)
	}
}
