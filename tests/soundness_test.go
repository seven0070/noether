package tests

import (
	"bufio"
	"bytes"
	"encoding/json"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"
)

type diagEntry struct {
	Code        string `json:"code"`
	Severity    string `json:"severity"`
	Message     string `json:"message"`
	ProofStatus string `json:"proof_status"`
}

func parseDiagnostics(raw string) ([]diagEntry, bool) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, false
	}
	var list []diagEntry
	if err := json.Unmarshal([]byte(trimmed), &list); err == nil {
		return list, true
	}
	var envelope struct {
		Diagnostics []diagEntry `json:"diagnostics"`
		Errors      []diagEntry `json:"errors"`
	}
	if err := json.Unmarshal([]byte(trimmed), &envelope); err == nil {
		if len(envelope.Diagnostics) > 0 {
			return envelope.Diagnostics, true
		}
		if len(envelope.Errors) > 0 {
			return envelope.Errors, true
		}
	}
	var single diagEntry
	if err := json.Unmarshal([]byte(trimmed), &single); err == nil && (single.Code != "" || single.ProofStatus != "") {
		return []diagEntry{single}, true
	}
	// Try NDJSON (one diagnostic JSON object per line).
	var ndjson []diagEntry
	scanner := bufio.NewScanner(strings.NewReader(trimmed))
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		var d diagEntry
		if err := json.Unmarshal([]byte(line), &d); err != nil {
			return nil, false
		}
		ndjson = append(ndjson, d)
	}
	if len(ndjson) > 0 {
		return ndjson, true
	}
	return nil, false
}

func hasExpectedDiag(diags []diagEntry, expected []string) (string, bool) {
	for _, d := range diags {
		if slices.Contains(expected, d.Code) {
			return d.Code, true
		}
		if slices.Contains(expected, d.ProofStatus) {
			return d.ProofStatus, true
		}
	}
	return "", false
}

func TestZeroExternalDependencies(t *testing.T) {
	root := repoRoot(t)

	gomod, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		t.Fatalf("read go.mod: %v", err)
	}
	for i, line := range strings.Split(string(gomod), "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "//") {
			continue
		}
		if trimmed == "require" || strings.HasPrefix(trimmed, "require ") || strings.HasPrefix(trimmed, "require(") {
			t.Fatalf("go.mod line %d contains forbidden require directive: %q", i+1, line)
		}
	}

	stdCmd := exec.Command("go", "list", "std")
	stdCmd.Dir = root
	stdOut, err := stdCmd.Output()
	if err != nil {
		t.Fatalf("go list std failed: %v", err)
	}
	stdlib := make(map[string]struct{})
	for _, pkg := range strings.Fields(string(stdOut)) {
		stdlib[pkg] = struct{}{}
	}

	impCmd := exec.Command("go", "list", "-f",
		`{{range .Imports}}{{.}}{{"\n"}}{{end}}{{range .TestImports}}{{.}}{{"\n"}}{{end}}{{range .XTestImports}}{{.}}{{"\n"}}{{end}}`,
		"./...")
	impCmd.Dir = root
	impOut, err := impCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list imports failed: %v\n%s", err, string(impOut))
	}

	for _, imp := range strings.Split(string(impOut), "\n") {
		imp = strings.TrimSpace(imp)
		if imp == "" || imp == "noether" || strings.HasPrefix(imp, "noether/") {
			continue
		}
		if _, ok := stdlib[imp]; !ok {
			t.Errorf("forbidden non-stdlib external import: %s", imp)
		}
	}
}

func TestRUPTCBBoundAndStdlibOnly(t *testing.T) {
	root := repoRoot(t)
	rupDir := filepath.Join(root, "internal", "sat", "rup")
	entries, err := os.ReadDir(rupDir)
	if err != nil {
		t.Fatalf("read %s: %v", rupDir, err)
	}

	totalLines := 0
	goFiles := 0
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
			continue
		}
		goFiles++
		data, err := os.ReadFile(filepath.Join(rupDir, e.Name()))
		if err != nil {
			t.Fatalf("read %s: %v", e.Name(), err)
		}
		lines := bytes.Count(data, []byte{'\n'})
		if len(data) > 0 && data[len(data)-1] != '\n' {
			lines++
		}
		totalLines += lines
		t.Logf("internal/sat/rup/%s: %d lines", e.Name(), lines)
	}
	if goFiles == 0 {
		t.Fatalf("no non-test .go files found in %s", rupDir)
	}
	const maxRUPLOC = 150
	if totalLines >= maxRUPLOC {
		t.Errorf("internal/sat/rup has %d LOC, must be strictly < %d", totalLines, maxRUPLOC)
	}

	stdCmd := exec.Command("go", "list", "std")
	stdCmd.Dir = root
	stdOut, err := stdCmd.Output()
	if err != nil {
		t.Fatalf("go list std failed: %v", err)
	}
	stdlib := make(map[string]struct{})
	for _, pkg := range strings.Fields(string(stdOut)) {
		stdlib[pkg] = struct{}{}
	}

	impCmd := exec.Command("go", "list", "-f", `{{join .Imports "\n"}}`, "./internal/sat/rup")
	impCmd.Dir = root
	impOut, err := impCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list ./internal/sat/rup failed: %v\n%s", err, string(impOut))
	}
	for _, imp := range strings.Split(string(impOut), "\n") {
		imp = strings.TrimSpace(imp)
		if imp == "" {
			continue
		}
		if _, ok := stdlib[imp]; !ok {
			t.Errorf("internal/sat/rup must be stdlib-only, found import: %s", imp)
		}
	}
}

func TestKernelImportIsolation(t *testing.T) {
	root := repoRoot(t)
	cmd := exec.Command("go", "list", "-f", `{{join .Imports "\n"}}`, "./internal/kernel")
	cmd.Dir = root
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list ./internal/kernel failed: %v\n%s", err, string(out))
	}

	allowedInternal := map[string]bool{
		"noether/internal/diag":    true,
		"noether/internal/num":     true,
		"noether/internal/sat/rup": true,
	}
	forbidden := []string{
		"noether/internal/vm",
		"noether/internal/smt",
		"noether/internal/sat",
		"noether/internal/sym",
		"noether/internal/linalg",
		"noether/internal/tensor",
		"noether/internal/revad",
		"noether/internal/ode",
		"noether/internal/quantum",
		"noether/internal/pde",
		"noether/internal/bmc",
		"noether/internal/types",
		"noether/internal/eval",
	}

	for _, imp := range strings.Split(string(out), "\n") {
		imp = strings.TrimSpace(imp)
		if imp == "" {
			continue
		}
		for _, bad := range forbidden {
			if imp == bad || (bad != "noether/internal/sat" && strings.HasPrefix(imp, bad+"/")) {
				t.Errorf("TCB violation: internal/kernel must never import %s (got %s)", bad, imp)
			}
		}
		if strings.HasPrefix(imp, "noether/") && !allowedInternal[imp] {
			t.Errorf("TCB violation: internal/kernel imports disallowed internal package %s", imp)
		}
	}
}

func TestNegativeFixtures(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)

	fixtures := []struct {
		name          string
		relPath       string
		args          []string
		altArgs       [][]string // optional fallback CLI invocations when check --strict does not trigger the error statically
		exactExitCode int        // 0 means any non-zero exit code is accepted
		expectedCodes []string
	}{
		{
			name:          "01_unit_mismatch_kepler",
			relPath:       "testdata/fail/01_unit_mismatch_kepler.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_DIM_MISMATCH"},
		},
		{
			name:          "02_transcendental_unit",
			relPath:       "testdata/fail/02_transcendental_unit.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_DIM_NOT_DIMENSIONLESS"},
		},
		{
			name:          "03_silent_float_to_rat",
			relPath:       "testdata/fail/03_silent_float_to_rat.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_TYPE_MISMATCH", "E_PROMO_UNCERTIFIED"},
		},
		{
			name:          "03b_interval_bool_coerce",
			relPath:       "testdata/fail/03b_interval_bool_coerce.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_INTERVAL_COERCE"},
		},
		{
			name:          "04_refinement_unsound",
			relPath:       "testdata/fail/04_refinement_unsound.noe",
			args:          []string{"check", "--json", "--strict"},
			expectedCodes: []string{"E_VC_REFUTED", "E_VC_UNPROVED", "UNKNOWN"},
		},
		{
			name:          "05_tampered_rup_cert",
			relPath:       "testdata/fail/05_tampered_rup_cert.json",
			args:          []string{"verify-cert"},
			exactExitCode: 1,
		},
		{
			name:          "06_import_cycle",
			relPath:       "testdata/fail/06_import_cycle_a.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_IMPORT_CYCLE"},
		},
		{
			name:          "07_tampered_grobner_cert",
			relPath:       "testdata/fail/07_tampered_grobner_cert.json",
			args:          []string{"verify-cert", "--json"},
			exactExitCode: 1,
			expectedCodes: []string{"E_CERT_INVALID", "E_CERT_TAMPERED"},
		},
		{
			name:          "08_forged_smt_farkas_cert",
			relPath:       "testdata/fail/08_forged_smt_farkas_cert.json",
			args:          []string{"verify-cert", "--json"},
			exactExitCode: 1,
			expectedCodes: []string{"E_CERT_INVALID", "E_CERT_TAMPERED"},
		},
		{
			name:          "09_non_unitary_quantum",
			relPath:       "testdata/fail/09_non_unitary_quantum.noe",
			args:          []string{"check", "--json", "--strict"},
			altArgs:       [][]string{{"prove", "--json"}, {"run", "--json"}},
			expectedCodes: []string{"E_UNITARY_VIOLATION", "REFUTED", "E_VC_REFUTED"},
		},
		{
			name:          "10_bad_ode_enclosure_cert",
			relPath:       "testdata/fail/10_bad_ode_enclosure_cert.json",
			args:          []string{"verify-cert", "--json"},
			exactExitCode: 1,
			expectedCodes: []string{"E_CERT_INVALID", "E_CERT_TAMPERED"},
		},
		{
			name:          "11_par_map_mutable_capture",
			relPath:       "testdata/fail/11_par_map_mutable_capture.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_PAR_MUTABLE_CAPTURE"},
		},
		{
			name:          "12_tensor_shape_dim_mismatch",
			relPath:       "testdata/fail/12_tensor_shape_dim_mismatch.noe",
			args:          []string{"check", "--json"},
			expectedCodes: []string{"E_SHAPE_MISMATCH", "E_DIM_MISMATCH"},
		},
		{
			name:          "13_pde_cfl_violation",
			relPath:       "testdata/fail/13_pde_cfl_violation.noe",
			args:          []string{"check", "--json", "--strict"},
			altArgs:       [][]string{{"run", "--json"}},
			expectedCodes: []string{"E_CFL_VIOLATION"},
		},
	}

	seen := make(map[string]bool)
	for _, fx := range fixtures {
		fx := fx
		seen[filepath.Base(fx.relPath)] = true
		t.Run(fx.name, func(t *testing.T) {
			fullPath := filepath.Join(root, fx.relPath)
			if _, err := os.Stat(fullPath); err != nil {
				t.Fatalf("required negative fixture missing: %s (%v)", fullPath, err)
			}

			invocations := append([][]string{fx.args}, fx.altArgs...)
			var lastRes cmdResult
			var lastArgs []string
			for _, baseArgs := range invocations {
				args := append(append([]string(nil), baseArgs...), fullPath)
				res := runCLI(t, root, 30*time.Second, bin, args...)
				lastRes = res
				lastArgs = baseArgs

				exitOK := res.exitCode != 0
				if fx.exactExitCode > 0 {
					exitOK = res.exitCode == fx.exactExitCode
				}
				if !exitOK {
					continue
				}
				if len(fx.expectedCodes) == 0 {
					return
				}

				// Prefer structured JSON diagnostic parsing from stdout (falling back to stderr).
				if diags, ok := parseDiagnostics(res.stdout); ok {
					if _, matched := hasExpectedDiag(diags, fx.expectedCodes); matched {
						return
					}
				}
				if diags, ok := parseDiagnostics(res.stderr); ok {
					if _, matched := hasExpectedDiag(diags, fx.expectedCodes); matched {
						return
					}
				}
				combined := res.stdout + "\n" + res.stderr
				for _, code := range fx.expectedCodes {
					if strings.Contains(combined, code) {
						return
					}
				}
			}

			if fx.exactExitCode > 0 && lastRes.exitCode != fx.exactExitCode {
				t.Fatalf("expected exit code %d, got %d (cmd=%v)\nstdout:\n%s\nstderr:\n%s",
					fx.exactExitCode, lastRes.exitCode, lastArgs, lastRes.stdout, lastRes.stderr)
			}
			if lastRes.exitCode == 0 {
				t.Fatalf("fixture %s unexpectedly succeeded (exit=0, cmd=%v)\nstdout:\n%s\nstderr:\n%s",
					fx.relPath, lastArgs, lastRes.stdout, lastRes.stderr)
			}
			t.Fatalf("fixture %s exited %d (cmd=%v) but diagnostics did not contain any of %v\nstdout:\n%s\nstderr:\n%s",
				fx.relPath, lastRes.exitCode, lastArgs, fx.expectedCodes, lastRes.stdout, lastRes.stderr)
		})
	}

	// Ensure any additional standalone testdata/fail/*.noe fixtures also fail.
	failDir := filepath.Join(root, "testdata", "fail")
	entries, err := os.ReadDir(failDir)
	if err != nil {
		t.Fatalf("read %s: %v", failDir, err)
	}
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || seen[name] || name == "06_import_cycle_b.noe" {
			continue
		}
		fullPath := filepath.Join(failDir, name)
		t.Run("extra/"+name, func(t *testing.T) {
			if strings.HasPrefix(name, "14_sandbox_escape_") || strings.HasPrefix(name, "14b_sandbox_escape_") {
				src, rerr := os.ReadFile(fullPath)
				if rerr != nil {
					t.Fatalf("read %s: %v", fullPath, rerr)
				}
				payload, merr := json.Marshal(map[string]any{
					"id":     name,
					"mode":   "program",
					"source": string(src),
				})
				if merr != nil {
					t.Fatalf("marshal %s: %v", name, merr)
				}
				cmd := exec.Command(bin, "verify-ai", "--mode=json")
				cmd.Dir = root
				cmd.Stdin = strings.NewReader(string(payload))
				out, _ := cmd.CombinedOutput()
				if !strings.Contains(string(out), "E_SANDBOX_DENIED") {
					t.Fatalf("sandbox fixture %s did not return E_SANDBOX_DENIED\noutput:\n%s",
						name, string(out))
				}
				return
			}
			var args []string
			switch {
			case strings.HasSuffix(name, ".noe"):
				args = []string{"check", "--json", "--strict", fullPath}
			case strings.HasSuffix(name, ".json"):
				args = []string{"verify-cert", fullPath}
			default:
				return
			}
			res := runCLI(t, root, 30*time.Second, bin, args...)
			if res.exitCode == 0 {
				t.Fatalf("extra negative fixture %s unexpectedly exited 0\nstdout:\n%s\nstderr:\n%s",
					name, res.stdout, res.stderr)
			}
		})
	}
}

func TestTamperedLiveRamseyCert(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	demoPath := filepath.Join(root, "examples", "06_ramsey_r33_rup.noe")
	tmp := t.TempDir()
	origCert := filepath.Join(tmp, "ramsey.cert.json")

	pres := runCLI(t, root, 120*time.Second, bin, "prove", "--cert", origCert, demoPath)
	if pres.exitCode != 1 {
		t.Fatalf("prove %s expected exit=1 (overall_status REFUTED), got %d\nstdout:\n%s\nstderr:\n%s",
			demoPath, pres.exitCode, pres.stdout, pres.stderr)
	}
	if vres := runCLI(t, root, 30*time.Second, bin, "verify-cert", origCert); vres.exitCode != 0 {
		t.Fatalf("unmodified Ramsey cert failed verify-cert (exit=%d)\nstdout:\n%s\nstderr:\n%s",
			vres.exitCode, vres.stdout, vres.stderr)
	}

	raw, err := os.ReadFile(origCert)
	if err != nil {
		t.Fatalf("read %s: %v", origCert, err)
	}
	var doc map[string]any
	if err := json.Unmarshal(raw, &doc); err != nil {
		t.Fatalf("unmarshal %s: %v", origCert, err)
	}
	obs, ok := doc["obligations"].([]any)
	if !ok {
		t.Fatalf("cert missing obligations array")
	}

	dropped := false
	for _, item := range obs {
		ob, ok := item.(map[string]any)
		if !ok || ob["rule"] != "SatUnsatRup" {
			continue
		}
		ev, ok := ob["evidence"].(map[string]any)
		if !ok {
			continue
		}
		trace, ok := ev["trace"].([]any)
		if !ok {
			continue
		}
		for i, cl := range trace {
			lits, ok := cl.([]any)
			if ok && len(lits) > 0 {
				ev["trace"] = append(trace[:i], trace[i+1:]...)
				dropped = true
				break
			}
		}
		if dropped {
			break
		}
	}
	if !dropped {
		t.Fatalf("no SatUnsatRup obligation with a non-empty RUP trace clause found in %s", origCert)
	}

	tamperedBytes, err := json.Marshal(doc)
	if err != nil {
		t.Fatalf("marshal tampered cert: %v", err)
	}
	tamperedCert := filepath.Join(tmp, "ramsey_tampered.cert.json")
	if err := os.WriteFile(tamperedCert, tamperedBytes, 0o644); err != nil {
		t.Fatalf("write %s: %v", tamperedCert, err)
	}

	tres := runCLI(t, root, 30*time.Second, bin, "verify-cert", "--json", tamperedCert)
	if tres.exitCode != 1 {
		t.Fatalf("tampered Ramsey cert expected exit=1, got %d\nstdout:\n%s\nstderr:\n%s",
			tres.exitCode, tres.stdout, tres.stderr)
	}
	combined := tres.stdout + "\n" + tres.stderr
	if !strings.Contains(combined, "E_CERT_TAMPERED") {
		t.Fatalf("tampered Ramsey cert expected E_CERT_TAMPERED, got:\n%s", combined)
	}
}

func TestPositiveFixtures(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	passDir := filepath.Join(root, "testdata", "pass")

	entries, err := os.ReadDir(passDir)
	if err != nil {
		t.Fatalf("read %s: %v", passDir, err)
	}
	count := 0
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		name := e.Name()
		fullPath := filepath.Join(passDir, name)
		switch {
		case strings.HasSuffix(name, ".noe"):
			count++
			t.Run("noe/"+name, func(t *testing.T) {
				cres := runCLI(t, root, 30*time.Second, bin, "check", fullPath)
				if cres.exitCode != 0 {
					t.Fatalf("check %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
						name, cres.exitCode, cres.stdout, cres.stderr)
				}
				rres := runCLI(t, root, 30*time.Second, bin, "run", fullPath)
				if rres.exitCode != 0 {
					t.Fatalf("run %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
						name, rres.exitCode, rres.stdout, rres.stderr)
				}
			})
		case strings.HasSuffix(name, ".json"):
			count++
			t.Run("cert/"+name, func(t *testing.T) {
				f, err := os.Open(fullPath)
				if err != nil {
					t.Fatalf("open %s: %v", name, err)
				}
				defer f.Close()
				raw, err := io.ReadAll(f)
				if err != nil {
					t.Fatalf("read %s: %v", name, err)
				}
				if !json.Valid(raw) {
					t.Fatalf("fixture %s is not valid JSON", name)
				}
				vres := runCLI(t, root, 30*time.Second, bin, "verify-cert", fullPath)
				if vres.exitCode != 0 {
					t.Fatalf("verify-cert %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
						name, vres.exitCode, vres.stdout, vres.stderr)
				}
			})
		}
	}
	if count == 0 {
		t.Fatalf("no positive fixtures (.noe or .json) found in %s", passDir)
	}
}
