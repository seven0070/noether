// Package oracle integrates external solvers and proof checkers ("contenders")
// as strictly UNTRUSTED backends. Every SAT model or UNSAT proof returned by an
// external solver is rejected unless independently verified by Noether's minimal
// TCB (internal/drat for DRAT UNSAT proofs, direct clause evaluation for SAT
// models). Zero external Go dependencies.
package oracle

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"noether/internal/drat"
)

// ToolInfo describes an optional external solver or proof checker on PATH.
type ToolInfo struct {
	Name      string `json:"name"`
	Role      string `json:"role"` // "sat", "drat_checker", "smt", "proof_assistant"
	Path      string `json:"path,omitempty"`
	Available bool   `json:"available"`
}

// KnownTools lists all supported optional external contenders.
var KnownTools = []struct {
	Name string
	Role string
}{
	{"cadical", "sat"},
	{"kissat", "sat"},
	{"minisat", "sat"},
	{"drat-trim", "drat_checker"},
	{"cake_lpr", "drat_checker"},
	{"z3", "smt"},
	{"cvc5", "smt"},
	{"lean", "proof_assistant"},
	{"lake", "proof_assistant"},
}

// DetectAll probes PATH for supported external tools.
func DetectAll() []ToolInfo {
	out := make([]ToolInfo, 0, len(KnownTools))
	for _, t := range KnownTools {
		p, err := exec.LookPath(t.Name)
		out = append(out, ToolInfo{
			Name:      t.Name,
			Role:      t.Role,
			Path:      p,
			Available: err == nil && p != "",
		})
	}
	return out
}

// ResolveSATBackend returns the chosen external SAT backend name or "builtin".
// Supported values for requested: "builtin", "auto", "cadical", "kissat", "minisat",
// or a direct executable path.
func ResolveSATBackend(requested string) (name string, binPath string, err error) {
	req := strings.TrimSpace(strings.ToLower(requested))
	if req == "" || req == "builtin" {
		return "builtin", "", nil
	}
	if req == "auto" {
		for _, cand := range []string{"kissat", "cadical", "minisat"} {
			if p, err := exec.LookPath(cand); err == nil && p != "" {
				return cand, p, nil
			}
		}
		return "builtin", "", nil
	}
	// Exact known name or explicit path (useful for tests/custom builds).
	if p, err := exec.LookPath(requested); err == nil && p != "" {
		return filepath.Base(requested), p, nil
	}
	return "", "", fmt.Errorf("oracle: SAT backend %q not found on PATH", requested)
}

// SATOptions configures an external SAT oracle invocation.
type SATOptions struct {
	Timeout             time.Duration
	CrossCheck          bool
	AllowDanglingDelete bool
	AllowFactor         bool
	WorkDir             string
	DRATOptions         drat.Options
}

// SATResult holds the outcome of running an untrusted external SAT solver
// followed by mandatory TCB verification.
type SATResult struct {
	Backend        string        `json:"backend"`
	Status         string        `json:"status"` // "SAT", "UNSAT", "UNKNOWN"
	VerifiedByTCB  bool          `json:"verified_by_tcb"`
	VerifyDetail   string        `json:"verify_detail,omitempty"`
	CrossChecker   string        `json:"cross_checker,omitempty"`
	CrossCheckOK   bool          `json:"cross_check_ok,omitempty"`
	CrossCheckMsg  string        `json:"cross_check_msg,omitempty"`
	Model          []bool        `json:"model,omitempty"` // 1-indexed value at index v-1
	DRATPath       string        `json:"drat_path,omitempty"`
	RUPSteps       int           `json:"rup_steps,omitempty"`
	RATSteps       int           `json:"rat_steps,omitempty"`
	DelSteps       int           `json:"del_steps,omitempty"`
	Elapsed        time.Duration `json:"elapsed_ns"`
	RawExitCode    int           `json:"raw_exit_code"`
}

// RunExternalSAT invokes an untrusted external SAT solver on dimacsPath and
// independently verifies its claimed SAT model or UNSAT DRAT proof.
// A solver claiming SAT with a bad model or UNSAT without a valid DRAT proof
// is rejected with an error (zero silent trust).
func RunExternalSAT(ctx context.Context, binPath, backendName, dimacsPath string, opts SATOptions) (*SATResult, error) {
	if binPath == "" {
		return nil, errors.New("oracle: empty SAT backend path")
	}
	cnfBytes, err := os.ReadFile(dimacsPath)
	if err != nil {
		return nil, fmt.Errorf("oracle: read DIMACS %q: %w", dimacsPath, err)
	}
	numVars, clauses, err := ParseDIMACS(cnfBytes)
	if err != nil {
		return nil, fmt.Errorf("oracle: parse DIMACS %q: %w", dimacsPath, err)
	}

	workDir := opts.WorkDir
	cleanup := false
	if workDir == "" {
		workDir, err = os.MkdirTemp("", "noether-oracle-*")
		if err != nil {
			return nil, fmt.Errorf("oracle: create temp dir: %w", err)
		}
		cleanup = true
	}
	dratPath := filepath.Join(workDir, "proof.drat")

	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = 60 * time.Second
	}
	runCtx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	// Standard CLI invocation conventions (all emit DIMACS stdout + ASCII DRAT proof).
	var args []string
	lower := strings.ToLower(backendName)
	switch {
	case strings.Contains(lower, "cadical"):
		args = []string{"--no-binary", dimacsPath, dratPath}
	case strings.Contains(lower, "kissat"):
		if opts.AllowFactor {
			args = []string{"--no-binary", dimacsPath, dratPath}
		} else {
			args = []string{"--no-binary", "--factor=false", dimacsPath, dratPath}
		}
	case strings.Contains(lower, "minisat"):
		args = []string{dimacsPath, dratPath}
	default:
		// Generic oracle contract: <bin> <input.cnf> <output.drat>
		args = []string{dimacsPath, dratPath}
	}

	cmd := exec.CommandContext(runCtx, binPath, args...)
	configureProcessGroup(cmd)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr

	start := time.Now()
	runErr := cmd.Run()
	elapsed := time.Since(start)

	exitCode := 0
	if runErr != nil {
		var exitErr *exec.ExitError
		if errors.As(runErr, &exitErr) {
			exitCode = exitErr.ExitCode()
		} else {
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return nil, fmt.Errorf("oracle: run %s: %w", backendName, runErr)
		}
	}
	if runCtx.Err() != nil {
		if cleanup {
			_ = os.RemoveAll(workDir)
		}
		return nil, fmt.Errorf("oracle: %s timed out after %s", backendName, timeout)
	}

	res := &SATResult{
		Backend:     backendName,
		Elapsed:     elapsed,
		RawExitCode: exitCode,
	}

	status, model := parseDIMACSSolution(stdout.String(), numVars)
	// Respect standard SAT competition exit codes (10=SAT, 20=UNSAT) when stdout is terse.
	if status == "UNKNOWN" {
		if exitCode == 10 {
			status = "SAT"
		} else if exitCode == 20 {
			status = "UNSAT"
		}
	}
	res.Status = status

	switch status {
	case "UNSAT":
		dratBytes, err := os.ReadFile(dratPath)
		if err != nil {
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return res, fmt.Errorf("oracle: %s claimed UNSAT without readable DRAT proof at %q: %w", backendName, dratPath, err)
		}
		dopts := opts.DRATOptions
		dopts.AllowDanglingDelete = opts.AllowDanglingDelete
		if dopts.Deadline.IsZero() {
			if dl, ok := runCtx.Deadline(); ok {
				dopts.Deadline = dl
			}
		}
		dnv, dorig, dperr := drat.ParseDIMACS(bytes.NewReader(cnfBytes), dopts)
		if dperr != nil {
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return res, fmt.Errorf("oracle: REJECTED UNSAT claim from %s — DIMACS TCB parse failed: %w", backendName, dperr)
		}
		dsteps, sperr := drat.ParseDRAT(bytes.NewReader(dratBytes), dnv, dopts)
		if sperr != nil {
			// When AllowFactor is enabled, extension variables (v > numVars) are
			// legal DRAT but rejected by internal/drat's strict parser. Accept ONLY
			// if an independent external checker (cake_lpr / drat-trim) verifies it.
			if opts.AllowFactor && strings.Contains(sperr.Error(), "bad lit") {
				cname, cok, cmsg := CrossCheckDRAT(ctx, dimacsPath, dratPath)
				res.CrossChecker = cname
				res.CrossCheckOK = cok
				res.CrossCheckMsg = cmsg
				if cok {
					res.VerifiedByTCB = true
					res.VerifyDetail = fmt.Sprintf("extension-variable DRAT verified by %s (outside internal/drat)", cname)
					if !cleanup {
						res.DRATPath = dratPath
					}
					if cleanup {
						_ = os.RemoveAll(workDir)
					}
					return res, nil
				}
				if cleanup {
					_ = os.RemoveAll(workDir)
				}
				return res, fmt.Errorf("oracle: REJECTED ext-var UNSAT claim from %s — %s failed (%s)", backendName, cname, cmsg)
			}
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return res, fmt.Errorf("oracle: REJECTED UNSAT claim from %s — DRAT parse failed: %w", backendName, sperr)
		}
		vr, verr := drat.Verify(dnv, dorig, dsteps, dopts)
		if verr != nil || !vr.Valid {
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return res, fmt.Errorf("oracle: REJECTED UNSAT claim from %s — DRAT verification failed: %w", backendName, verr)
		}
		res.VerifiedByTCB = true
		res.RUPSteps = vr.RUPSteps
		res.RATSteps = vr.RATSteps
		res.DelSteps = vr.DelSteps
		res.VerifyDetail = fmt.Sprintf("DRAT verified by internal/drat (rup=%d rat=%d del=%d)", vr.RUPSteps, vr.RATSteps, vr.DelSteps)
		if !cleanup {
			res.DRATPath = dratPath
		}
		if opts.CrossCheck {
			name, ok, msg := CrossCheckDRAT(ctx, dimacsPath, dratPath)
			res.CrossChecker = name
			res.CrossCheckOK = ok
			res.CrossCheckMsg = msg
		}
		if cleanup {
			_ = os.RemoveAll(workDir)
		}
		return res, nil

	case "SAT":
		if len(model) < numVars {
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return res, fmt.Errorf("oracle: REJECTED SAT claim from %s — missing or short model (got %d vars, need %d)", backendName, len(model), numVars)
		}
		if badIdx, badClause := VerifyModel(clauses, model); badIdx >= 0 {
			if cleanup {
				_ = os.RemoveAll(workDir)
			}
			return res, fmt.Errorf("oracle: REJECTED SAT claim from %s — model falsifies clause #%d (%v)", backendName, badIdx+1, badClause)
		}
		res.Model = model[:numVars]
		res.VerifiedByTCB = true
		res.VerifyDetail = fmt.Sprintf("all %d clauses verified against returned model", len(clauses))
		if cleanup {
			_ = os.RemoveAll(workDir)
		}
		return res, nil

	default:
		if cleanup {
			_ = os.RemoveAll(workDir)
		}
		res.VerifyDetail = fmt.Sprintf("solver returned UNKNOWN (exit=%d stderr=%q)", exitCode, strings.TrimSpace(stderr.String()))
		return res, nil
	}
}

// CrossCheckDRAT attempts an independent cross-check using drat-trim or cake_lpr if installed.
func CrossCheckDRAT(ctx context.Context, dimacsPath, dratPath string) (checker string, ok bool, msg string) {
	if p, err := exec.LookPath("cake_lpr"); err == nil && p != "" {
		cmd := exec.CommandContext(ctx, p, dimacsPath, dratPath)
		configureProcessGroup(cmd)
		out, err := cmd.CombinedOutput()
		if err != nil {
			return "cake_lpr", false, strings.TrimSpace(string(out)) + ": " + err.Error()
		}
		return "cake_lpr", true, "verified"
	}
	if p, err := exec.LookPath("drat-trim"); err == nil && p != "" {
		cmd := exec.CommandContext(ctx, p, dimacsPath, dratPath)
		configureProcessGroup(cmd)
		out, err := cmd.CombinedOutput()
		text := string(out)
		if err != nil || !strings.Contains(text, "s VERIFIED") {
			return "drat-trim", false, strings.TrimSpace(text)
		}
		return "drat-trim", true, "s VERIFIED"
	}
	return "", false, "no external DRAT checker (cake_lpr, drat-trim) installed on PATH"
}

// ParseDIMACS parses a standard ASCII DIMACS CNF formula.
func ParseDIMACS(data []byte) (numVars int, clauses [][]int, err error) {
	sawHeader := false
	var cur []int
	fields := strings.Fields(string(stripDIMACSComments(data)))
	for i := 0; i < len(fields); i++ {
		tok := fields[i]
		if !sawHeader && tok == "p" {
			if i+3 >= len(fields) || fields[i+1] != "cnf" {
				return 0, nil, errors.New("bad DIMACS header")
			}
			v, err := strconv.Atoi(fields[i+2])
			if err != nil || v < 0 {
				return 0, nil, fmt.Errorf("bad DIMACS var count %q", fields[i+2])
			}
			if _, err := strconv.Atoi(fields[i+3]); err != nil {
				return 0, nil, fmt.Errorf("bad DIMACS clause count %q", fields[i+3])
			}
			numVars = v
			sawHeader = true
			i += 3
			continue
		}
		lit, err := strconv.Atoi(tok)
		if err != nil {
			return 0, nil, fmt.Errorf("bad DIMACS token %q", tok)
		}
		if lit == 0 {
			clauses = append(clauses, cur)
			cur = nil
			continue
		}
		abs := lit
		if abs < 0 {
			abs = -abs
		}
		if abs > numVars {
			numVars = abs
		}
		cur = append(cur, lit)
	}
	if len(cur) > 0 {
		clauses = append(clauses, cur)
	}
	if !sawHeader {
		return 0, nil, errors.New("missing DIMACS 'p cnf' header")
	}
	return numVars, clauses, nil
}

func stripDIMACSComments(data []byte) []byte {
	var out bytes.Buffer
	for _, line := range bytes.Split(data, []byte("\n")) {
		trimmed := bytes.TrimSpace(line)
		if len(trimmed) > 0 && trimmed[0] == 'c' {
			continue
		}
		out.Write(line)
		out.WriteByte('\n')
	}
	return out.Bytes()
}

// VerifyModel returns (-1, nil) if model satisfies every clause, else the first
// falsified clause index and slice.
func VerifyModel(clauses [][]int, model []bool) (int, []int) {
	for i, cl := range clauses {
		sat := false
		for _, lit := range cl {
			v := lit
			if v < 0 {
				v = -v
			}
			if v == 0 || v > len(model) {
				continue
			}
			val := model[v-1]
			if lit < 0 {
				val = !val
			}
			if val {
				sat = true
				break
			}
		}
		if !sat {
			return i, cl
		}
	}
	return -1, nil
}

func parseDIMACSSolution(stdout string, numVars int) (string, []bool) {
	status := "UNKNOWN"
	model := make([]bool, numVars)
	sawModel := false
	for _, line := range strings.Split(stdout, "\n") {
		line = strings.TrimSpace(line)
		if strings.HasPrefix(line, "s ") {
			switch {
			case strings.Contains(line, "UNSATISFIABLE"):
				status = "UNSAT"
			case strings.Contains(line, "SATISFIABLE"):
				status = "SAT"
			}
		} else if strings.HasPrefix(line, "v ") {
			sawModel = true
			for _, tok := range strings.Fields(line[2:]) {
				lit, err := strconv.Atoi(tok)
				if err != nil || lit == 0 {
					continue
				}
				v := lit
				neg := false
				if v < 0 {
					v = -v
					neg = true
				}
				if v > len(model) {
					grown := make([]bool, v)
					copy(grown, model)
					model = grown
				}
				model[v-1] = !neg
			}
		}
	}
	if !sawModel {
		return status, nil
	}
	return status, model
}
