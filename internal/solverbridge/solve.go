package solverbridge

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

	"noether/internal/kernel"
)

// OutputFormat tells the bridge how to read a solver's SAT/UNSAT answer and model.
type OutputFormat string

const (
	// FormatDIMACSStdout: "s SATISFIABLE"/"s UNSATISFIABLE" plus "v ... 0" lines on stdout.
	FormatDIMACSStdout OutputFormat = "dimacs-stdout"
	// FormatMiniSatFile: result file with "SAT\n<model> 0" or "UNSAT" (path substituted for {out}).
	FormatMiniSatFile OutputFormat = "minisat-file"
)

// Solver describes an (untrusted) external SAT solver and how to invoke it.
// ArgsTemplate may use {cnf}, {drat} and {out} placeholders.
type Solver struct {
	Name         string       `json:"name"`
	Path         string       `json:"path"`
	ArgsTemplate []string     `json:"args_template"`
	Format       OutputFormat `json:"format"`
	// EmitsDRAT is true when the solver can write a DRAT proof for {drat}.
	EmitsDRAT bool `json:"emits_drat"`
}

// Options bounds a solver run. Zero values pick safe defaults.
type Options struct {
	Timeout       time.Duration // wall clock for the solver (default 60s)
	VerifyTimeout time.Duration // wall clock for bin/noether-verify (default 120s)
	MemLimitBytes uint64        // RLIMIT_AS via prlimit when available (default 4 GiB; 0 => default, <0 impossible)
	CPUSeconds    uint64        // RLIMIT_CPU via prlimit when available (default Timeout+5s)
	VerifyBin     string        // path to bin/noether-verify (default: auto-discovered)
	NoLimits      bool          // skip prlimit wrapping
	SolverSearch  []string      // extra directories searched first by DiscoverSolvers
}

// SolveResult is the zero-trust outcome of one solver run. Status is derived
// only from independent checking: bin/noether-verify for UNSAT, a clause-by-clause
// model check for SAT. Solver exit codes and stdout claims are never trusted.
type SolveResult struct {
	Solver         string        `json:"solver"`
	SolverPath     string        `json:"solver_path"`
	Claim          string        `json:"claim"`  // SAT, UNSAT or UNKNOWN: what the solver said (untrusted)
	Status         kernel.Status `json:"status"` // PROVED (UNSAT verified), CHECKED (SAT model checked), REFUTED, UNKNOWN
	SolveMs        float64       `json:"solve_ms"`
	VerifyMs       float64       `json:"verify_ms"`
	DRATPath       string        `json:"drat_path,omitempty"` // reserved; proof files are temporary and removed after verification
	DRATBytes      int64         `json:"drat_bytes"`
	Model          []int         `json:"model,omitempty"`
	VerifierOutput string        `json:"verifier_output,omitempty"`
	Detail         string        `json:"detail,omitempty"`
	LimitsApplied  bool          `json:"limits_applied"`
}

var knownSolverOrder = []string{"kissat", "cadical", "minisat", "z3"}

const defaultToolsDir = "/workspace/noether/tools/bin"

// templateFor returns the CLI recipe for a well-known solver name.
func templateFor(name string) (Solver, bool) {
	switch name {
	case "kissat":
		// --no-factor: bounded variable addition introduces fresh variables, which the
		// minimal-TCB DRAT checker rejects (proof vars must stay within the CNF header).
		return Solver{Name: name, ArgsTemplate: []string{"-q", "--no-binary", "--no-factor", "{cnf}", "{drat}"}, Format: FormatDIMACSStdout, EmitsDRAT: true}, true
	case "cadical":
		return Solver{Name: name, ArgsTemplate: []string{"-q", "--no-binary", "{cnf}", "{drat}"}, Format: FormatDIMACSStdout, EmitsDRAT: true}, true
	case "minisat":
		return Solver{Name: name, ArgsTemplate: []string{"-verb=0", "{cnf}", "{out}"}, Format: FormatMiniSatFile, EmitsDRAT: false}, true
	case "z3":
		return Solver{Name: name, ArgsTemplate: []string{"sat.drat.file={drat}", "-dimacs", "{cnf}"}, Format: FormatDIMACSStdout, EmitsDRAT: true}, true
	}
	return Solver{}, false
}

func isExecFile(p string) bool {
	st, err := os.Stat(p)
	return err == nil && !st.IsDir() && st.Mode()&0o111 != 0
}

// DiscoverSolvers finds installed solvers (kissat, cadical, minisat, z3) in
// /workspace/noether/tools/bin (and any extra dirs) first, then $PATH. The result
// is ordered by preference: kissat, cadical, minisat, z3.
func DiscoverSolvers(extraDirs ...string) []Solver {
	dirs := append([]string{}, extraDirs...)
	dirs = append(dirs, defaultToolsDir)
	var out []Solver
	for _, name := range knownSolverOrder {
		tpl, _ := templateFor(name)
		found := ""
		for _, d := range dirs {
			if p := filepath.Join(d, name); isExecFile(p) {
				found = p
				break
			}
		}
		if found == "" {
			if p, err := exec.LookPath(name); err == nil {
				found = p
			}
		}
		if found != "" {
			tpl.Path = found
			out = append(out, tpl)
		}
	}
	return out
}

// FindVerifier locates bin/noether-verify: explicit path, $NOETHER_VERIFY_BIN, then
// walking up from the working directory (repo root) and the running executable.
func FindVerifier(explicit string) (string, error) {
	if explicit != "" {
		if isExecFile(explicit) {
			return explicit, nil
		}
		return "", fmt.Errorf("solverbridge: verifier %q not executable", explicit)
	}
	if e := os.Getenv("NOETHER_VERIFY_BIN"); e != "" && isExecFile(e) {
		return e, nil
	}
	var starts []string
	if wd, err := os.Getwd(); err == nil {
		starts = append(starts, wd)
	}
	if exe, err := os.Executable(); err == nil {
		starts = append(starts, filepath.Dir(exe))
	}
	for _, s := range starts {
		for d := s; ; d = filepath.Dir(d) {
			if p := filepath.Join(d, "bin", "noether-verify"); isExecFile(p) {
				return p, nil
			}
			if filepath.Dir(d) == d {
				break
			}
		}
	}
	return "", errors.New("solverbridge: bin/noether-verify not found (set Options.VerifyBin or NOETHER_VERIFY_BIN)")
}

// CNF is a parsed DIMACS formula.
type CNF struct {
	NumVars int
	Clauses [][]int
}

// ParseDIMACS parses DIMACS text (comments, multi-line clauses, SATLIB '%' trailer).
func ParseDIMACS(data []byte) (*CNF, error) {
	cnf := &CNF{}
	var cur []int
	sawHeader := false
	for _, line := range strings.Split(string(data), "\n") {
		line = strings.TrimSpace(line)
		if line == "" || line[0] == 'c' {
			continue
		}
		if line[0] == '%' {
			break
		}
		if line[0] == 'p' {
			f := strings.Fields(line)
			if len(f) < 4 || f[1] != "cnf" {
				return nil, fmt.Errorf("solverbridge: bad DIMACS header %q", line)
			}
			n, err := strconv.Atoi(f[2])
			if err != nil || n < 0 {
				return nil, fmt.Errorf("solverbridge: bad variable count in %q", line)
			}
			cnf.NumVars = n
			sawHeader = true
			continue
		}
		for _, tok := range strings.Fields(line) {
			v, err := strconv.Atoi(tok)
			if err != nil {
				return nil, fmt.Errorf("solverbridge: bad literal %q", tok)
			}
			if v == 0 {
				cnf.Clauses = append(cnf.Clauses, cur)
				cur = nil
				continue
			}
			cur = append(cur, v)
		}
	}
	if len(cur) != 0 {
		return nil, errors.New("solverbridge: unterminated final clause")
	}
	if !sawHeader {
		return nil, errors.New("solverbridge: missing 'p cnf' header")
	}
	return cnf, nil
}

// CheckModel independently checks that model (a set of signed literals) satisfies
// every clause. A clause is satisfied only by an explicitly true literal; a model
// that sets a variable both ways is rejected.
func (c *CNF) CheckModel(model []int) error {
	val := make(map[int]bool, len(model))
	for _, l := range model {
		if l == 0 {
			continue
		}
		v := l
		if v < 0 {
			v = -v
		}
		want := l > 0
		if old, ok := val[v]; ok && old != want {
			return fmt.Errorf("model assigns variable %d both true and false", v)
		}
		val[v] = want
	}
	for i, cl := range c.Clauses {
		sat := false
		for _, l := range cl {
			v := l
			if v < 0 {
				v = -v
			}
			if b, ok := val[v]; ok && b == (l > 0) {
				sat = true
				break
			}
		}
		if !sat {
			return fmt.Errorf("clause %d %v is not satisfied by the model", i+1, cl)
		}
	}
	return nil
}

type capWriter struct {
	buf bytes.Buffer
	max int
}

func (w *capWriter) Write(p []byte) (int, error) {
	if w.buf.Len() < w.max {
		room := w.max - w.buf.Len()
		if len(p) > room {
			w.buf.Write(p[:room])
		} else {
			w.buf.Write(p)
		}
	}
	return len(p), nil
}

func parseStdout(out string) (claim string, model []int) {
	claim = "UNKNOWN"
	for _, line := range strings.Split(out, "\n") {
		line = strings.TrimSpace(line)
		switch {
		case strings.HasPrefix(line, "s "):
			s := strings.TrimSpace(line[2:])
			switch s {
			case "SATISFIABLE":
				claim = "SAT"
			case "UNSATISFIABLE":
				claim = "UNSAT"
			}
		case strings.HasPrefix(line, "v ") || line == "v":
			for _, tok := range strings.Fields(line[1:]) {
				if n, err := strconv.Atoi(tok); err == nil && n != 0 {
					model = append(model, n)
				}
			}
		}
	}
	return
}

func parseMiniSatFile(b []byte) (claim string, model []int) {
	lines := strings.Fields(string(b))
	if len(lines) == 0 {
		return "UNKNOWN", nil
	}
	switch lines[0] {
	case "UNSAT":
		return "UNSAT", nil
	case "SAT":
		for _, tok := range lines[1:] {
			if n, err := strconv.Atoi(tok); err == nil && n != 0 {
				model = append(model, n)
			}
		}
		return "SAT", model
	}
	return "UNKNOWN", nil
}

// SolveDIMACS runs one solver on cnfPath and independently verifies its claim.
func SolveDIMACS(ctx context.Context, s Solver, cnfPath string, opts Options) (SolveResult, error) {
	res := SolveResult{Solver: s.Name, SolverPath: s.Path, Claim: "UNKNOWN", Status: kernel.StatusUnknown}
	if opts.Timeout <= 0 {
		opts.Timeout = 60 * time.Second
	}
	if opts.VerifyTimeout <= 0 {
		opts.VerifyTimeout = 120 * time.Second
	}
	cnfBytes, err := os.ReadFile(cnfPath)
	if err != nil {
		return res, fmt.Errorf("solverbridge: read cnf: %w", err)
	}
	cnf, err := ParseDIMACS(cnfBytes)
	if err != nil {
		return res, err
	}
	absCNF, err := filepath.Abs(cnfPath)
	if err != nil {
		return res, err
	}
	tmp, err := os.MkdirTemp("", "noether-solve-*")
	if err != nil {
		return res, err
	}
	defer os.RemoveAll(tmp)
	dratPath := filepath.Join(tmp, "proof.drat")
	outPath := filepath.Join(tmp, "result.out")

	args := make([]string, len(s.ArgsTemplate))
	for i, a := range s.ArgsTemplate {
		a = strings.ReplaceAll(a, "{cnf}", absCNF)
		a = strings.ReplaceAll(a, "{drat}", dratPath)
		a = strings.ReplaceAll(a, "{out}", outPath)
		args[i] = a
	}
	bin := s.Path
	if !opts.NoLimits {
		if pl, err := exec.LookPath("prlimit"); err == nil {
			mem := opts.MemLimitBytes
			if mem == 0 {
				mem = 4 << 30
			}
			cpu := opts.CPUSeconds
			if cpu == 0 {
				cpu = uint64(opts.Timeout/time.Second) + 5
			}
			args = append([]string{"--as=" + strconv.FormatUint(mem, 10), "--cpu=" + strconv.FormatUint(cpu, 10), "--", s.Path}, args...)
			bin = pl
			res.LimitsApplied = true
		}
	}

	cctx, cancel := context.WithTimeout(ctx, opts.Timeout)
	defer cancel()
	cmd := exec.CommandContext(cctx, bin, args...)
	cmd.WaitDelay = 2 * time.Second
	stdout := &capWriter{max: 64 << 20}
	stderr := &capWriter{max: 1 << 20}
	cmd.Stdout, cmd.Stderr = stdout, stderr
	t0 := time.Now()
	runErr := cmd.Run() // exit codes (10/20) are untrusted and ignored
	res.SolveMs = float64(time.Since(t0).Microseconds()) / 1000.0
	if cctx.Err() != nil {
		res.Detail = fmt.Sprintf("solver %s timed out after %s", s.Name, opts.Timeout)
		return res, nil
	}
	var started bool
	var ee *exec.ExitError
	if runErr == nil || errors.As(runErr, &ee) {
		started = true
	}
	if !started {
		return res, fmt.Errorf("solverbridge: cannot run %s: %w", s.Path, runErr)
	}

	var claim string
	var model []int
	switch s.Format {
	case FormatMiniSatFile:
		b, _ := os.ReadFile(outPath)
		claim, model = parseMiniSatFile(b)
	default:
		claim, model = parseStdout(stdout.buf.String())
	}
	res.Claim = claim

	switch claim {
	case "SAT":
		res.Model = model
		if err := cnf.CheckModel(model); err != nil {
			res.Status = kernel.StatusRefuted
			res.Detail = "solver claimed SAT but model fails independent check: " + err.Error()
			return res, nil
		}
		res.Status = kernel.StatusChecked
		res.Detail = "model independently checked against every clause"
		return res, nil
	case "UNSAT":
		return verifyUNSAT(ctx, s, absCNF, dratPath, opts, res)
	default:
		res.Detail = "solver gave no SAT/UNSAT answer: " + strings.TrimSpace(stderr.buf.String())
		return res, nil
	}
}

func verifyUNSAT(ctx context.Context, s Solver, cnfPath, dratPath string, opts Options, res SolveResult) (SolveResult, error) {
	st, err := os.Stat(dratPath)
	if err != nil || !s.EmitsDRAT {
		res.Detail = "solver claimed UNSAT but emitted no DRAT proof; cannot verify (UNKNOWN)"
		return res, nil
	}
	res.DRATBytes = st.Size()
	vbin, err := FindVerifier(opts.VerifyBin)
	if err != nil {
		res.Detail = err.Error() + "; UNSAT claim left UNKNOWN"
		return res, nil
	}
	vctx, cancel := context.WithTimeout(ctx, opts.VerifyTimeout)
	defer cancel()
	cmd := exec.CommandContext(vctx, vbin, "--dimacs", cnfPath, "--drat", dratPath)
	cmd.WaitDelay = 2 * time.Second
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	t0 := time.Now()
	runErr := cmd.Run()
	res.VerifyMs = float64(time.Since(t0).Microseconds()) / 1000.0
	res.VerifierOutput = strings.TrimSpace(out.String())
	if vctx.Err() != nil {
		res.Detail = "bin/noether-verify timed out; UNSAT claim left UNKNOWN"
		return res, nil
	}
	if runErr == nil {
		res.Status = kernel.StatusProved
		res.Detail = "DRAT proof accepted by bin/noether-verify (exit 0)"
		return res, nil
	}
	var ee *exec.ExitError
	if errors.As(runErr, &ee) {
		res.Status = kernel.StatusRefuted
		res.Detail = fmt.Sprintf("bin/noether-verify rejected the DRAT proof (exit %d)", ee.ExitCode())
		return res, nil
	}
	return res, fmt.Errorf("solverbridge: cannot run verifier: %w", runErr)
}

// SolveDIMACSWithBestSolver tries discovered solvers in preference order
// (kissat, cadical, minisat, z3) and returns the first definitive result
// (PROVED, CHECKED, or REFUTED = a caught lie / rejected proof). Solvers that
// time out, give no answer, or cannot prove UNSAT fall through to the next one.
// If none is definitive, the last (UNKNOWN) result is returned.
func SolveDIMACSWithBestSolver(ctx context.Context, cnfPath string, opts Options) (SolveResult, error) {
	solvers := DiscoverSolvers(opts.SolverSearch...)
	if len(solvers) == 0 {
		return SolveResult{Claim: "UNKNOWN", Status: kernel.StatusUnknown}, errors.New("solverbridge: no SAT solver found (kissat, cadical, minisat, z3)")
	}
	var last SolveResult
	var lastErr error
	for _, s := range solvers {
		r, err := SolveDIMACS(ctx, s, cnfPath, opts)
		if err != nil {
			lastErr = err
			continue
		}
		last = r
		if r.Status == kernel.StatusProved || r.Status == kernel.StatusChecked || r.Status == kernel.StatusRefuted {
			return r, nil
		}
	}
	if last.Solver == "" && lastErr != nil {
		return last, lastErr
	}
	return last, nil
}
