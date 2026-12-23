package repair

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"

	"noether/internal/cells"
	"noether/internal/kernel"
	"noether/internal/sandbox"
)

// Diag is one error diagnostic observed while verifying a candidate in the sandbox.
type Diag struct {
	Code     string            `json:"code"`
	Message  string            `json:"message"`
	Hint     string            `json:"hint,omitempty"`
	Expected string            `json:"expected,omitempty"`
	Actual   string            `json:"actual,omitempty"`
	DimDiff  map[string]string `json:"dim_diff,omitempty"`
	Line     int               `json:"line"`
	Col      int               `json:"col"`
	EndCol   int               `json:"end_col,omitempty"`
	// Stage orders pipeline phases: 0 parse/lex, 1 static check, 2 verification/runtime.
	// Errors of a later stage are only visible once earlier stages pass.
	Stage int `json:"stage"`
}

func (d Diag) key() string { return d.Code + "|" + d.Message }

func (d Diag) String() string {
	s := fmt.Sprintf("L%d [%s]: %s", d.Line, d.Code, d.Message)
	if d.Hint != "" {
		s += " (" + d.Hint + ")"
	}
	return s
}

func stageOf(code string) int {
	switch {
	case strings.HasPrefix(code, "E_PARSE"), strings.HasPrefix(code, "E_LEX"), strings.HasPrefix(code, "E_IMPORT"):
		return 0
	case strings.HasPrefix(code, "E_RUNTIME"), strings.HasPrefix(code, "E_VC"), strings.HasPrefix(code, "E_SANDBOX"):
		return 2
	}
	return 1
}

// Outcome is the verdict of verifying one source file inside the sandbox.
type Outcome struct {
	Engine       string
	Diags        []Diag
	RefutedCells int
	Status       kernel.Status
}

// Verifier verifies one sandbox file. Implementations must not mutate it.
type Verifier interface {
	Verify(file string) (Outcome, error)
}

func (o Outcome) maxStage() int {
	m := 0
	for _, d := range o.Diags {
		if d.Stage > m {
			m = d.Stage
		}
	}
	return m
}

func (o Outcome) count(key string) int {
	n := 0
	for _, d := range o.Diags {
		if d.key() == key {
			n++
		}
	}
	return n
}

// ---------------------------------------------------------------------------
// Sealed binary-backed verifier: runs `bin/noether check` then `bin/noether run` inside the
// swarm bwrap sandbox with a scrubbed environment and a wall-clock timeout. Runtime-only failures (assert, assert_eq) are only visible
// through `run`, so it is required for the soundness guard to be meaningful.
// ---------------------------------------------------------------------------

// sealedVerifier runs bin/noether check + run ONLY inside the swarm's bwrap minimal-rootfs sandbox
// (internal/sandbox == swarm.RunInSandbox; mode linux-bwrap-fs-net-pid+prlimit): the host
// filesystem, network, /home, /workspace and /etc are invisible, writes land in a private
// tmpfs, and the only host file exposed is the noether binary at /opt/noether/bin/noether.
// If that sandbox is unavailable it FAILS CLOSED: it never executes a candidate on the host.
type sealedVerifier struct {
	bin       string
	timeout   time.Duration
	forceMode sandbox.IsolationMode // tests only; any mode that is not bwrap-fs is refused anyway
}

type jsonDiag struct {
	Code     string `json:"code"`
	Severity string `json:"severity"`
	Span     struct {
		Line   int `json:"line"`
		Col    int `json:"col"`
		EndCol int `json:"end_col"`
	} `json:"span"`
	Message  string            `json:"message"`
	Expected string            `json:"expected"`
	Actual   string            `json:"actual"`
	DimDiff  map[string]string `json:"dim_diff"`
	Hint     string            `json:"hint"`
}

type jsonResult struct {
	Diagnostics []jsonDiag `json:"diagnostics"`
	Status      string     `json:"status"`
}

func parseJSONResult(out []byte) (jsonResult, bool) {
	var r jsonResult
	out = bytes.TrimSpace(out)
	if json.Unmarshal(out, &r) == nil && r.Status != "" {
		return r, true
	}
	// Tolerate program output printed before the JSON object.
	for i := bytes.LastIndex(out, []byte("\n{")); i >= 0; i = bytes.LastIndex(out[:i], []byte("\n{")) {
		if json.Unmarshal(bytes.TrimSpace(out[i:]), &r) == nil && r.Status != "" {
			return r, true
		}
	}
	return r, false
}

func (v sealedVerifier) exec(file, sub string) (jsonResult, error) {
	mode := v.forceMode
	if mode == "" {
		mode = sandbox.DetectIsolationMode()
	}
	if !mode.IsBwrapFS() {
		return jsonResult{}, &SealError{Mode: mode}
	}
	// Candidate + its (already screened) imports are COPIED into the sandbox workdir through
	// SandboxSpec.Inputs and referenced by basename; nothing else from the host is visible.
	dir := filepath.Dir(file)
	inputs := []string{file}
	if ents, err := os.ReadDir(dir); err == nil {
		for _, e := range ents {
			if !e.IsDir() && filepath.Ext(e.Name()) == ".noe" && e.Name() != filepath.Base(file) {
				inputs = append(inputs, filepath.Join(dir, e.Name()))
			}
		}
	}
	argv := []string{v.bin, sub, "--json"}
	if sub == "run" {
		// defence in depth: the interpreter itself also denies host effects (plot_svg, FS imports
		// outside the file's directory) with E_SANDBOX_DENIED.
		argv = append(argv, "--sandbox")
	}
	argv = append(argv, filepath.Base(file))
	sr := sandbox.RunInSandbox(sandbox.SandboxSpec{
		Argv:      argv,
		Inputs:    inputs,
		ForceMode: v.forceMode,
		Timeout:   v.timeout,
		Env:       []string{"PATH=/opt/noether/bin:/usr/bin:/bin", "HOME=/work", "TMPDIR=/tmp", "LC_ALL=C", "LANG=C", "NOETHER_LEDGER=off"},
	})
	if !sr.IsolationMode.IsBwrapFS() {
		return jsonResult{}, &SealError{Mode: sr.IsolationMode}
	}
	if !sr.SandboxCleaned {
		return jsonResult{}, fmt.Errorf("repair: sealed sandbox directory %s was not cleaned", sr.SandboxDir)
	}
	if sr.TimedOut {
		return jsonResult{Diagnostics: []jsonDiag{{Code: "E_SANDBOX_TIMEOUT", Severity: "error", Message: fmt.Sprintf("noether %s exceeded %s sandbox timeout", sub, v.timeout)}}, Status: "error"}, nil
	}
	if r, ok := parseJSONResult([]byte(sr.Stdout)); ok {
		return r, nil
	}
	if sr.Error != "" && sr.ExitCode < 0 {
		return jsonResult{}, fmt.Errorf("repair: cannot execute %s in the sealed sandbox: %s", v.bin, sr.Error)
	}
	msg := strings.TrimSpace(sr.Stderr)
	if len(msg) > 300 {
		msg = msg[:300]
	}
	return jsonResult{Diagnostics: []jsonDiag{{Code: "E_SANDBOX_EXEC", Severity: "error", Message: "unparsable noether " + sub + " output: " + msg}}, Status: "error"}, nil
}

func convertDiags(in []jsonDiag) []Diag {
	var out []Diag
	for _, d := range in {
		if d.Severity != "error" && d.Severity != "" {
			continue
		}
		out = append(out, Diag{Code: d.Code, Message: d.Message, Hint: d.Hint, Expected: d.Expected, Actual: d.Actual,
			DimDiff: d.DimDiff, Line: d.Span.Line, Col: d.Span.Col, EndCol: d.Span.EndCol, Stage: stageOf(d.Code)})
	}
	return out
}

func (v sealedVerifier) Verify(file string) (Outcome, error) {
	o := Outcome{Engine: "bin/noether check+run (sealed: " + string(v.modeName()) + ")"}
	chk, err := v.exec(file, "check")
	if err != nil {
		return o, err
	}
	o.Diags = convertDiags(chk.Diagnostics)
	if len(o.Diags) == 0 && chk.Status != "ok" && chk.Status != "" {
		o.Diags = append(o.Diags, Diag{Code: "E_SANDBOX_EXEC", Message: "noether check status " + chk.Status, Line: 1, Col: 1, Stage: 2})
	}
	if len(o.Diags) == 0 {
		run, err := v.exec(file, "run")
		if err != nil {
			return o, err
		}
		o.Diags = convertDiags(run.Diagnostics)
		if len(o.Diags) == 0 && run.Status != "ok" && run.Status != "" {
			o.Diags = append(o.Diags, Diag{Code: "E_SANDBOX_EXEC", Message: "noether run status " + run.Status, Line: 1, Col: 1, Stage: 2})
		}
	}
	return finishOutcome(o, file), nil
}

func (v sealedVerifier) modeName() sandbox.IsolationMode {
	if v.forceMode != "" {
		return v.forceMode
	}
	return sandbox.DetectIsolationMode()
}

// finishOutcome sorts diagnostics deterministically and derives the honest status
// from the Level 7 mesh: a file is only CHECKED-or-better when BOTH the verifier
// pipeline reports no error AND the cell mesh has zero refuted cells.
func finishOutcome(o Outcome, file string) Outcome {
	sort.SliceStable(o.Diags, func(i, j int) bool {
		a, b := o.Diags[i], o.Diags[j]
		if a.Stage != b.Stage {
			return a.Stage < b.Stage
		}
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return a.Col < b.Col
	})
	rep, err := cells.Analyze(file)
	if err == nil {
		o.RefutedCells = rep.RefutedCells
		if len(o.Diags) == 0 && rep.RefutedCells > 0 {
			for _, c := range rep.Cells {
				if c.Status == kernel.StatusRefuted && c.Code != "" {
					o.Diags = append(o.Diags, Diag{Code: c.Code, Message: c.Message, Hint: c.Hint, Line: c.Line, Col: c.Col, Stage: stageOf(c.Code)})
				}
			}
		}
		o.Status = rep.OverallStatus
	}
	if len(o.Diags) > 0 {
		o.Status = kernel.StatusRefuted
		if len(o.Diags) > o.RefutedCells {
			o.RefutedCells = len(o.Diags)
		}
	} else if o.Status == "" || o.Status == kernel.StatusRefuted {
		o.Status = kernel.StatusChecked
	}
	return o
}

// locateNoether finds a noether binary: explicit path, $NOETHER_BIN, the running
// executable when it is itself noether, then bin/noether next to the nearest go.mod
// above the working directory or the target file.
func locateNoether(explicit, target string) string {
	var cands []string
	cands = append(cands, explicit, os.Getenv("NOETHER_BIN"))
	if exe, err := os.Executable(); err == nil && filepath.Base(exe) == "noether" {
		cands = append(cands, exe)
	}
	roots := []string{}
	if wd, err := os.Getwd(); err == nil {
		roots = append(roots, wd)
	}
	if abs, err := filepath.Abs(target); err == nil {
		roots = append(roots, filepath.Dir(abs))
	}
	for _, r := range roots {
		for dir := r; ; dir = filepath.Dir(dir) {
			cands = append(cands, filepath.Join(dir, "bin", "noether"))
			if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
				break
			}
			if filepath.Dir(dir) == dir {
				break
			}
		}
	}
	for _, c := range cands {
		if c == "" {
			continue
		}
		if st, err := os.Stat(c); err == nil && !st.IsDir() && st.Mode()&0o111 != 0 {
			return c
		}
	}
	return ""
}
