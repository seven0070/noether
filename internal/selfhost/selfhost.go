// Package selfhost runs Noether's Core .noe Self-Hosting Compiler Bootstrap check.
//
// bootstrap/selfhost_compiler.noe is a small but real compiler (lexer, scope-checked
// precedence-climbing parser, Go emitter) written IN .noe for the "mini-noe" core language.
// This package executes it three ways and cross-checks the results:
//
//	Stage-0  reference interpreter:  noether run selfhost_compiler.noe        -> Go source G0
//	Stage-1  native compiler binary: codegen.BuildGoBinary(EmitGo(compiler))  -> Go source G1
//	Stage-2  native binary built by go build from G1                          -> program output
//
// The check requires G0 == G1 byte-for-byte (interpreted and natively compiled copies of the
// compiler agree, and re-running Stage-1 reproduces G1), that G1 is syntactically valid Go,
// and that the Stage-2 program prints exactly what an independent Go reference interpreter
// of mini-noe (see refinterp.go) predicts.
//
// HONEST SCOPE: epistemic status is CHECKED (differential execution), never PROVED. This is
// a Core .noe self-hosting bootstrap of a tiny language. It is NOT a rewrite of Noether's
// ~86k-LOC Go implementation, and the .noe compiler does not compile itself (mini-noe has
// no functions, lists or records). The Go toolchain and bin/noether are untrusted tools
// outside the minimal TCB.
package selfhost

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"

	"noether/internal/codegen"
	"noether/internal/kernel"
)

// ErrorPrefix starts the single line the .noe compiler prints when the embedded program is invalid.
const ErrorPrefix = "// SELFHOST-ERROR"

// Scope is the honest scope statement stamped on every Result.
const Scope = "Core .noe Self-Hosting Compiler Bootstrap: mini-noe compiler written in .noe, " +
	"checked by interpreter/Stage-1/Stage-2 differential execution; not a rewrite of the Go implementation; CHECKED, never PROVED"

const execTimeout = 3 * time.Minute

// Result is the outcome of a bootstrap check.
type Result struct {
	Status         kernel.Status `json:"status"` // always CHECKED
	Scope          string        `json:"scope"`
	Program        string        `json:"program"` // the mini-noe program embedded in the compiler
	InterpreterGo  string        `json:"-"`       // G0: Go source printed by "noether run"
	Stage1Go       string        `json:"-"`       // G1: Go source printed by the Stage-1 native binary
	Stage2Output   string        `json:"stage2_output"`
	ExpectedOutput string        `json:"expected_output"` // from the independent Go reference interpreter
	CompilerSHA256 string        `json:"compiler_sha256"`
	EmittedSHA256  string        `json:"emitted_go_sha256"`
	Stage2SHA256   string        `json:"stage2_output_sha256"`
	GoBytesEqual   bool          `json:"interp_stage1_bytes_equal"`
	FixedPoint     bool          `json:"fixed_point"` // G0 == G1 and a Stage-1 re-run reproduces G1
	Stage2Matches  bool          `json:"stage2_matches_expected"`
	Stage1Build    time.Duration `json:"stage1_build_ns"`
	Stage2Build    time.Duration `json:"stage2_build_ns"`
}

func sha(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

var (
	embedRe = regexp.MustCompile("(?s)(// BEGIN-EMBEDDED-PROGRAM\n).*?(// END-EMBEDDED-PROGRAM)")
	srcRe   = regexp.MustCompile("(?s)let SRC = \\[(.*?)\\]")
)

// EmbedProgram returns compilerSrc with its embedded mini-noe program replaced by program.
// The program is stored as a list of character codes (the Go backend has no String indexing)
// preceded by a human-readable comment copy.
func EmbedProgram(compilerSrc, program string) (string, error) {
	loc := embedRe.FindStringSubmatchIndex(compilerSrc)
	if loc == nil {
		return "", fmt.Errorf("selfhost: embedded-program markers not found")
	}
	var b strings.Builder
	for _, l := range strings.Split(strings.TrimSuffix(program, "\n"), "\n") {
		b.WriteString("// | " + l + "\n")
	}
	b.WriteString("let SRC = [")
	for i := 0; i < len(program); i++ {
		c := program[i]
		if c > 126 || (c < 32 && c != '\n' && c != '\t' && c != '\r') {
			return "", fmt.Errorf("selfhost: program byte %d at offset %d is not printable ASCII", c, i)
		}
		if i%24 == 0 {
			b.WriteString("\n  ")
		}
		b.WriteString(strconv.Itoa(int(c)))
		if i != len(program)-1 {
			b.WriteString(", ")
		}
	}
	b.WriteString("\n]\n")
	// loc[3] is the end of the BEGIN line, loc[4] the start of the END marker.
	return compilerSrc[:loc[3]] + b.String() + compilerSrc[loc[4]:], nil
}

// ExtractProgram decodes the mini-noe program embedded in a compiler source file.
func ExtractProgram(compilerSrc string) (string, error) {
	blk := embedRe.FindString(compilerSrc)
	if blk == "" {
		return "", fmt.Errorf("selfhost: embedded-program markers not found")
	}
	m := srcRe.FindStringSubmatch(blk)
	if m == nil {
		return "", fmt.Errorf("selfhost: let SRC = [...] not found in embedded block")
	}
	var out []byte
	for _, f := range strings.Split(m[1], ",") {
		f = strings.TrimSpace(f)
		if f == "" {
			continue
		}
		n, err := strconv.Atoi(f)
		if err != nil || n < 0 || n > 126 {
			return "", fmt.Errorf("selfhost: bad character code %q in SRC", f)
		}
		out = append(out, byte(n))
	}
	return string(out), nil
}

func runCmd(dir, name string, args ...string) (stdout, stderr []byte, err error) {
	ctx, cancel := context.WithTimeout(context.Background(), execTimeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir = dir
	var so, se bytes.Buffer
	cmd.Stdout, cmd.Stderr = &so, &se
	err = cmd.Run()
	return so.Bytes(), se.Bytes(), err
}

func truncate(b []byte) string {
	if len(b) > 2000 {
		return string(b[:2000]) + "...(truncated)"
	}
	return string(b)
}

// RunInterpreter runs the compiler under "noether run" (Stage-0) and returns its stdout.
func RunInterpreter(noetherBin, compilerNoePath string) (string, error) {
	abs, err := filepath.Abs(compilerNoePath)
	if err != nil {
		return "", err
	}
	bin, err := filepath.Abs(noetherBin)
	if err != nil {
		return "", err
	}
	scratch, err := os.MkdirTemp("", "noether-selfhost-run-*") // keeps the ledger out of the caller's cwd
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(scratch)
	out, se, err := runCmd(scratch, bin, "run", abs)
	if err != nil {
		return "", fmt.Errorf("selfhost: noether run failed: %v\n%s", err, truncate(se))
	}
	return string(out), nil
}

// BuildStage1 compiles the .noe compiler itself to a native binary via internal/codegen.
func BuildStage1(compilerNoePath, outPath string) (time.Duration, error) {
	res, err := codegen.EmitGo(compilerNoePath)
	if err != nil {
		return 0, fmt.Errorf("selfhost: codegen of compiler failed: %w", err)
	}
	t0 := time.Now()
	if err := codegen.BuildGoBinary(res.GoSource, outPath); err != nil {
		return 0, fmt.Errorf("selfhost: Stage-1 build failed: %w", err)
	}
	return time.Since(t0), nil
}

// RunBootstrapCheck executes the full Stage-0 / Stage-1 / Stage-2 bootstrap described in the
// package comment. On a later-stage failure it returns the partially filled Result and an error.
func RunBootstrapCheck(noetherBin, compilerNoePath string) (*Result, error) {
	srcBytes, err := os.ReadFile(compilerNoePath)
	if err != nil {
		return nil, fmt.Errorf("selfhost: %w", err)
	}
	res := &Result{Status: kernel.StatusChecked, Scope: Scope, CompilerSHA256: sha(srcBytes)}
	prog, err := ExtractProgram(string(srcBytes))
	if err != nil {
		return res, err
	}
	res.Program = prog
	expected, err := ReferenceRun(prog)
	if err != nil {
		return res, fmt.Errorf("selfhost: reference interpreter rejects the embedded program: %w", err)
	}
	res.ExpectedOutput = expected

	// Stage-0: the reference interpreter runs the .noe compiler.
	g0, err := RunInterpreter(noetherBin, compilerNoePath)
	if err != nil {
		return res, err
	}
	res.InterpreterGo = g0
	if strings.HasPrefix(g0, ErrorPrefix) {
		return res, fmt.Errorf("selfhost: .noe compiler rejected the embedded program: %s", strings.TrimSpace(g0))
	}

	work, err := os.MkdirTemp("", "noether-selfhost-*")
	if err != nil {
		return res, err
	}
	defer os.RemoveAll(work)

	// Stage-1: the .noe compiler compiled to a native binary by internal/codegen.
	stage1 := filepath.Join(work, "stage1")
	if res.Stage1Build, err = BuildStage1(compilerNoePath, stage1); err != nil {
		return res, err
	}
	o1, se1, err := runCmd(work, stage1)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-1 binary failed: %v\n%s", err, truncate(se1))
	}
	res.Stage1Go = string(o1)
	res.GoBytesEqual = g0 == string(o1)
	if !res.GoBytesEqual {
		return res, fmt.Errorf("selfhost: Stage-0 (interpreter) and Stage-1 (native) outputs differ at byte %d (sha %s vs %s)",
			firstDiff(g0, string(o1)), sha([]byte(g0)), sha(o1))
	}
	o1b, _, err := runCmd(work, stage1)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-1 re-run failed: %w", err)
	}
	res.FixedPoint = bytes.Equal(o1, o1b)
	if !res.FixedPoint {
		return res, fmt.Errorf("selfhost: Stage-1 output is not deterministic")
	}
	res.EmittedSHA256 = sha(o1)
	if _, perr := parser.ParseFile(token.NewFileSet(), "emitted.go", o1, parser.AllErrors); perr != nil {
		return res, fmt.Errorf("selfhost: emitted Go does not parse: %w", perr)
	}

	// Stage-2: the Go emitted by the .noe compiler, built natively and executed.
	stage2 := filepath.Join(work, "stage2")
	t0 := time.Now()
	if err := codegen.BuildGoBinary(string(o1), stage2); err != nil {
		return res, fmt.Errorf("selfhost: Stage-2 build failed: %w", err)
	}
	res.Stage2Build = time.Since(t0)
	o2, se2, err := runCmd(work, stage2)
	if err != nil {
		return res, fmt.Errorf("selfhost: Stage-2 binary failed: %v\n%s", err, truncate(se2))
	}
	res.Stage2Output = string(o2)
	res.Stage2SHA256 = sha(o2)
	res.Stage2Matches = res.Stage2Output == expected
	if !res.Stage2Matches {
		return res, fmt.Errorf("selfhost: Stage-2 output differs from reference at byte %d:\n got: %q\nwant: %q",
			firstDiff(res.Stage2Output, expected), res.Stage2Output, expected)
	}
	return res, nil
}

func firstDiff(a, b string) int {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if a[i] != b[i] {
			return i
		}
	}
	return n
}
