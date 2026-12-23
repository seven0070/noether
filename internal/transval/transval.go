// Package transval is Noether's bounded translation validation: it differentially
// executes a .noe program on the reference interpreter (bin/noether run) and on the
// natively compiled Go produced by internal/codegen, and compares exact stdout, exit
// code and stderr class. Agreement is evidence only (status CHECKED, never PROVED);
// any divergence is REFUTED. Programs the backend cannot compile are UNKNOWN.
package transval

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"time"

	"noether/internal/codegen"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

// RunTimeout bounds each interpreter / compiled-binary execution.
var RunTimeout = 120 * time.Second

// MaxWorkers bounds concurrent validations in ValidateBatch.
var MaxWorkers = 4

// Report records one bounded translation-validation check.
type Report struct {
	File            string           `json:"file"`
	Modules         []string         `json:"modules,omitempty"` // source files covered by SourceSHA256 (more than one for programs with imports)
	RefOutput       string           `json:"ref_output"`        // exact interpreter stdout
	CompiledOutput  string           `json:"compiled_output"`   // exact compiled-binary stdout
	RefExit         int              `json:"ref_exit"`
	CompiledExit    int              `json:"compiled_exit"`
	RefStderr       string           `json:"ref_stderr_class"`      // "none" | "warning" | "error"
	CompiledStderr  string           `json:"compiled_stderr_class"` // "none" | "warning" | "error"
	RefErrCode      string           `json:"ref_error_code,omitempty"`
	CompiledErrCode string           `json:"compiled_error_code,omitempty"`
	SourceSHA256    string           `json:"source_sha256"`
	GoSHA256        string           `json:"go_sha256,omitempty"`
	BinarySHA256    string           `json:"binary_sha256,omitempty"`
	Equivalent      bool             `json:"equivalent"`
	VerifiedStatus  kernel.Status    `json:"verified_status"` // CHECKED | REFUTED | UNKNOWN (never PROVED)
	Detail          string           `json:"detail,omitempty"`
	PackagePath     string           `json:"package_path,omitempty"`
	Package         *pkgcert.Package `json:"-"`
}

// BatchReport aggregates ValidateBatch results (in input order).
type BatchReport struct {
	Reports       []Report      `json:"reports"`
	Total         int           `json:"total"`
	Checked       int           `json:"checked"`
	Refuted       int           `json:"refuted"`
	Unknown       int           `json:"unknown"`
	OverallStatus kernel.Status `json:"overall_status"` // REFUTED if any REFUTED, else UNKNOWN if any UNKNOWN, else CHECKED
	BatchSHA256   string        `json:"batch_sha256"`   // digest over the per-file digests
}

var diagOnlyRE = regexp.MustCompile(`^\s*(warning|note)\[`)

var errCodeRE = regexp.MustCompile(`error\[([A-Za-z0-9_]+)\]`)

type execResult struct {
	stdout, stderr string
	exit           int
}

func runCmd(cmd *exec.Cmd) (execResult, error) {
	var so, se bytes.Buffer
	cmd.Stdout, cmd.Stderr = &so, &se
	err := cmd.Run()
	r := execResult{stdout: so.String(), stderr: se.String()}
	if err != nil {
		var ee *exec.ExitError
		if errors.As(err, &ee) {
			r.exit = ee.ExitCode()
			return r, nil
		}
		return r, err
	}
	return r, nil
}

// stderrClass reduces stderr to a coarse class so message wording and source spans
// (which legitimately differ between interpreter and compiled code) are not compared:
// "none" (empty), "warning" (only warning[...]/note[...] diagnostics, e.g. the interpreter's
// static runtime-guard notices) or "error" (any error[...] or unstructured stderr text).
func stderrClass(s string) (class, code string) {
	if strings.TrimSpace(s) == "" {
		return "none", ""
	}
	if m := errCodeRE.FindStringSubmatch(s); m != nil {
		return "error", m[1]
	}
	if diagOnlyRE.MatchString(s) && !strings.Contains(s, "panic:") {
		return "warning", ""
	}
	return "error", ""
}

// failed reports whether a class means the program signalled an error.
func failed(class string) bool { return class == "error" }

func sha256Hex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

// Validate transpiles file -> Go -> native binary, runs both noetherBin and the
// compiled binary, compares exact stdout, exit code and stderr class, and (when
// equivalent) seals a Proof-Carrying Package. A divergence returns the REFUTED
// report together with a non-nil error; so does a program codegen cannot compile
// (status UNKNOWN).
func Validate(noetherBin, file, outPkg string) (Report, error) {
	rep := validateOne(noetherBin, file, outPkg, nil)
	return rep, reportErr(rep)
}

// ValidateGoSource is Validate with caller-supplied Go source instead of codegen output
// (used to demonstrate that tampered or miscompiled output is REFUTED).
func ValidateGoSource(noetherBin, file, goSource, outPkg string) (Report, error) {
	rep := validateOne(noetherBin, file, outPkg, &goSource)
	return rep, reportErr(rep)
}

func reportErr(rep Report) error {
	switch rep.VerifiedStatus {
	case kernel.StatusRefuted:
		return fmt.Errorf("transval: REFUTED %s: %s", rep.File, rep.Detail)
	case kernel.StatusUnknown:
		return fmt.Errorf("transval: UNKNOWN %s: %s", rep.File, rep.Detail)
	}
	return nil
}

// ValidateBatch validates every file independently (bounded parallelism) and
// aggregates the verdicts. When outDir is non-empty each equivalent program gets
// <outDir>/<name>.pkg.json. The returned error is non-nil only for infrastructure
// problems; REFUTED/UNKNOWN verdicts are carried in the reports.
func ValidateBatch(noetherBin string, files []string, outDir string) (BatchReport, error) {
	if outDir != "" {
		if err := os.MkdirAll(outDir, 0o755); err != nil {
			return BatchReport{}, err
		}
	}
	reps := make([]Report, len(files))
	sem := make(chan struct{}, max(1, MaxWorkers))
	var wg sync.WaitGroup
	for i, f := range files {
		wg.Add(1)
		go func(i int, f string) {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()
			pkg := ""
			if outDir != "" {
				pkg = filepath.Join(outDir, fmt.Sprintf("%02d_%s.pkg.json", i, strings.TrimSuffix(filepath.Base(f), filepath.Ext(f))))
			}
			reps[i] = validateOne(noetherBin, f, pkg, nil)
		}(i, f)
	}
	wg.Wait()

	br := BatchReport{Reports: reps, Total: len(reps)}
	h := sha256.New()
	for _, r := range reps {
		switch r.VerifiedStatus {
		case kernel.StatusChecked:
			br.Checked++
		case kernel.StatusRefuted:
			br.Refuted++
		default:
			br.Unknown++
		}
		fmt.Fprintf(h, "%s|%s|%s|%s|%s\n", filepath.Base(r.File), r.SourceSHA256, r.GoSHA256, r.BinarySHA256, r.VerifiedStatus)
	}
	br.BatchSHA256 = hex.EncodeToString(h.Sum(nil))
	switch {
	case br.Total == 0:
		br.OverallStatus = kernel.StatusUnknown
	case br.Refuted > 0:
		br.OverallStatus = kernel.StatusRefuted
	case br.Unknown > 0:
		br.OverallStatus = kernel.StatusUnknown
	default:
		br.OverallStatus = kernel.StatusChecked
	}
	return br, nil
}

func validateOne(noetherBin, file, outPkg string, goOverride *string) (rep Report) {
	rep = Report{File: file, VerifiedStatus: kernel.StatusUnknown}
	unknown := func(format string, a ...any) Report {
		rep.VerifiedStatus = kernel.StatusUnknown
		rep.Detail = fmt.Sprintf(format, a...)
		return rep
	}
	srcBytes, err := os.ReadFile(file)
	if err != nil {
		return unknown("read source: %v", err)
	}
	// Programs with local imports are digested (and sealed) over every module of their import graph,
	// so editing an imported file invalidates the verdict; a single file digests exactly its own bytes.
	if bundle, mods, berr := codegen.SourceBundle(file); berr == nil {
		srcBytes = bundle
		rep.Modules = mods
	}
	rep.SourceSHA256 = sha256Hex(srcBytes)

	tmpDir, err := os.MkdirTemp("", "noether-transval-*")
	if err != nil {
		return unknown("tempdir: %v", err)
	}
	defer os.RemoveAll(tmpDir)

	// 1. Reference run on the Noether interpreter.
	ctx, cancel := context.WithTimeout(context.Background(), RunTimeout)
	defer cancel()
	refCmd := exec.CommandContext(ctx, noetherBin, "run", file)
	refCmd.Env = append(os.Environ(), "NOETHER_LEDGER=off")
	ref, err := runCmd(refCmd)
	if err != nil {
		return unknown("reference run could not start: %v", err)
	}

	// 2. .noe -> Go -> native binary (CGO_ENABLED=0).
	var goSrc string
	if goOverride != nil {
		goSrc = *goOverride
	} else {
		cg, err := codegen.EmitGo(file)
		if err != nil {
			return unknown("codegen did not compile this program: %v", err)
		}
		goSrc = cg.GoSource
	}
	rep.GoSHA256 = sha256Hex([]byte(goSrc))
	binFile := filepath.Join(tmpDir, "compiled")
	if err := codegen.BuildGoBinary(goSrc, binFile); err != nil {
		return unknown("go build failed: %v", err)
	}
	binBytes, err := os.ReadFile(binFile)
	if err != nil {
		return unknown("read binary: %v", err)
	}
	rep.BinarySHA256 = sha256Hex(binBytes)

	// 3. Run the compiled binary.
	cctx, ccancel := context.WithTimeout(context.Background(), RunTimeout)
	defer ccancel()
	comp, err := runCmd(exec.CommandContext(cctx, binFile))
	if err != nil {
		return unknown("compiled run could not start: %v", err)
	}

	rep.RefOutput, rep.CompiledOutput = ref.stdout, comp.stdout
	rep.RefExit, rep.CompiledExit = ref.exit, comp.exit
	rep.RefStderr, rep.RefErrCode = stderrClass(ref.stderr)
	rep.CompiledStderr, rep.CompiledErrCode = stderrClass(comp.stderr)

	var diffs []string
	if ref.stdout != comp.stdout {
		diffs = append(diffs, fmt.Sprintf("stdout differs (ref=%q compiled=%q)", ref.stdout, comp.stdout))
	}
	if ref.exit != comp.exit {
		diffs = append(diffs, fmt.Sprintf("exit code differs (ref=%d compiled=%d)", ref.exit, comp.exit))
	}
	if failed(rep.RefStderr) != failed(rep.CompiledStderr) {
		diffs = append(diffs, fmt.Sprintf("stderr class differs (ref=%s compiled=%s)", rep.RefStderr, rep.CompiledStderr))
	}
	if len(diffs) > 0 {
		rep.Equivalent = false
		rep.VerifiedStatus = kernel.StatusRefuted
		rep.Detail = strings.Join(diffs, "; ")
		return rep
	}
	rep.Equivalent = true
	rep.VerifiedStatus = kernel.StatusChecked
	rep.Detail = fmt.Sprintf("stdout, exit code (%d) and stderr class (%s) agree", ref.exit, rep.RefStderr)

	// 4. Seal a Proof-Carrying Package (status stays CHECKED).
	sp := diag.Span{File: filepath.Base(file), Line: 1, Col: 1}
	ob, err := kernel.NewObligation("transval_eq", sp, kernel.StatusChecked, kernel.RuleRuntimeCheck,
		fmt.Sprintf("transval_equiv(%s): ref==compiled stdout=%q exit=%d stderr_class=%s go_sha256=%s",
			filepath.Base(file), comp.stdout, comp.exit, rep.RefStderr, rep.GoSHA256),
		kernel.RuntimeCheckEvidence{Contract: "noether_vm_stdout == compiled_go_stdout && exit_code == exit_code && stderr_class == stderr_class", Passed: true})
	if err != nil {
		return unknown("obligation: %v", err)
	}
	cert := kernel.FinalizeCert(rep.SourceSHA256, []kernel.Obligation{ob})
	pkg, err := pkgcert.Build(filepath.Base(file), srcBytes, binBytes, cert)
	if err != nil {
		return unknown("pkgcert build: %v", err)
	}
	if err := pkgcert.Verify(pkg); err != nil {
		return unknown("pkgcert verify: %v", err)
	}
	if outPkg != "" {
		if err := pkgcert.WriteJSON(outPkg, pkg); err != nil {
			return unknown("write package: %v", err)
		}
		rep.PackagePath = outPkg
	}
	rep.Package = pkg
	// Honest ceiling: bounded differential execution can never exceed CHECKED.
	rep.VerifiedStatus = kernel.StatusChecked
	return rep
}
