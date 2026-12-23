// Package crosscheck runs Noether's two independent verifiers on the same artifact and compares
// their verdicts:
//
//   - Go:     bin/noether-verify (cmd/noether-verify; the minimal TCB: internal/kernel, internal/drat,
//     internal/sat/rup), and
//   - Python: tools/verify_py/noether_verify.py (Python 3 standard library only, a from-spec
//     re-implementation that shares no code with the Go checker).
//
// This package is NOT part of the trusted computing base. It only launches the two verifiers as
// separate OS processes, records what each one independently said, and refuses to blur the
// result:
//
//   - Agreed is true ONLY when both verifiers independently returned VALID (exit 0) or both
//     independently returned INVALID (exit 1).
//   - If Python abstains with exit 3 (UNSUPPORTED: it does not implement some proof rule) the
//     report is Status "PARTIAL_UNSUPPORTED": Python did NOT check it, Agreed is false, and the
//     Go verdict stands alone. Python is never reported as having verified what it abstained on.
//   - If one verifier says VALID and the other INVALID the report has Disagreement=true and an
//     error is returned (the artifact must be treated as unverified).
//   - Any other exit code (usage error, internal error, spawn failure, timeout) is Status "ERROR"
//     with an error.
//
// noether-verify has no --pkg mode (and the minimal TCB must not grow one), so for noether.pkg/v1
// packages the Go side is: structural package checks done here (schema, source SHA-256, status
// agreement) plus bin/noether-verify --cert on the embedded certificate bytes. That is stated in
// Report.Go.Method so nobody mistakes it for a native package verifier.
package crosscheck

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

// Outcome names for a single verifier run.
const (
	OutcomeValid       = "VALID"       // exit 0
	OutcomeInvalid     = "INVALID"     // exit 1
	OutcomeUsage       = "USAGE_ERROR" // exit 2
	OutcomeUnsupported = "UNSUPPORTED" // exit 3 (Python only): abstained, nothing was proven
	OutcomeInternal    = "INTERNAL_ERROR"
	OutcomeError       = "ERROR" // could not run / timed out / unknown exit code
)

// Cross-check statuses.
const (
	StatusAgreedValid        = "AGREED_VALID"        // both VALID
	StatusAgreedInvalid      = "AGREED_INVALID"      // both INVALID
	StatusPartialUnsupported = "PARTIAL_UNSUPPORTED" // Python abstained (exit 3); Go verdict stands alone
	StatusDisagreement       = "DISAGREEMENT"        // one VALID, one INVALID
	StatusError              = "ERROR"               // a verifier could not deliver a verdict
)

// Kinds of artifact.
const (
	KindDRAT = "dimacs+drat"
	KindCert = "cert"
	KindPkg  = "noether.pkg/v1"
)

// Timeout bounds each verifier process. PythonBin is the interpreter used for the Python verifier.
var (
	Timeout   = 5 * time.Minute
	PythonBin = "python3"
)

// ErrDisagreement is returned (wrapped) when the two verifiers give opposite definitive verdicts.
var ErrDisagreement = errors.New("crosscheck: Go and Python verifiers DISAGREE")

// Verdict is one verifier's independent verdict.
type Verdict struct {
	Verifier  string  `json:"verifier"`
	Method    string  `json:"method"`
	Exit      int     `json:"exit"`
	Outcome   string  `json:"outcome"`
	Output    string  `json:"output,omitempty"`
	ElapsedMs float64 `json:"elapsed_ms"`
}

// Report is the result of cross-checking one artifact.
type Report struct {
	Kind         string  `json:"kind"`
	Artifact     string  `json:"artifact"`
	Go           Verdict `json:"go"`
	Python       Verdict `json:"python"`
	Agreed       bool    `json:"agreed"`
	Disagreement bool    `json:"disagreement"`
	Status       string  `json:"status"`
	Detail       string  `json:"detail,omitempty"`
}

// BothValid reports whether both independent verifiers returned VALID.
func (r Report) BothValid() bool { return r.Agreed && r.Go.Exit == 0 && r.Python.Exit == 0 }

// BothInvalid reports whether both independent verifiers returned INVALID.
func (r Report) BothInvalid() bool { return r.Agreed && r.Go.Exit == 1 && r.Python.Exit == 1 }

// String is a one-line human summary.
func (r Report) String() string {
	return fmt.Sprintf("%s %s: %s (go=%s/%d python=%s/%d)", r.Kind, r.Artifact, r.Status,
		r.Go.Outcome, r.Go.Exit, r.Python.Outcome, r.Python.Exit)
}

func outcomeOf(exit int, python bool) string {
	switch exit {
	case 0:
		return OutcomeValid
	case 1:
		return OutcomeInvalid
	case 2:
		return OutcomeUsage
	case 3:
		if python {
			return OutcomeUnsupported
		}
	case 4:
		if python {
			return OutcomeInternal
		}
	}
	return OutcomeError
}

func run(ctx context.Context, python bool, name, method string, argv ...string) Verdict {
	v := Verdict{Verifier: name, Method: method, Exit: -1, Outcome: OutcomeError}
	cctx, cancel := context.WithTimeout(ctx, Timeout)
	defer cancel()
	cmd := exec.CommandContext(cctx, argv[0], argv[1:]...)
	// Never write __pycache__ (or any bytecode) into the working tree.
	cmd.Env = append(os.Environ(), "PYTHONDONTWRITEBYTECODE=1")
	var buf bytes.Buffer
	cmd.Stdout, cmd.Stderr = &buf, &buf
	t0 := time.Now()
	err := cmd.Run()
	v.ElapsedMs = float64(time.Since(t0).Microseconds()) / 1000
	out := strings.TrimSpace(buf.String())
	if len(out) > 2000 {
		out = out[:2000] + "...(truncated)"
	}
	v.Output = out
	if err == nil {
		v.Exit, v.Outcome = 0, OutcomeValid
		return v
	}
	var ee *exec.ExitError
	if errors.As(err, &ee) && cctx.Err() == nil && ee.ExitCode() >= 0 {
		v.Exit = ee.ExitCode()
		v.Outcome = outcomeOf(v.Exit, python)
		return v
	}
	if cctx.Err() != nil {
		v.Output = strings.TrimSpace("timeout/cancelled: " + cctx.Err().Error() + " " + v.Output)
	} else {
		v.Output = strings.TrimSpace("cannot run: " + err.Error() + " " + v.Output)
	}
	return v
}

func needFile(path, what string) error {
	st, err := os.Stat(path)
	if err != nil {
		return fmt.Errorf("crosscheck: %s: %w", what, err)
	}
	if st.IsDir() {
		return fmt.Errorf("crosscheck: %s %q is a directory", what, path)
	}
	return nil
}

// combine turns the two independent verdicts into a Report (and error, if any).
func combine(kind, artifact string, g, p Verdict) (Report, error) {
	r := Report{Kind: kind, Artifact: artifact, Go: g, Python: p}
	switch {
	case g.Outcome == OutcomeValid && p.Outcome == OutcomeValid:
		r.Agreed, r.Status = true, StatusAgreedValid
		r.Detail = "both verifiers independently returned VALID"
	case g.Outcome == OutcomeInvalid && p.Outcome == OutcomeInvalid:
		r.Agreed, r.Status = true, StatusAgreedInvalid
		r.Detail = "both verifiers independently returned INVALID"
	case g.Outcome == OutcomeValid && p.Outcome == OutcomeInvalid, g.Outcome == OutcomeInvalid && p.Outcome == OutcomeValid:
		r.Disagreement, r.Status = true, StatusDisagreement
		r.Detail = fmt.Sprintf("Go=%s Python=%s", g.Outcome, p.Outcome)
		return r, fmt.Errorf("%w on %s %s: go=%s python=%s", ErrDisagreement, kind, artifact, g.Outcome, p.Outcome)
	case p.Outcome == OutcomeUnsupported && (g.Outcome == OutcomeValid || g.Outcome == OutcomeInvalid):
		r.Status = StatusPartialUnsupported
		r.Detail = "Python abstained (UNSUPPORTED: it does not implement some rule used by this artifact) and did NOT check it; " +
			"only the Go verifier's verdict (" + g.Outcome + ") stands. No agreement is claimed."
	default:
		r.Status = StatusError
		r.Detail = fmt.Sprintf("no usable verdict pair: go=%s(%d) python=%s(%d)", g.Outcome, g.Exit, p.Outcome, p.Exit)
		return r, fmt.Errorf("crosscheck: %s %s: %s", kind, artifact, r.Detail)
	}
	return r, nil
}

// CrossCheckDRAT checks a DIMACS CNF + ASCII DRAT proof with both verifiers.
func CrossCheckDRAT(goVerifyBin, pyVerifyScript, dimacsPath, dratPath string) (Report, error) {
	for _, f := range [][2]string{{goVerifyBin, "Go verifier"}, {pyVerifyScript, "Python verifier"}, {dimacsPath, "DIMACS file"}, {dratPath, "DRAT file"}} {
		if err := needFile(f[0], f[1]); err != nil {
			return Report{Kind: KindDRAT, Artifact: dratPath, Status: StatusError}, err
		}
	}
	ctx := context.Background()
	g := run(ctx, false, "noether-verify", "native --dimacs --drat", goVerifyBin, "--dimacs", dimacsPath, "--drat", dratPath)
	p := run(ctx, true, "noether_verify.py", "native --dimacs --drat", PythonBin, pyVerifyScript, "--dimacs", dimacsPath, "--drat", dratPath)
	return combine(KindDRAT, dimacsPath+" + "+dratPath, g, p)
}

// CrossCheckCert checks a cert/v1 (or cert/v2) JSON certificate with both verifiers.
func CrossCheckCert(goVerifyBin, pyVerifyScript, certPath string) (Report, error) {
	for _, f := range [][2]string{{goVerifyBin, "Go verifier"}, {pyVerifyScript, "Python verifier"}, {certPath, "certificate"}} {
		if err := needFile(f[0], f[1]); err != nil {
			return Report{Kind: KindCert, Artifact: certPath, Status: StatusError}, err
		}
	}
	ctx := context.Background()
	g := run(ctx, false, "noether-verify", "native --cert", goVerifyBin, "--cert", certPath)
	p := run(ctx, true, "noether_verify.py", "native --cert", PythonBin, pyVerifyScript, "--cert", certPath)
	return combine(KindCert, certPath, g, p)
}

type rawPkg struct {
	Schema        string          `json:"schema"`
	Source        string          `json:"source"`
	SourceSHA256  string          `json:"source_sha256"`
	OverallStatus string          `json:"overall_status"`
	Cert          json.RawMessage `json:"cert"`
}

func sha256Hex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

const pkgGoMethod = "structural package checks in crosscheck (schema, source_sha256, status agreement) + noether-verify --cert on the embedded certificate (noether-verify has no --pkg mode)"

// goPkgVerdict is the Go-side verdict for a package: structural checks, then the TCB binary on the cert.
func goPkgVerdict(ctx context.Context, goVerifyBin, pkgPath string) Verdict {
	v := Verdict{Verifier: "noether-verify", Method: pkgGoMethod, Exit: 1, Outcome: OutcomeInvalid}
	b, err := os.ReadFile(pkgPath)
	if err != nil {
		v.Output = "cannot read package: " + err.Error()
		v.Exit, v.Outcome = -1, OutcomeError
		return v
	}
	var p rawPkg
	if err := json.Unmarshal(b, &p); err != nil {
		v.Output = "invalid package JSON: " + err.Error()
		return v
	}
	if p.Schema != "noether.pkg/v1" {
		v.Output = fmt.Sprintf("unsupported package schema %q", p.Schema)
		return v
	}
	if got := sha256Hex([]byte(p.Source)); got != p.SourceSHA256 {
		v.Output = fmt.Sprintf("source SHA-256 mismatch (got %s, want %s)", got, p.SourceSHA256)
		return v
	}
	if len(p.Cert) == 0 || string(bytes.TrimSpace(p.Cert)) == "null" {
		v.Output = "missing embedded certificate"
		return v
	}
	var head struct {
		OverallStatus string `json:"overall_status"`
	}
	if err := json.Unmarshal(p.Cert, &head); err != nil {
		v.Output = "embedded certificate is not a JSON object: " + err.Error()
		return v
	}
	if head.OverallStatus != p.OverallStatus {
		v.Output = fmt.Sprintf("overall_status %q disagrees with embedded cert %q", p.OverallStatus, head.OverallStatus)
		return v
	}
	dir, err := os.MkdirTemp("", "noether-crosscheck-pkg-*")
	if err != nil {
		v.Output, v.Exit, v.Outcome = "temp dir: "+err.Error(), -1, OutcomeError
		return v
	}
	defer os.RemoveAll(dir)
	cp := filepath.Join(dir, "embedded.cert.json")
	if err := os.WriteFile(cp, p.Cert, 0o600); err != nil {
		v.Output, v.Exit, v.Outcome = "temp write: "+err.Error(), -1, OutcomeError
		return v
	}
	cv := run(ctx, false, "noether-verify", pkgGoMethod, goVerifyBin, "--cert", cp)
	return cv
}

// CrossCheckPkg checks a noether.pkg/v1 Proof-Carrying Package with both verifiers. The Python
// verifier uses its native --pkg mode; the Go side is described by Report.Go.Method.
func CrossCheckPkg(goVerifyBin, pyVerifyScript, pkgPath string) (Report, error) {
	for _, f := range [][2]string{{goVerifyBin, "Go verifier"}, {pyVerifyScript, "Python verifier"}, {pkgPath, "package"}} {
		if err := needFile(f[0], f[1]); err != nil {
			return Report{Kind: KindPkg, Artifact: pkgPath, Status: StatusError}, err
		}
	}
	ctx := context.Background()
	g := goPkgVerdict(ctx, goVerifyBin, pkgPath)
	p := run(ctx, true, "noether_verify.py", "native --pkg", PythonBin, pyVerifyScript, "--pkg", pkgPath)
	return combine(KindPkg, pkgPath, g, p)
}
