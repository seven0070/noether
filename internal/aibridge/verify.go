package aibridge

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"reflect"
	"strings"
	"sync"
	"time"

	"noether/internal/diag"
	"noether/internal/eval"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/types"
	"noether/internal/value"
	"noether/internal/vm"
)

const (
	// DefaultMaxSteps caps sandboxed execution steps when unspecified.
	DefaultMaxSteps int64 = 2_000_000
	// DefaultMaxDepth caps sandboxed call recursion depth when unspecified.
	DefaultMaxDepth = 256
	// DefaultMaxMemMB caps sandboxed heap/allocation budget in MiB.
	DefaultMaxMemMB = 256
	// DefaultTimeoutMS caps sandboxed wall-clock timeout in milliseconds.
	DefaultTimeoutMS = 5000
	// MaxRequestBytes caps a single JSON request frame (1 MiB).
	MaxRequestBytes = 1 << 20
	// DefaultMaxStdoutBytes caps captured stdout per verification run (1 MiB).
	DefaultMaxStdoutBytes int64 = 1 << 20
	// MaxJSONDepth caps JSON object/array nesting depth.
	MaxJSONDepth = 128

	// StatusInvalid denotes a malformed, rejected, sandbox-blocked, or failed verification.
	StatusInvalid = "INVALID"
)

// VerifyOptions configures how VerifyRequest and protocol servers execute requests.
type VerifyOptions struct {
	Engine          string   // "vm" (default) or "tree"
	AllowImportDirs []string // empty means DisableFSImport: true
	DefaultLimits   Limits
	MaxStdoutBytes  int64
	UseSubprocess   bool   // when true, isolate execution via RunWorkerSubprocess
	SourceName      string // virtual filename for diagnostics; defaults to "<ai-input>.noe"
}

// NormalizeLimits fills missing or non-positive limits with strict sandbox defaults
// and clamps caller-supplied values so they cannot exceed the effective sandbox ceilings.
func NormalizeLimits(l, defaults Limits) Limits {
	defSteps := defaults.MaxSteps
	if defSteps <= 0 || defSteps > DefaultMaxSteps {
		defSteps = DefaultMaxSteps
	}
	defDepth := defaults.MaxDepth
	if defDepth <= 0 || defDepth > DefaultMaxDepth {
		defDepth = DefaultMaxDepth
	}
	defMem := defaults.MaxMemMB
	if defMem <= 0 || defMem > DefaultMaxMemMB {
		defMem = DefaultMaxMemMB
	}
	defTimeout := defaults.TimeoutMS
	if defTimeout <= 0 || defTimeout > DefaultTimeoutMS {
		defTimeout = DefaultTimeoutMS
	}

	out := l
	if out.MaxSteps <= 0 || out.MaxSteps > defSteps {
		out.MaxSteps = defSteps
	}
	if out.MaxDepth <= 0 || out.MaxDepth > defDepth {
		out.MaxDepth = defDepth
	}
	if out.MaxMemMB <= 0 || out.MaxMemMB > defMem {
		out.MaxMemMB = defMem
	}
	if out.TimeoutMS <= 0 || out.TimeoutMS > defTimeout {
		out.TimeoutMS = defTimeout
	}
	return out
}

func resolveEngine(opts VerifyOptions, req Request) string {
	eng := strings.ToLower(strings.TrimSpace(opts.Engine))
	if eng == "" {
		eng = "vm"
	}
	if eng != "vm" && eng != "tree" {
		return "vm"
	}
	_ = req
	return eng
}

func isValidMode(mode string) bool {
	switch mode {
	case "program", "conjecture", "witness":
		return true
	default:
		return false
	}
}

type boundedBuffer struct {
	mu        sync.Mutex
	buf       bytes.Buffer
	limit     int64
	truncated bool
}

func (b *boundedBuffer) WriteString(s string) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.limit <= 0 {
		b.truncated = true
		return
	}
	rem := b.limit - int64(b.buf.Len())
	if rem <= 0 {
		b.truncated = true
		return
	}
	if int64(len(s)) <= rem {
		b.buf.WriteString(s)
		return
	}
	b.buf.WriteString(s[:rem])
	b.truncated = true
}

func (b *boundedBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	s := b.buf.String()
	if b.truncated {
		const marker = "\n... [stdout truncated]"
		if int64(len(s)+len(marker)) <= b.limit {
			return s + marker
		}
		if b.limit > int64(len(marker)) {
			return s[:int(b.limit)-len(marker)] + marker
		}
		return s
	}
	return s
}

// VerifyRequest parses, typechecks, executes in a hard sandbox, and performs a
// mandatory fresh TCB round-trip verification (MarshalCert -> UnmarshalCert -> kernel.Verify).
func VerifyRequest(req Request, opts VerifyOptions) Response {
	if opts.UseSubprocess {
		resp, err := RunWorkerSubprocess(req, opts)
		if err != nil {
			resp.ID = req.ID
			if resp.Status == "" {
				resp.Status = StatusInvalid
			}
			if len(resp.Diagnostics) == 0 {
				resp.Diagnostics = []diag.Diagnostic{{
					Code:     "E_TIMEOUT",
					Severity: "error",
					Message:  err.Error(),
				}}
			}
			resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		}
		return resp
	}

	start := time.Now()
	engine := resolveEngine(opts, req)
	limits := NormalizeLimits(req.Limits, opts.DefaultLimits)
	maxStdout := opts.MaxStdoutBytes
	if maxStdout <= 0 {
		maxStdout = DefaultMaxStdoutBytes
	}
	srcName := opts.SourceName
	if srcName == "" {
		srcName = "<ai-input>.noe"
	}

	finish := func(resp Response) Response {
		resp.ID = req.ID
		resp.Metrics.WallMS = float64(time.Since(start).Microseconds()) / 1000.0
		if resp.Metrics.Engine == "" {
			resp.Metrics.Engine = engine
		}
		resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		return resp
	}

	mode := req.Mode
	if mode == "" {
		mode = "program"
	}
	if !isValidMode(mode) {
		return finish(Response{
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Span:     diag.Span{File: srcName, Line: 1, Col: 1, EndCol: 1},
				Message:  fmt.Sprintf("unsupported mode %q (expected program, conjecture, or witness)", mode),
			}},
		})
	}

	var suppliedCert *kernel.Cert
	if strings.TrimSpace(req.CertJSON) != "" {
		c, err := verifySuppliedCert(req.CertJSON)
		if err != nil {
			return finish(Response{
				Status:      StatusInvalid,
				CertValid:   false,
				TCBVerified: false,
				Diagnostics: []diag.Diagnostic{toCertDiag(err, srcName)},
			})
		}
		suppliedCert = c
		// Cert-only verification path (e.g. witness mode verifying an existing certificate).
		if strings.TrimSpace(req.Source) == "" {
			return finish(Response{
				Status:      string(c.OverallStatus),
				CertValid:   true,
				CertDigest:  c.KernelDigestSHA256,
				TCBVerified: true,
				Witness:     extractWitness(c.Obligations),
			})
		}
	}

	if strings.TrimSpace(req.Source) == "" {
		return finish(Response{
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Span:     diag.Span{File: srcName, Line: 1, Col: 1, EndCol: 1},
				Message:  "empty source and empty cert_json",
			}},
		})
	}

	sum := sha256.Sum256([]byte(req.Source))
	sourceSHA := hex.EncodeToString(sum[:])

	if suppliedCert != nil && (suppliedCert.SourceSHA256 == "" || suppliedCert.SourceSHA256 != sourceSHA) {
		return finish(Response{
			Status:      StatusInvalid,
			CertValid:   false,
			TCBVerified: false,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_CERT_INVALID",
				Severity: "error",
				Span:     diag.Span{File: srcName, Line: 1, Col: 1, EndCol: 1},
				Message:  fmt.Sprintf("supplied cert_json source_sha256 (%q) does not match source SHA-256 (%s)", suppliedCert.SourceSHA256, sourceSHA),
				Hint:     "regenerate cert_json from this exact source or omit cert_json when verifying new source",
			}},
		})
	}

	loadOpts := loader.LoadOptions{
		DisableFSImport:   len(opts.AllowImportDirs) == 0,
		AllowedImportDirs: opts.AllowImportDirs,
	}
	g, loadBag := loader.LoadFromSource(srcName, req.Source, loadOpts)
	var allDiags []diag.Diagnostic
	if loadBag != nil {
		allDiags = append(allDiags, loadBag.Items...)
	}
	if loadBag != nil && loadBag.HasErrors() {
		return finish(Response{
			Status:      StatusInvalid,
			Diagnostics: allDiags,
		})
	}

	prog, typeBag := types.CheckProgram(g, types.Options{
		Strict:           req.Strict,
		RuntimeContracts: true,
	})
	if typeBag != nil {
		allDiags = append(allDiags, typeBag.Items...)
	}
	if typeBag != nil && typeBag.HasErrors() {
		ce := extractCounterexampleFromDiags(allDiags)
		onlyRefuted := hasOnlyErrorCode(allDiags, "E_VC_REFUTED")
		onlyUnproved := hasOnlyErrorCode(allDiags, "E_VC_UNPROVED")
		resp := Response{
			Status:         StatusInvalid,
			Counterexample: ce,
			Diagnostics:    allDiags,
		}
		if prog != nil && len(prog.Obligations) > 0 {
			if c, err := roundTripVerifyTCB(sourceSHA, prog.Obligations); err == nil {
				resp.CertValid = true
				resp.CertDigest = c.KernelDigestSHA256
				resp.TCBVerified = true
				resp.Witness = extractWitness(c.Obligations)
			} else if !onlyRefuted && !onlyUnproved {
				resp.Diagnostics = append(resp.Diagnostics, toCertDiag(err, srcName))
			}
		}
		if onlyRefuted {
			resp.Status = string(kernel.StatusRefuted)
		} else if mode == "conjecture" && onlyUnproved {
			resp.Status = string(kernel.StatusUnknown)
		}
		return finish(resp)
	}

	timeoutMS := limits.TimeoutMS
	if timeoutMS <= 0 || timeoutMS > DefaultTimeoutMS {
		timeoutMS = DefaultTimeoutMS
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Duration(timeoutMS)*time.Millisecond)
	defer cancel()

	const maxMemMBCap = math.MaxInt64 / (1024 * 1024)
	memMB := limits.MaxMemMB
	if memMB <= 0 || memMB > DefaultMaxMemMB || int64(memMB) > maxMemMBCap {
		memMB = DefaultMaxMemMB
	}
	maxAllocBytes := int64(memMB) * 1024 * 1024
	outBuf := &boundedBuffer{limit: maxStdout}
	stdoutFn := func(s string) {
		outBuf.WriteString(s)
	}

	var (
		runObs   []kernel.Obligation
		runSteps int64
		runErr   error
	)

	if engine == "tree" {
		res, err := eval.Run(prog, eval.Options{
			MaxSteps:         limits.MaxSteps,
			MaxDepth:         limits.MaxDepth,
			MaxAllocBytes:    maxAllocBytes,
			MaxStdoutBytes:   maxStdout,
			RuntimeContracts: true,
			Sandbox:          true,
			Ctx:              ctx,
			Stdout:           stdoutFn,
		})
		if res != nil {
			runObs = res.Obligations
			if res.Meter != nil {
				runSteps = res.Meter.Steps
			}
		}
		runErr = err
	} else {
		evalOpts := eval.Options{
			MaxSteps:         limits.MaxSteps,
			MaxDepth:         limits.MaxDepth,
			MaxAllocBytes:    maxAllocBytes,
			MaxStdoutBytes:   maxStdout,
			RuntimeContracts: true,
			Sandbox:          true,
			Ctx:              ctx,
			Stdout:           stdoutFn,
		}
		domCall, domNode, domArith := eval.NewVMDomainBridge(evalOpts)
		res, err := vm.Run(prog, vm.Options{
			MaxSteps:         limits.MaxSteps,
			MaxDepth:         limits.MaxDepth,
			MaxAllocBytes:    maxAllocBytes,
			RuntimeContracts: true,
			Sandbox:          true,
			Ctx:              ctx,
			Stdout:           stdoutFn,
			DomainCall:       domCall,
			DomainNode:       domNode,
			DomainArith:      domArith,
		})
		if res != nil {
			runObs = res.Obligations
			if res.Meter != nil {
				runSteps = res.Meter.Steps
			}
		}
		runErr = err
	}

	resp := Response{
		StdoutExcerpt: outBuf.String(),
		Diagnostics:   allDiags,
		Metrics: Metrics{
			Steps:  runSteps,
			Engine: engine,
		},
	}

	if runErr != nil {
		d := runtimeErrToDiag(runErr, ctx, srcName)
		resp.Diagnostics = append(resp.Diagnostics, d)
		resp.Counterexample = d.Counterexample
		resp.Status = StatusInvalid

		if d.Code == "E_VC_REFUTED" {
			resp.Status = string(kernel.StatusRefuted)
			if len(runObs) > 0 {
				if c, err := roundTripVerifyTCB(sourceSHA, runObs); err == nil {
					resp.CertValid = true
					resp.CertDigest = c.KernelDigestSHA256
					resp.TCBVerified = true
					resp.Witness = extractWitness(c.Obligations)
					if len(resp.Counterexample) == 0 {
						resp.Counterexample = extractCounterexampleFromObls(c.Obligations)
					}
				}
			}
		} else if mode == "conjecture" && d.Code == "E_VC_UNPROVED" {
			resp.Status = string(kernel.StatusUnknown)
		}
		return finish(resp)
	}

	// Mandatory TCB Round-Trip: serialize -> fresh UnmarshalCert -> kernel.Verify.
	var verifiedCert *kernel.Cert
	if len(runObs) > 0 {
		c, err := roundTripVerifyTCB(sourceSHA, runObs)
		if err != nil {
			resp.Status = StatusInvalid
			resp.CertValid = false
			resp.TCBVerified = false
			resp.Diagnostics = append(resp.Diagnostics, toCertDiag(err, srcName))
			return finish(resp)
		}
		verifiedCert = c
		resp.CertValid = true
		resp.CertDigest = c.KernelDigestSHA256
		resp.TCBVerified = true
		resp.Status = string(c.OverallStatus)
		resp.Witness = extractWitness(c.Obligations)
		resp.Counterexample = extractCounterexampleFromObls(c.Obligations)
	} else if suppliedCert != nil {
		resp.CertValid = true
		resp.CertDigest = suppliedCert.KernelDigestSHA256
		resp.TCBVerified = true
		resp.Status = string(suppliedCert.OverallStatus)
		resp.Witness = extractWitness(suppliedCert.Obligations)
	} else {
		// No obligations emitted: round-trip an empty honest UNKNOWN certificate through TCB.
		c, err := roundTripVerifyTCB(sourceSHA, nil)
		if err != nil {
			resp.Status = StatusInvalid
			resp.CertValid = false
			resp.TCBVerified = false
			resp.Diagnostics = append(resp.Diagnostics, toCertDiag(err, srcName))
			return finish(resp)
		}
		verifiedCert = c
		resp.CertValid = true
		resp.CertDigest = c.KernelDigestSHA256
		resp.TCBVerified = true
		resp.Status = string(c.OverallStatus)
	}

	if suppliedCert != nil && verifiedCert != nil && suppliedCert.KernelDigestSHA256 != "" && len(runObs) > 0 {
		// When both source and cert_json were provided, keep TCBVerified true only if both verified (already guaranteed).
		if resp.Status == "" {
			resp.Status = string(kernel.StatusUnknown)
		}
	}

	// Ensure unused value import stays meaningful only when needed.
	_ = value.Unit
	return finish(resp)
}

func roundTripVerifyTCB(sourceSHA string, obs []kernel.Obligation) (*kernel.Cert, error) {
	if obs == nil {
		obs = []kernel.Obligation{}
	}
	cert := eval.FinalizeAutoCert(sourceSHA, obs)
	raw, err := kernel.MarshalCert(cert)
	if err != nil {
		return nil, fmt.Errorf("E_CERT_INVALID: marshal emitted cert: %w", err)
	}
	fresh, err := kernel.UnmarshalCert(raw)
	if err != nil {
		return nil, fmt.Errorf("E_CERT_INVALID: unmarshal emitted cert: %w", err)
	}
	if err := kernel.Verify(fresh); err != nil {
		return nil, err
	}
	if fresh.KernelDigestSHA256 != cert.KernelDigestSHA256 {
		return nil, fmt.Errorf("E_CERT_TAMPERED: digest mismatch across TCB round-trip (%s != %s)", fresh.KernelDigestSHA256, cert.KernelDigestSHA256)
	}
	return fresh, nil
}

func verifySuppliedCert(certJSON string) (*kernel.Cert, error) {
	c, err := kernel.UnmarshalCert([]byte(certJSON))
	if err != nil {
		return nil, err
	}
	if err := kernel.Verify(c); err != nil {
		return nil, err
	}
	return c, nil
}

func toCertDiag(err error, srcName string) diag.Diagnostic {
	var re *diag.RuntimeError
	if errors.As(err, &re) {
		return re.Diag
	}
	code := "E_CERT_INVALID"
	msg := err.Error()
	for _, c := range []string{"E_CERT_TAMPERED", "E_CERT_PROMOTION_FORBIDDEN", "E_CERT_UNKNOWN_RULE", "E_CERT_INVALID"} {
		if strings.Contains(msg, c) {
			code = c
			break
		}
	}
	return diag.Diagnostic{
		Code:     code,
		Severity: "error",
		Span:     diag.Span{File: srcName, Line: 1, Col: 1, EndCol: 1},
		Message:  msg,
	}
}

func runtimeErrToDiag(err error, ctx context.Context, srcName string) diag.Diagnostic {
	var re *diag.RuntimeError
	if errors.As(err, &re) {
		return re.Diag
	}
	if ctx != nil && errors.Is(ctx.Err(), context.DeadlineExceeded) {
		return diag.Diagnostic{
			Code:     "E_TIMEOUT",
			Severity: "error",
			Span:     diag.Span{File: srcName, Line: 1, Col: 1, EndCol: 1},
			Message:  "sandbox execution timed out",
		}
	}
	msg := err.Error()
	code := "E_RUNTIME_DOMAIN"
	switch {
	case strings.Contains(msg, "E_SANDBOX_DENIED"):
		code = "E_SANDBOX_DENIED"
	case strings.Contains(msg, "E_TIMEOUT"):
		code = "E_TIMEOUT"
	case strings.Contains(msg, "E_STEP_LIMIT"):
		code = "E_STEP_LIMIT"
	case strings.Contains(msg, "E_OOM"):
		code = "E_OOM"
	case strings.Contains(msg, "E_VC_REFUTED"):
		code = "E_VC_REFUTED"
	case strings.Contains(msg, "E_VC_UNPROVED"):
		code = "E_VC_UNPROVED"
	case strings.Contains(msg, "E_PROMO_UNCERTIFIED"):
		code = "E_PROMO_UNCERTIFIED"
	}
	return diag.Diagnostic{
		Code:     code,
		Severity: "error",
		Span:     diag.Span{File: srcName, Line: 1, Col: 1, EndCol: 1},
		Message:  msg,
	}
}

func hasOnlyErrorCode(diags []diag.Diagnostic, target string) bool {
	seen := false
	for _, d := range diags {
		if d.Severity != "error" {
			continue
		}
		if d.Code != target {
			return false
		}
		seen = true
	}
	return seen
}

func extractCounterexampleFromDiags(diags []diag.Diagnostic) map[string]string {
	for _, d := range diags {
		if len(d.Counterexample) > 0 {
			cp := make(map[string]string, len(d.Counterexample))
			for k, v := range d.Counterexample {
				cp[k] = v
			}
			return cp
		}
	}
	return nil
}

func extractCounterexampleFromObls(obs []kernel.Obligation) map[string]string {
	for _, o := range obs {
		if o.Status != kernel.StatusRefuted || len(o.Evidence) == 0 {
			continue
		}
		var m map[string]json.RawMessage
		if err := json.Unmarshal(o.Evidence, &m); err != nil {
			continue
		}
		if raw, ok := m["counterexample"]; ok && len(raw) > 0 {
			var ce map[string]any
			if err := json.Unmarshal(raw, &ce); err == nil && len(ce) > 0 {
				out := make(map[string]string, len(ce))
				for k, v := range ce {
					out[k] = fmt.Sprintf("%v", v)
				}
				return out
			}
		}
		if raw, ok := m["witness"]; ok && len(raw) > 0 {
			var w map[string]any
			if err := json.Unmarshal(raw, &w); err == nil && len(w) > 0 {
				out := make(map[string]string, len(w))
				for k, v := range w {
					out[k] = fmt.Sprintf("%v", v)
				}
				return out
			}
		}
	}
	return nil
}

func extractWitness(obs []kernel.Obligation) string {
	for _, o := range obs {
		if o.Status != kernel.StatusProved && o.Status != kernel.StatusCertified && o.Status != kernel.StatusRefuted {
			continue
		}
		if len(o.Evidence) == 0 {
			continue
		}
		var m map[string]json.RawMessage
		if err := json.Unmarshal(o.Evidence, &m); err != nil {
			continue
		}
		if raw, ok := m["witness"]; ok && len(raw) > 0 && string(raw) != "null" {
			return string(raw)
		}
		if raw, ok := m["model"]; ok && len(raw) > 0 && string(raw) != "null" {
			return string(raw)
		}
	}
	return ""
}

// RepairHints deterministically maps diagnostic codes and epistemic statuses to
// crisp, actionable repair guidance for AI proposers.
func RepairHints(diags []diag.Diagnostic, status string) []string {
	var hints []string
	seen := make(map[string]struct{})
	add := func(h string) {
		if h == "" {
			return
		}
		if _, ok := seen[h]; ok {
			return
		}
		seen[h] = struct{}{}
		hints = append(hints, h)
	}

	for _, d := range diags {
		code := d.Code
		switch {
		case code == "E_DIM_MISMATCH" || code == "E_DIM_NOT_DIMENSIONLESS" || code == "E_DIM_UNKNOWN_UNIT" || code == "E_DIM_NONCONST_EXP":
			add("Match SI physical dimensions on both sides of the operator (e.g., convert or multiply by compatible units such as [m], [s], [kg], [m/s]); transcendental and exponent arguments must be dimensionless.")
		case code == "E_VC_REFUTED":
			if len(d.Counterexample) > 0 {
				add("Conjecture is false under the reported counterexample; strengthen preconditions, add missing terms, or invert the claim.")
			} else {
				add("Verification condition was refuted; fix the violated assertion, division-by-zero, bounds check, or algebraic identity.")
			}
		case code == "E_VC_UNPROVED":
			add("Add a stronger tactic (`by poly`, `by lin_arith`, `by interval`, `by smt`), simplify the goal, supply explicit hypotheses, or provide an inductive/SOS witness.")
		case code == "E_PROMO_UNCERTIFIED":
			add("Do not promote float64/BOUNDED/CHECKED results to exact PROVED/CERTIFIED types; use exact Int/Rat, interval arithmetic, or a kernel-verifiable proof rule.")
		case code == "E_SANDBOX_DENIED":
			add("Remove forbidden filesystem or side-effecting operations (plot_svg, unapproved FS imports); keep AI verification pure and self-contained.")
		case code == "E_STEP_LIMIT":
			add("Reduce loop iterations, recursion depth, or search space so execution completes within max_steps.")
		case code == "E_OOM":
			add("Reduce tensor/matrix dimensions, list sizes, or big.Int bit-widths to stay within max_mem_mb.")
		case code == "E_TIMEOUT":
			add("Simplify the query, break large SAT/SMT/symbolic problems into smaller lemmas, or supply a smaller input bound to finish within timeout_ms.")
		case strings.HasPrefix(code, "E_CERT_"):
			add("Never edit or forge certificate JSON; regenerate the certificate cleanly via Noether and ensure schema matches cert/v1 or cert/v2.")
		case strings.HasPrefix(code, "E_PARSE_") || strings.HasPrefix(code, "E_LEX_"):
			add("Fix syntax errors to match Noether grammar (balanced delimiters, valid keywords/literals, complete expressions).")
		case strings.HasPrefix(code, "E_TYPE_") || code == "E_ARITY" || code == "E_UNDEFINED":
			add("Fix type annotations, function arity, or undefined identifiers to satisfy static type checking.")
		case code == "E_INVALID_REQUEST":
			add("Send a single valid JSON Request object (<=1 MiB, depth <=128, no duplicate keys, no trailing tokens) with mode in {program, conjecture, witness}.")
		}
	}

	if len(hints) == 0 {
		switch status {
		case string(kernel.StatusRefuted):
			add("Claim was refuted with evidence; inspect counterexample/witness and revise the conjecture.")
		case string(kernel.StatusBounded):
			add("Result is only BOUNDED over a finite range; do not treat it as an unbounded universal theorem.")
		case string(kernel.StatusUnknown):
			add("No decisive proof or refutation was reached; add a theorem/proof rule (`by poly`, `verify_sos`, `solve_cnf`, `buckingham_pi`) or narrow the conjecture.")
		}
	}
	return hints
}

// DecodeStrictRequest strictly decodes a single Request JSON object, enforcing:
//   - size <= MaxRequestBytes (1 MiB)
//   - valid single JSON object (no trailing tokens/garbage)
//   - no duplicate object keys (case-insensitive)
//   - exact known field names (no unknown or wrong-case keys)
//   - nesting depth <= MaxJSONDepth (128)
func DecodeStrictRequest(data []byte) (Request, error) {
	var req Request
	if len(data) > MaxRequestBytes {
		return req, fmt.Errorf("request frame exceeds maximum size of %d bytes", MaxRequestBytes)
	}
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 {
		return req, errors.New("empty request JSON")
	}
	if trimmed[0] != '{' {
		return req, errors.New("request JSON must be an object")
	}
	if err := decodeStrictObject(trimmed, &req); err != nil {
		return req, err
	}
	return req, nil
}

func decodeStrictObject(data []byte, dst any) error {
	if err := checkStrictJSON(data, true); err != nil {
		return err
	}
	if err := checkExactJSONKeys(data, reflect.TypeOf(dst)); err != nil {
		return err
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	if tok, err := dec.Token(); err != io.EOF {
		if err != nil {
			return fmt.Errorf("trailing garbage after JSON value: %v", err)
		}
		return fmt.Errorf("trailing JSON token %v after value", tok)
	}
	return nil
}

func checkStrictJSON(data []byte, caseInsensitive bool) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	if err := scanStrictValue(dec, 0, caseInsensitive); err != nil {
		return err
	}
	if tok, err := dec.Token(); err != io.EOF {
		if err != nil {
			return fmt.Errorf("trailing garbage after JSON value: %v", err)
		}
		return fmt.Errorf("trailing JSON token %v after value", tok)
	}
	return nil
}

func scanStrictValue(dec *json.Decoder, depth int, caseInsensitive bool) error {
	if depth > MaxJSONDepth {
		return fmt.Errorf("JSON nesting depth exceeds limit %d", MaxJSONDepth)
	}
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		seen := make(map[string]struct{})
		for dec.More() {
			ktok, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := ktok.(string)
			if !ok {
				return fmt.Errorf("expected JSON object key string, got %T", ktok)
			}
			norm := key
			if caseInsensitive {
				norm = strings.ToLower(key)
			}
			if _, dup := seen[norm]; dup {
				return fmt.Errorf("duplicate JSON object key %q", key)
			}
			seen[norm] = struct{}{}
			if err := scanStrictValue(dec, depth+1, caseInsensitive); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim('}') {
			return fmt.Errorf("expected '}', got %v", end)
		}
		return nil
	case '[':
		for dec.More() {
			if err := scanStrictValue(dec, depth+1, caseInsensitive); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim(']') {
			return fmt.Errorf("expected ']', got %v", end)
		}
		return nil
	default:
		return fmt.Errorf("unexpected JSON delimiter %q", delim)
	}
}

var jsonRawMessageType = reflect.TypeOf(json.RawMessage(nil))

func structJSONFields(t reflect.Type) map[string]reflect.Type {
	fields := make(map[string]reflect.Type)
	var collect func(reflect.Type)
	collect = func(st reflect.Type) {
		for i := 0; i < st.NumField(); i++ {
			f := st.Field(i)
			if !f.IsExported() {
				continue
			}
			tag := f.Tag.Get("json")
			if tag == "-" {
				continue
			}
			name := tag
			if idx := strings.IndexByte(name, ','); idx >= 0 {
				name = name[:idx]
			}
			if f.Anonymous && name == "" {
				ft := f.Type
				for ft.Kind() == reflect.Ptr {
					ft = ft.Elem()
				}
				if ft.Kind() == reflect.Struct {
					collect(ft)
					continue
				}
			}
			if name == "" {
				name = f.Name
			}
			fields[name] = f.Type
		}
	}
	collect(t)
	return fields
}

func checkExactJSONKeys(data []byte, t reflect.Type) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	return scanExactKeys(dec, t, 0)
}

func scanExactKeys(dec *json.Decoder, t reflect.Type, depth int) error {
	if depth > MaxJSONDepth {
		return fmt.Errorf("JSON nesting depth exceeds limit %d", MaxJSONDepth)
	}
	for t != nil && t.Kind() == reflect.Ptr {
		t = t.Elem()
	}
	if t == nil || t == jsonRawMessageType || t.Kind() == reflect.Interface {
		return scanStrictValue(dec, depth, true)
	}
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	if tok == nil {
		return nil
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		switch t.Kind() {
		case reflect.Struct:
			allowed := structJSONFields(t)
			for dec.More() {
				ktok, err := dec.Token()
				if err != nil {
					return err
				}
				key, ok := ktok.(string)
				if !ok {
					return fmt.Errorf("expected JSON object key string, got %T", ktok)
				}
				ft, exists := allowed[key]
				if !exists {
					return fmt.Errorf("unknown or wrong-case JSON field %q", key)
				}
				if err := scanExactKeys(dec, ft, depth+1); err != nil {
					return err
				}
			}
		case reflect.Map:
			vt := t.Elem()
			for dec.More() {
				if _, err := dec.Token(); err != nil {
					return err
				}
				if err := scanExactKeys(dec, vt, depth+1); err != nil {
					return err
				}
			}
		default:
			for dec.More() {
				if _, err := dec.Token(); err != nil {
					return err
				}
				if err := scanStrictValue(dec, depth+1, true); err != nil {
					return err
				}
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim('}') {
			return fmt.Errorf("expected '}', got %v", end)
		}
		return nil
	case '[':
		if t.Kind() == reflect.Slice || t.Kind() == reflect.Array {
			et := t.Elem()
			for dec.More() {
				if err := scanExactKeys(dec, et, depth+1); err != nil {
					return err
				}
			}
		} else {
			for dec.More() {
				if err := scanStrictValue(dec, depth+1, true); err != nil {
					return err
				}
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim(']') {
			return fmt.Errorf("expected ']', got %v", end)
		}
		return nil
	default:
		return fmt.Errorf("unexpected JSON delimiter %q", delim)
	}
}

var errLineTooLong = errors.New("frame exceeds maximum size")

// readBoundedLine reads one newline-terminated line up to maxBytes, discarding
// any remainder of an oversized line before returning errLineTooLong.
func readBoundedLine(r *bufio.Reader, maxBytes int) ([]byte, bool, error) {
	var line []byte
	tooLong := false
	for {
		frag, err := r.ReadSlice('\n')
		if errors.Is(err, bufio.ErrBufferFull) {
			if len(line)+len(frag) > maxBytes {
				tooLong = true
			} else if !tooLong {
				line = append(line, frag...)
			}
			continue
		}
		if err != nil && !errors.Is(err, io.EOF) {
			return nil, false, err
		}
		if len(line)+len(frag) > maxBytes {
			tooLong = true
		} else if !tooLong {
			line = append(line, frag...)
		}
		eof := errors.Is(err, io.EOF)
		if tooLong {
			return nil, eof, errLineTooLong
		}
		return line, eof, nil
	}
}

func writeJSONLine(out io.Writer, v any) error {
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	if err := enc.Encode(v); err != nil {
		return err
	}
	_, err := out.Write(buf.Bytes())
	return err
}

// ServeNDJSON reads newline-delimited strict JSON Requests from in and writes
// one JSON Response line per non-empty input line to out.
func ServeNDJSON(in io.Reader, out io.Writer, opts VerifyOptions) error {
	br := bufio.NewReaderSize(in, 64*1024)
	for {
		line, eof, err := readBoundedLine(br, MaxRequestBytes)
		if err != nil {
			if errors.Is(err, errLineTooLong) {
				resp := Response{
					Status: StatusInvalid,
					Diagnostics: []diag.Diagnostic{{
						Code:     "E_INVALID_REQUEST",
						Severity: "error",
						Message:  fmt.Sprintf("request frame exceeds maximum size of %d bytes", MaxRequestBytes),
					}},
					Metrics: Metrics{Engine: resolveEngine(opts, Request{})},
				}
				resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
				if werr := writeJSONLine(out, resp); werr != nil {
					return werr
				}
				if eof {
					return nil
				}
				continue
			}
			return err
		}
		trimmed := bytes.TrimSpace(line)
		if len(trimmed) == 0 {
			if eof {
				return nil
			}
			continue
		}
		req, derr := DecodeStrictRequest(trimmed)
		var resp Response
		if derr != nil {
			resp = Response{
				Status: StatusInvalid,
				Diagnostics: []diag.Diagnostic{{
					Code:     "E_INVALID_REQUEST",
					Severity: "error",
					Message:  derr.Error(),
				}},
				Metrics: Metrics{Engine: resolveEngine(opts, Request{})},
			}
			resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		} else {
			resp = VerifyRequest(req, opts)
		}
		if werr := writeJSONLine(out, resp); werr != nil {
			return werr
		}
		if eof {
			return nil
		}
	}
}

type rpcRequest struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id,omitempty"`
	Method  string          `json:"method"`
	Params  json.RawMessage `json:"params,omitempty"`
}

type rpcError struct {
	Code    int    `json:"code"`
	Message string `json:"message"`
}

type rpcResponse struct {
	JSONRPC string          `json:"jsonrpc"`
	ID      json.RawMessage `json:"id"`
	Result  any             `json:"result,omitempty"`
	Error   *rpcError       `json:"error,omitempty"`
}

func isValidRPCID(raw json.RawMessage) bool {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 {
		return true
	}
	if bytes.Equal(trimmed, []byte("null")) {
		return true
	}
	switch trimmed[0] {
	case '"':
		var s string
		return json.Unmarshal(trimmed, &s) == nil
	case '-', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9':
		var n json.Number
		dec := json.NewDecoder(bytes.NewReader(trimmed))
		dec.UseNumber()
		if err := dec.Decode(&n); err != nil {
			return false
		}
		if _, err := dec.Token(); err != io.EOF {
			return false
		}
		return true
	default:
		return false
	}
}

// ServeRPC serves newline-delimited JSON-RPC 2.0 requests supporting methods:
// "verify", "ping", and "capabilities".
func ServeRPC(in io.Reader, out io.Writer, opts VerifyOptions) error {
	br := bufio.NewReaderSize(in, 64*1024)
	engine := resolveEngine(opts, Request{})
	for {
		line, eof, err := readBoundedLine(br, MaxRequestBytes)
		if err != nil {
			if errors.Is(err, errLineTooLong) {
				if werr := writeJSONLine(out, rpcResponse{
					JSONRPC: "2.0",
					ID:      json.RawMessage("null"),
					Error:   &rpcError{Code: -32600, Message: fmt.Sprintf("request frame exceeds maximum size of %d bytes", MaxRequestBytes)},
				}); werr != nil {
					return werr
				}
				if eof {
					return nil
				}
				continue
			}
			return err
		}
		trimmed := bytes.TrimSpace(line)
		if len(trimmed) == 0 {
			if eof {
				return nil
			}
			continue
		}

		var rreq rpcRequest
		if derr := decodeStrictObject(trimmed, &rreq); derr != nil {
			if werr := writeJSONLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      json.RawMessage("null"),
				Error:   &rpcError{Code: -32700, Message: fmt.Sprintf("parse error: %v", derr)},
			}); werr != nil {
				return werr
			}
			if eof {
				return nil
			}
			continue
		}
		rawID := bytes.TrimSpace(rreq.ID)
		id := json.RawMessage("null")
		if len(rawID) > 0 {
			if !isValidRPCID(rawID) {
				if werr := writeJSONLine(out, rpcResponse{
					JSONRPC: "2.0",
					ID:      json.RawMessage("null"),
					Error:   &rpcError{Code: -32600, Message: "invalid JSON-RPC 2.0 id (must be string, number, or null)"},
				}); werr != nil {
					return werr
				}
				if eof {
					return nil
				}
				continue
			}
			id = rawID
		}
		if rreq.JSONRPC != "2.0" || rreq.Method == "" {
			if werr := writeJSONLine(out, rpcResponse{
				JSONRPC: "2.0",
				ID:      id,
				Error:   &rpcError{Code: -32600, Message: "invalid JSON-RPC 2.0 request"},
			}); werr != nil {
				return werr
			}
			if eof {
				return nil
			}
			continue
		}

		var rresp rpcResponse
		rresp.JSONRPC = "2.0"
		rresp.ID = id
		switch rreq.Method {
		case "ping":
			rresp.Result = map[string]any{"ok": true, "engine": engine}
		case "capabilities":
			rresp.Result = map[string]any{
				"protocol": "json-rpc-2.0",
				"modes":    []string{"program", "conjecture", "witness"},
				"engines":  []string{"vm", "tree"},
				"engine":   engine,
				"sandbox":  true,
				"limits": Limits{
					MaxSteps:  DefaultMaxSteps,
					MaxDepth:  DefaultMaxDepth,
					MaxMemMB:  DefaultMaxMemMB,
					TimeoutMS: DefaultTimeoutMS,
				},
				"max_request_bytes": MaxRequestBytes,
			}
		case "verify":
			req, perr := DecodeStrictRequest(rreq.Params)
			if perr != nil {
				rresp.Error = &rpcError{Code: -32602, Message: fmt.Sprintf("invalid params: %v", perr)}
			} else {
				rresp.Result = VerifyRequest(req, opts)
			}
		default:
			rresp.Error = &rpcError{Code: -32601, Message: fmt.Sprintf("method not found: %q", rreq.Method)}
		}
		if werr := writeJSONLine(out, rresp); werr != nil {
			return werr
		}
		if eof {
			return nil
		}
	}
}
