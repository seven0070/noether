package aibridge

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"os/exec"
	"runtime/debug"
	"strings"
	"syscall"
	"time"

	"noether/internal/diag"
)

const maxWorkerOutputBytes = 4 << 20 // 4 MiB hard cap on worker stdout/stderr capture

type limitedWriter struct {
	buf   bytes.Buffer
	limit int
}

func (w *limitedWriter) Write(p []byte) (int, error) {
	rem := w.limit - w.buf.Len()
	if rem <= 0 {
		return len(p), nil
	}
	if len(p) > rem {
		w.buf.Write(p[:rem])
		return len(p), nil
	}
	w.buf.Write(p)
	return len(p), nil
}

// RunWorkerSubprocess isolates req inside a fresh child process running
// `os.Executable() verify-ai --worker` under context deadline and OS limits.
func RunWorkerSubprocess(req Request, opts VerifyOptions) (Response, error) {
	start := time.Now()
	limits := NormalizeLimits(req.Limits, opts.DefaultLimits)
	engine := resolveEngine(opts, req)

	exe, err := os.Executable()
	if err != nil {
		return Response{
			ID:     req.ID,
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_SANDBOX_DENIED",
				Severity: "error",
				Message:  fmt.Sprintf("cannot resolve executable for sandbox worker: %v", err),
			}},
			Metrics: Metrics{Engine: engine},
		}, err
	}

	args := []string{"verify-ai", "--worker", "--engine=" + engine}
	if len(opts.AllowImportDirs) > 0 {
		args = append(args, "--allow-import="+strings.Join(opts.AllowImportDirs, ","))
	}

	// Give the child process a modest grace buffer above TimeoutMS so its internal
	// context cancellation can emit a structured E_TIMEOUT JSON response before SIGKILL.
	parentTimeout := time.Duration(limits.TimeoutMS)*time.Millisecond + 1500*time.Millisecond
	ctx, cancel := context.WithTimeout(context.Background(), parentTimeout)
	defer cancel()

	payload, err := json.Marshal(req)
	if err != nil {
		return Response{ID: req.ID, Status: StatusInvalid}, err
	}
	if len(payload) > MaxRequestBytes {
		err := fmt.Errorf("request frame exceeds maximum size of %d bytes", MaxRequestBytes)
		resp := Response{
			ID:     req.ID,
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Message:  err.Error(),
			}},
			Metrics: Metrics{Engine: engine},
		}
		resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		return resp, err
	}

	cmd := exec.CommandContext(ctx, exe, args...)
	cmd.Stdin = bytes.NewReader(payload)
	var stdout, stderr limitedWriter
	stdout.limit = maxWorkerOutputBytes
	stderr.limit = 64 << 10
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr

	runErr := cmd.Run()
	elapsedMS := float64(time.Since(start).Microseconds()) / 1000.0

	if stdout.buf.Len() > 0 {
		var resp Response
		if jerr := json.Unmarshal(bytes.TrimSpace(stdout.buf.Bytes()), &resp); jerr == nil {
			if resp.ID == "" {
				resp.ID = req.ID
			}
			if resp.Metrics.WallMS == 0 {
				resp.Metrics.WallMS = elapsedMS
			}
			if resp.Metrics.Engine == "" {
				resp.Metrics.Engine = engine
			}
			if len(resp.RepairHints) == 0 {
				resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
			}
			return resp, nil
		}
	}

	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		resp := Response{
			ID:     req.ID,
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_TIMEOUT",
				Severity: "error",
				Message:  fmt.Sprintf("sandbox worker killed after timeout (%d ms)", limits.TimeoutMS),
			}},
			Metrics: Metrics{WallMS: elapsedMS, Engine: engine},
		}
		resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		return resp, ctx.Err()
	}

	msg := "sandbox worker failed without structured response"
	code := "E_RUNTIME_DOMAIN"
	if runErr != nil {
		msg = fmt.Sprintf("%s: %v", msg, runErr)
		var exitErr *exec.ExitError
		if errors.As(runErr, &exitErr) {
			if status, ok := exitErr.Sys().(syscall.WaitStatus); ok && status.Signaled() {
				sig := status.Signal()
				switch sig {
				case syscall.SIGKILL:
					code = "E_OOM"
					msg = "sandbox worker terminated by SIGKILL (memory or CPU limit exceeded)"
				case syscall.SIGXCPU:
					code = "E_TIMEOUT"
					msg = "sandbox worker terminated by SIGXCPU (CPU limit exceeded)"
				}
			}
		}
	}
	if s := strings.TrimSpace(stderr.buf.String()); s != "" {
		msg += " (" + s + ")"
	}
	resp := Response{
		ID:     req.ID,
		Status: StatusInvalid,
		Diagnostics: []diag.Diagnostic{{
			Code:     code,
			Severity: "error",
			Message:  msg,
		}},
		Metrics: Metrics{WallMS: elapsedMS, Engine: engine},
	}
	resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
	return resp, runErr
}

// RunWorkerMain is the entry point for `noether verify-ai --worker`.
// It reads exactly one strict JSON Request (<= MaxRequestBytes), configures
// OS/runtime resource bounds, executes sandboxed verification, and writes one
// JSON Response.
func RunWorkerMain(in io.Reader, out io.Writer, opts VerifyOptions) int {
	opts.UseSubprocess = false

	limited := io.LimitReader(in, MaxRequestBytes+1)
	data, err := io.ReadAll(limited)
	if err != nil {
		resp := Response{
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Message:  fmt.Sprintf("failed reading worker request: %v", err),
			}},
		}
		resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		_ = writeJSONLine(out, resp)
		return 1
	}

	req, err := DecodeStrictRequest(data)
	if err != nil {
		resp := Response{
			Status: StatusInvalid,
			Diagnostics: []diag.Diagnostic{{
				Code:     "E_INVALID_REQUEST",
				Severity: "error",
				Message:  err.Error(),
			}},
		}
		resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
		_ = writeJSONLine(out, resp)
		return 1
	}

	limits := NormalizeLimits(req.Limits, opts.DefaultLimits)
	applyWorkerLimits(limits)

	resp := VerifyRequest(req, opts)
	if werr := writeJSONLine(out, resp); werr != nil {
		return 1
	}
	return 0
}

func applyWorkerLimits(limits Limits) {
	if limits.MaxMemMB > 0 {
		memMB := limits.MaxMemMB
		const maxMemMBCap = math.MaxInt64 / (1024 * 1024)
		if memMB > DefaultMaxMemMB || int64(memMB) > maxMemMBCap {
			memMB = DefaultMaxMemMB
		}
		memBytes := int64(memMB) * 1024 * 1024
		debug.SetMemoryLimit(memBytes)
	}
	if limits.TimeoutMS > 0 {
		timeoutMS := limits.TimeoutMS
		if timeoutMS > DefaultTimeoutMS {
			timeoutMS = DefaultTimeoutMS
		}
		cpuSec := uint64(timeoutMS / 1000)
		if timeoutMS%1000 != 0 {
			cpuSec++
		}
		if cpuSec < 1 {
			cpuSec = 1
		}
		// Give a small cushion above wall-clock timeout so Go context cancellation
		// fires first with a structured E_TIMEOUT response.
		cpuSec += 2
		rlim := syscall.Rlimit{Cur: cpuSec, Max: cpuSec}
		_ = syscall.Setrlimit(syscall.RLIMIT_CPU, &rlim)
	}
}
