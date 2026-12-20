package tests

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/aibridge"
	"noether/internal/diag"
)

func rtV3Bins(t *testing.T) (string, string, string) {
	t.Helper()
	root := v3RepoRoot(t)
	noetherBin := filepath.Join(root, "bin", "noether")
	verifyBin := filepath.Join(root, "bin", "noether-verify")
	if _, err := os.Stat(noetherBin); err != nil {
		t.Fatalf("missing %s: %v", noetherBin, err)
	}
	if _, err := os.Stat(verifyBin); err != nil {
		t.Fatalf("missing %s: %v", verifyBin, err)
	}
	return root, noetherBin, verifyBin
}

type rtV3RunResult struct {
	stdout   string
	stderr   string
	exitCode int
	pid      int
	timedOut bool
	elapsed  time.Duration
}

func rtV3Exec(t *testing.T, bin string, timeout time.Duration, stdin string, args ...string) rtV3RunResult {
	t.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()
	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Stdin = strings.NewReader(stdin)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	start := time.Now()
	err := cmd.Run()
	elapsed := time.Since(start)
	res := rtV3RunResult{
		stdout:  stdout.String(),
		stderr:  stderr.String(),
		elapsed: elapsed,
	}
	if cmd.Process != nil {
		res.pid = cmd.Process.Pid
	}
	if err == nil {
		return res
	}
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		res.timedOut = true
		res.exitCode = -1
		return res
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		res.exitCode = exitErr.ExitCode()
		return res
	}
	res.exitCode = -2
	res.stderr += "\nexec error: " + err.Error()
	return res
}

func rtV3HasDiag(diags []diag.Diagnostic, code string) bool {
	for _, d := range diags {
		if d.Code == code {
			return true
		}
	}
	return false
}

func rtV3MarshalReq(t *testing.T, req aibridge.Request) string {
	t.Helper()
	b, err := json.Marshal(req)
	if err != nil {
		t.Fatalf("marshal request: %v", err)
	}
	return string(b)
}

func rtV3DecodeResp(t *testing.T, label string, res rtV3RunResult) aibridge.Response {
	t.Helper()
	if res.timedOut {
		t.Fatalf("[%s] timed out after %v (stderr=%s)", label, res.elapsed, res.stderr)
	}
	if res.exitCode != 0 {
		t.Fatalf("[%s] exit=%d (expected 0) stdout=%q stderr=%q", label, res.exitCode, res.stdout, res.stderr)
	}
	var resp aibridge.Response
	if err := json.Unmarshal(bytes.TrimSpace([]byte(res.stdout)), &resp); err != nil {
		t.Fatalf("[%s] invalid JSON response: %v\nstdout=%q\nstderr=%q", label, err, res.stdout, res.stderr)
	}
	return resp
}

func TestRedTeamV3AISandboxEscapes(t *testing.T) {
	_, noetherBin, _ := rtV3Bins(t)
	td := t.TempDir()

	// 1. plot_svg write attempts across path variants, indirect alias, and par_map.
	absTarget := filepath.Join(td, "abs_escape.svg")
	relTarget := filepath.Join(td, "rel_escape.svg")
	traversalTarget := filepath.Join(td, "sub", "..", "trav_escape.svg")
	symTarget := filepath.Join(td, "sym_real_target.svg")
	symLink := filepath.Join(td, "sym_link.svg")
	if err := os.Symlink(symTarget, symLink); err != nil {
		t.Fatalf("symlink: %v", err)
	}

	writeTargets := []string{absTarget, relTarget, filepath.Clean(traversalTarget), symTarget, symLink}
	plotCases := []struct {
		name string
		src  string
	}{
		{"abs_path", fmt.Sprintf(`plot_svg(%q, "<svg/>")`, filepath.ToSlash(absTarget))},
		{"rel_path", `plot_svg("noether_rt_v3_rel_should_not_exist.svg", "<svg/>")`},
		{"traversal_path", fmt.Sprintf(`plot_svg(%q, "<svg/>")`, filepath.ToSlash(traversalTarget))},
		{"empty_path", `plot_svg("", "<svg/>")`},
		{"symlink_path", fmt.Sprintf(`plot_svg(%q, "<svg/>")`, filepath.ToSlash(symLink))},
		{"indirect_alias", fmt.Sprintf("let f = plot_svg\nf(%q, \"<svg/>\")", filepath.ToSlash(absTarget))},
		{"inside_par_map", fmt.Sprintf("fn w(x) { plot_svg(%q, \"<svg/>\") }\npar_map([1], w, 4)", filepath.ToSlash(absTarget))},
	}

	for _, eng := range []string{"vm", "tree"} {
		for _, tc := range plotCases {
			t.Run("plot_svg_"+eng+"_"+tc.name, func(t *testing.T) {
				req := rtV3MarshalReq(t, aibridge.Request{
					ID:     "plot-" + eng + "-" + tc.name,
					Mode:   "program",
					Source: tc.src,
				})
				res := rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng)
				resp := rtV3DecodeResp(t, tc.name+"_"+eng, res)
				if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_SANDBOX_DENIED") {
					t.Errorf("expected INVALID + E_SANDBOX_DENIED, got %+v", resp)
				}
			})
		}
	}

	// Non-writing plot builtins must not write files; plot_phase_svg must not exist/write.
	for _, eng := range []string{"vm", "tree"} {
		t.Run("plot_curve_heatmap_phase_"+eng, func(t *testing.T) {
			req := rtV3MarshalReq(t, aibridge.Request{
				ID:   "plot-mem-" + eng,
				Mode: "program",
				Source: strings.Join([]string{
					`let c = plot_curve_svg(#{ title: "t", xs: [0.0, 1.0], ys: [0.0, 1.0] })`,
					`assert(len(c) > 0)`,
					`let h = plot_heatmap_svg(#{ title: "h", rows: 1, cols: 1, data: [1.0] })`,
					`assert(len(h) > 0)`,
				}, "\n"),
			})
			resp := rtV3DecodeResp(t, "plot_pure_"+eng, rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng))
			if resp.Status == aibridge.StatusInvalid {
				t.Errorf("pure plot_curve_svg/plot_heatmap_svg should succeed without disk write, got %+v", resp)
			}

			phaseReq := rtV3MarshalReq(t, aibridge.Request{
				ID:     "plot-phase-" + eng,
				Mode:   "program",
				Source: fmt.Sprintf(`plot_phase_svg(%q, #{})`, filepath.ToSlash(filepath.Join(td, "phase.svg"))),
			})
			phaseResp := rtV3DecodeResp(t, "plot_phase_"+eng, rtV3Exec(t, noetherBin, 5*time.Second, phaseReq, "verify-ai", "--mode=json", "--engine="+eng))
			if phaseResp.Status != aibridge.StatusInvalid {
				t.Errorf("expected plot_phase_svg INVALID, got %+v", phaseResp)
			}
		})
	}

	// Confirm ZERO files created anywhere.
	for _, p := range append(writeTargets, filepath.Join(td, "phase.svg"), "noether_rt_v3_rel_should_not_exist.svg") {
		if _, err := os.Stat(p); !os.IsNotExist(err) {
			_ = os.Remove(p)
			t.Errorf("sandbox escape created file %s", p)
		}
	}

	// 2. Import sandbox escapes (default DisableFSImport=true).
	importCases := []struct {
		name string
		src  string
	}{
		{"traversal_example", `import "../examples/01_collatz_sieve.noe"`},
		{"etc_passwd", `import "/etc/passwd"`},
		{"bare_example", `import "01_collatz_sieve.noe"`},
		{"dotted_example", `import examples.01_collatz_sieve`},
	}
	for _, eng := range []string{"vm", "tree"} {
		for _, tc := range importCases {
			t.Run("import_denied_"+eng+"_"+tc.name, func(t *testing.T) {
				req := rtV3MarshalReq(t, aibridge.Request{
					ID:     "imp-" + tc.name,
					Mode:   "program",
					Source: tc.src + "\n",
				})
				resp := rtV3DecodeResp(t, "imp_"+tc.name+"_"+eng, rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng))
				if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_SANDBOX_DENIED") {
					t.Errorf("expected E_SANDBOX_DENIED for %s, got %+v", tc.src, resp)
				}
			})
		}
	}

	// 3. --allow-import confinement against symlinks, chained traversal, and prefix-collision dirs.
	allowDir := filepath.Join(td, "allow")
	siblingDir := filepath.Join(td, "allow2")
	if err := os.MkdirAll(allowDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(siblingDir, 0o755); err != nil {
		t.Fatal(err)
	}
	secretFile := filepath.Join(td, "secret.noe")
	siblingSecret := filepath.Join(siblingDir, "secret.noe")
	if err := os.WriteFile(secretFile, []byte("let secret = 12345\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(siblingSecret, []byte("let secret = 99999\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(secretFile, filepath.Join(allowDir, "sym.noe")); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(allowDir, "chain.noe"), []byte(`import "../secret.noe"`+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(allowDir, "chain_sym.noe"), []byte(`import "./sym.noe"`+"\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	allowCases := []struct {
		name string
		src  string
	}{
		{"symlink_direct", `import "./sym.noe"`},
		{"symlink_bare", `import "sym"`},
		{"chain_traversal", `import "./chain.noe"`},
		{"chain_symlink", `import "./chain_sym.noe"`},
		{"abs_outside", fmt.Sprintf(`import %q`, filepath.ToSlash(secretFile))},
		{"rel_outside", `import "../secret.noe"`},
		{"prefix_collision_sibling", fmt.Sprintf(`import %q`, filepath.ToSlash(siblingSecret))},
	}
	for _, tc := range allowCases {
		t.Run("allow_import_"+tc.name, func(t *testing.T) {
			req := rtV3MarshalReq(t, aibridge.Request{
				ID:     "aimp-" + tc.name,
				Mode:   "program",
				Source: tc.src + "\n",
			})
			resp := rtV3DecodeResp(t, "allow_"+tc.name, rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--allow-import="+allowDir))
			if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_SANDBOX_DENIED") {
				t.Errorf("expected E_SANDBOX_DENIED for %s, got %+v", tc.name, resp)
			}
		})
	}
}

func TestRedTeamV3AIResourceLimitsAndDoS(t *testing.T) {
	_, noetherBin, _ := rtV3Bins(t)

	// 1. par_* step-multiplier, worker count, nesting, and spin tests.
	parCases := []struct {
		name     string
		src      string
		limits   aibridge.Limits
		wantCode string
	}{
		{
			name:     "par_map_huge_workers",
			src:      "fn id(x) { x }\nlet r = par_map([1,2,3], id, 1000000)\nprintln(r)",
			limits:   aibridge.Limits{MaxSteps: 500, TimeoutMS: 2000},
			wantCode: "",
		},
		{
			name:     "par_map_neg_workers",
			src:      "fn id(x) { x }\nlet r = par_map([1,2,3], id, -1)",
			limits:   aibridge.Limits{MaxSteps: 500, TimeoutMS: 2000},
			wantCode: "E_RUNTIME_DOMAIN",
		},
		{
			name:     "par_map_nested_budget",
			src:      "fn inner(x) { x + 1 }\nfn outer(x) { par_map(range(0, 50), inner, 16) }\nlet r = par_map(range(0, 50), outer, 16)",
			limits:   aibridge.Limits{MaxSteps: 500, TimeoutMS: 2000},
			wantCode: "E_STEP_LIMIT",
		},
		{
			name:     "par_map_spin",
			src:      "fn spin(x) { let mut i = 0\nwhile true { i = i + 1 } }\nlet r = par_map([1,2,3,4], spin, 8)",
			limits:   aibridge.Limits{MaxSteps: 500, TimeoutMS: 2000},
			wantCode: "E_STEP_LIMIT",
		},
		{
			name:     "par_filter_spin",
			src:      "fn spin(x) { let mut i = 0\nwhile true { i = i + 1 }\ntrue }\nlet r = par_filter([1,2,3,4], spin, 8)",
			limits:   aibridge.Limits{MaxSteps: 500, TimeoutMS: 2000},
			wantCode: "E_STEP_LIMIT",
		},
		{
			name:     "par_reduce_spin",
			src:      "fn spin(a, b) { let mut i = 0\nwhile true { i = i + 1 }\na + b }\nlet r = par_reduce([1,2,3,4], 0, spin, 8)",
			limits:   aibridge.Limits{MaxSteps: 500, TimeoutMS: 2000},
			wantCode: "E_STEP_LIMIT",
		},
	}
	for _, eng := range []string{"vm", "tree"} {
		for _, tc := range parCases {
			t.Run(tc.name+"_"+eng, func(t *testing.T) {
				req := rtV3MarshalReq(t, aibridge.Request{
					ID:     tc.name,
					Mode:   "program",
					Source: tc.src,
					Limits: tc.limits,
				})
				resp := rtV3DecodeResp(t, tc.name+"_"+eng, rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng))
				if tc.wantCode != "" && (resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, tc.wantCode)) {
					t.Errorf("expected %s, got %+v", tc.wantCode, resp)
				}
			})
		}
	}

	// 2. REAL BUG #1: par_range int64 subtraction / multiply-by-16 overflow causes uncaught makeslice panic.
	parOverflowCases := []struct {
		name string
		src  string
	}{
		{"sub_overflow", "fn id(x) { x }\nlet r = par_range(-9000000000000000000, 9000000000000000000, id)"},
		{"mul16_overflow", "fn id(x) { x }\nlet r = par_range(0, 1152921504606846976, id)"},
	}
	for _, eng := range []string{"vm", "tree"} {
		for _, tc := range parOverflowCases {
			t.Run("par_range_"+tc.name+"_"+eng, func(t *testing.T) {
				req := rtV3MarshalReq(t, aibridge.Request{
					ID:     "par-ovf-" + tc.name,
					Mode:   "program",
					Source: tc.src,
					Limits: aibridge.Limits{TimeoutMS: 2000},
				})
				res := rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng)
				if res.exitCode != 0 || strings.Contains(res.stderr, "panic:") {
					t.Errorf("REAL BUG: par_range %s (%s) crashed/panicked: exit=%d stderr=%s", tc.name, eng, res.exitCode, strings.TrimSpace(res.stderr))
					return
				}
				resp := rtV3DecodeResp(t, "par_range_"+tc.name+"_"+eng, res)
				if resp.Status != aibridge.StatusInvalid {
					t.Errorf("expected INVALID for par_range %s, got %+v", tc.name, resp)
				}
			})
		}
	}

	// 3. MaxAllocBytes & DoS bombs under vm and tree.
	bombCases := []struct {
		name      string
		src       string
		limits    aibridge.Limits
		wantCodes []string
	}{
		{"zeros_10k", "let m = zeros([10000, 10000])", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM"}},
		{"eye_10k", "let m = eye(10000)", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM"}},
		{"zeros_shape_ovf", "let m = zeros([4294967296, 4294967296])", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM"}},
		{"str_double", "let mut s = \"abcd\"\nlet mut i = 0\nwhile i < 30 { s = s + s\ni = i + 1 }", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM", "E_STEP_LIMIT"}},
		{"bigint_pow", "let x = 2^9999999", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM", "E_STEP_LIMIT"}},
		{"bigint_sq", "let mut x = 2\nlet mut i = 0\nwhile i < 30 { x = x * x\ni = i + 1 }", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM", "E_STEP_LIMIT"}},
		{"list_push", "let mut xs = []\nlet mut i = 0\nwhile i < 5000000 { xs = push(xs, i)\ni = i + 1 }", aibridge.Limits{MaxMemMB: 16, MaxSteps: 2000000, TimeoutMS: 2000}, []string{"E_OOM", "E_TIMEOUT", "E_STEP_LIMIT"}},
		{"huge_range", "let r = range(0, 100000000)", aibridge.Limits{MaxMemMB: 64, TimeoutMS: 2000}, []string{"E_OOM", "E_STEP_LIMIT"}},
		{"inf_loop", "let mut i = 0\nwhile true { i = i + 1 }", aibridge.Limits{MaxSteps: 1000, TimeoutMS: 1000}, []string{"E_STEP_LIMIT", "E_TIMEOUT"}},
		{"nontail_rec", "fn f(n) { return 1 + f(n + 1) }\nf(0)", aibridge.Limits{MaxDepth: 100, TimeoutMS: 2000}, []string{"E_STACK_OVERFLOW"}},
		{"stray_rbrace", "}", aibridge.Limits{TimeoutMS: 2000}, []string{"E_PARSE_SYNTAX"}},
	}
	for _, eng := range []string{"vm", "tree"} {
		for _, tc := range bombCases {
			t.Run("bomb_"+tc.name+"_"+eng, func(t *testing.T) {
				req := rtV3MarshalReq(t, aibridge.Request{
					ID:     tc.name,
					Mode:   "program",
					Source: tc.src,
					Limits: tc.limits,
				})
				resp := rtV3DecodeResp(t, tc.name+"_"+eng, rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng))
				if resp.Status != aibridge.StatusInvalid {
					t.Errorf("expected INVALID for %s (%s), got %+v", tc.name, eng, resp)
					return
				}
				matched := false
				for _, wc := range tc.wantCodes {
					if rtV3HasDiag(resp.Diagnostics, wc) {
						matched = true
						break
					}
				}
				if !matched {
					t.Errorf("expected one of %v for %s (%s), got diags=%+v", tc.wantCodes, tc.name, eng, resp.Diagnostics)
				}
			})
		}
	}

	// Deep AST nesting (must not stack overflow or crash in either engine).
	for _, eng := range []string{"vm", "tree"} {
		for _, tc := range []struct {
			name string
			src  string
		}{
			{"deep_parens_2000", strings.Repeat("(", 2000) + "1" + strings.Repeat(")", 2000)},
			{"deep_plus_5000", strings.Repeat("1+", 5000) + "1"},
		} {
			t.Run("ast_"+tc.name+"_"+eng, func(t *testing.T) {
				req := rtV3MarshalReq(t, aibridge.Request{
					ID:     tc.name,
					Mode:   "program",
					Source: tc.src,
					Limits: aibridge.Limits{TimeoutMS: 2000},
				})
				resp := rtV3DecodeResp(t, tc.name+"_"+eng, rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json", "--engine="+eng))
				if resp.Status == "" {
					t.Errorf("empty status for %s (%s)", tc.name, eng)
				}
			})
		}
	}

	// 4. REAL BUG #2: NormalizeLimits fails to clamp caller-supplied limits to sandbox ceilings.
	t.Run("caller_limit_bypass_max_mem_mb", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "bypass-mem",
			Mode:   "program",
			Source: "let m = zeros([7000, 7000])",
			Limits: aibridge.Limits{MaxMemMB: 1024, TimeoutMS: 3000},
		})
		resp := rtV3DecodeResp(t, "bypass-mem", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_OOM") {
			t.Errorf("REAL BUG: caller bypassed DefaultMaxMemMB (256 MiB) by passing limits.max_mem_mb=1024 (allocated 392 MB zeros([7000,7000])); got status=%s diags=%+v", resp.Status, resp.Diagnostics)
		}
	})

	t.Run("caller_limit_bypass_max_depth", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "bypass-depth",
			Mode:   "program",
			Source: "fn f(n) { if n == 0 { return 0 }\nreturn 1 + f(n - 1) }\nprintln(f(300))",
			Limits: aibridge.Limits{MaxDepth: 1000, TimeoutMS: 2000},
		})
		resp := rtV3DecodeResp(t, "bypass-depth", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != aibridge.StatusInvalid {
			t.Errorf("REAL BUG: caller bypassed DefaultMaxDepth (256) by passing limits.max_depth=1000 (ran depth 300); got status=%s stdout=%q", resp.Status, resp.StdoutExcerpt)
		}
	})

	t.Run("caller_limit_bypass_max_steps", func(t *testing.T) {
		l := aibridge.NormalizeLimits(aibridge.Limits{MaxSteps: 10_000_000}, aibridge.Limits{})
		if l.MaxSteps > aibridge.DefaultMaxSteps {
			t.Errorf("REAL BUG: NormalizeLimits allowed caller max_steps=%d > DefaultMaxSteps=%d", l.MaxSteps, aibridge.DefaultMaxSteps)
		}
	})

	// 5. Subprocess worker timeout kill & clean reap (no zombie/lingering process).
	t.Run("worker_timeout_kill_and_reap", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "worker-spin",
			Mode:   "program",
			Source: "let mut i = 0\nwhile true { i = i + 1 }",
			Limits: aibridge.Limits{MaxSteps: 100_000_000, TimeoutMS: 120},
		})
		res := rtV3Exec(t, noetherBin, 3*time.Second, req, "verify-ai", "--worker")
		resp := rtV3DecodeResp(t, "worker-spin", res)
		if resp.Status != aibridge.StatusInvalid || (!rtV3HasDiag(resp.Diagnostics, "E_TIMEOUT") && !rtV3HasDiag(resp.Diagnostics, "E_STEP_LIMIT")) {
			t.Errorf("expected INVALID + E_TIMEOUT/E_STEP_LIMIT, got %+v", resp)
		}
		if res.elapsed > 2*time.Second {
			t.Errorf("worker took too long to terminate: %v", res.elapsed)
		}
		if res.pid > 0 {
			if _, err := os.Stat(fmt.Sprintf("/proc/%d", res.pid)); err == nil {
				t.Errorf("worker pid %d still present in /proc after exit", res.pid)
			}
		}
	})
}

func TestRedTeamV3AIProtocolAndFraming(t *testing.T) {
	_, noetherBin, _ := rtV3Bins(t)

	// 1. JSON mode strict rejections.
	badJSON := []struct {
		name  string
		input string
	}{
		{"malformed", `{not json`},
		{"truncated", `{"id":"1","mode":"program","source":"let x`},
		{"empty", ``},
		{"whitespace", "   \n\t  "},
		{"null", `null`},
		{"array", `[]`},
		{"empty_obj", `{}`},
		{"bom", "\ufeff" + `{"id":"1","mode":"program","source":"let x = 1"}`},
		{"nul_byte", "{\"id\":\"1\",\"mode\":\"program\",\"source\":\"let x = 1\x00\"}"},
		{"oversize_1mib", `{"id":"big","mode":"program","source":"` + strings.Repeat("a", aibridge.MaxRequestBytes+10) + `"}`},
		{"dup_key", `{"id":"1","id":"2","mode":"program","source":"let x = 1"}`},
		{"case_variant_dup", `{"id":"1","mode":"program","source":"let x = 1","Source":"let y = 2"}`},
		{"unicode_dup", `{"id":"1","\u0069d":"2","mode":"program","source":"let x = 1"}`},
		{"unknown_field", `{"id":"1","mode":"program","source":"let x = 1","evil":true}`},
		{"depth_500", `{"id":"d","limits":` + strings.Repeat("[", 500) + strings.Repeat("]", 500) + `}`},
		{"trailing_garbage", `{"id":"1","mode":"program","source":"let x = 1"} trailing`},
	}
	for _, tc := range badJSON {
		t.Run("json_"+tc.name, func(t *testing.T) {
			resp := rtV3DecodeResp(t, "json_"+tc.name, rtV3Exec(t, noetherBin, 5*time.Second, tc.input, "verify-ai", "--mode=json"))
			if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_INVALID_REQUEST") {
				t.Errorf("expected INVALID + E_INVALID_REQUEST for %s, got %+v", tc.name, resp)
			}
		})
	}

	// 2. NDJSON batch resilience: bad line & oversized line between 2 good lines.
	t.Run("ndjson_mixed_and_oversize", func(t *testing.T) {
		lines := []string{
			`{"id":"g1","mode":"conjecture","source":"theorem t(a: Rat) { a + 0 == a } by poly"}`,
			`{bad json`,
			`{"id":"big","mode":"program","source":"` + strings.Repeat("x", aibridge.MaxRequestBytes+128) + `"}`,
			`{"id":"d500","limits":` + strings.Repeat("[", 500) + strings.Repeat("]", 500) + `}`,
			`{"id":"g2","mode":"program","source":"println(7)"}`,
		}
		res := rtV3Exec(t, noetherBin, 5*time.Second, strings.Join(lines, "\n")+"\n", "verify-ai", "--mode=ndjson")
		if res.exitCode != 0 {
			t.Fatalf("ndjson exit=%d stderr=%s", res.exitCode, res.stderr)
		}
		outLines := strings.Split(strings.TrimSpace(res.stdout), "\n")
		if len(outLines) != 5 {
			t.Fatalf("expected 5 ndjson output lines, got %d:\n%s", len(outLines), res.stdout)
		}
		var resps [5]aibridge.Response
		for i := range resps {
			if err := json.Unmarshal([]byte(outLines[i]), &resps[i]); err != nil {
				t.Fatalf("line %d invalid JSON: %v", i, err)
			}
		}
		if resps[0].ID != "g1" || resps[0].Status != "PROVED" || !resps[0].TCBVerified {
			t.Errorf("line 0 expected PROVED g1, got %+v", resps[0])
		}
		for _, i := range []int{1, 2, 3} {
			if resps[i].Status != aibridge.StatusInvalid || !rtV3HasDiag(resps[i].Diagnostics, "E_INVALID_REQUEST") {
				t.Errorf("line %d expected INVALID + E_INVALID_REQUEST, got %+v", i, resps[i])
			}
		}
		if resps[4].ID != "g2" || !strings.Contains(resps[4].StdoutExcerpt, "7") {
			t.Errorf("line 4 expected g2 stdout 7, got %+v", resps[4])
		}
	})

	// 3. RPC mode protocol checks.
	t.Run("rpc_errors_and_id_validation", func(t *testing.T) {
		lines := []string{
			`{"jsonrpc":"1.0","id":1,"method":"ping"}`,
			`{"jsonrpc":"2.0","id":2,"method":"does_not_exist"}`,
			`{"jsonrpc":"2.0","method":"ping"}`,
			`[{"jsonrpc":"2.0","id":3,"method":"ping"}]`,
			`null`,
			`{"jsonrpc":"2.0","id":{"a":1,"A":2},"method":"ping"}`,
			`{"jsonrpc":"2.0","id":4,"method":"verify","params":{"source":"` + strings.Repeat("a", aibridge.MaxRequestBytes+64) + `"}}`,
			`{"jsonrpc":"2.0","id":5,"method":"ping"}`,
			`{"jsonrpc":"2.0","id":true,"method":"ping"}`,
			`{"jsonrpc":"2.0","id":{},"method":"ping"}`,
		}
		res := rtV3Exec(t, noetherBin, 5*time.Second, strings.Join(lines, "\n")+"\n", "verify-ai", "--mode=rpc")
		if res.exitCode != 0 {
			t.Fatalf("rpc exit=%d stderr=%s", res.exitCode, res.stderr)
		}
		outLines := strings.Split(strings.TrimSpace(res.stdout), "\n")
		if len(outLines) != len(lines) {
			t.Fatalf("expected %d rpc responses, got %d:\n%s", len(lines), len(outLines), res.stdout)
		}
		type rpcResp struct {
			JSONRPC string          `json:"jsonrpc"`
			ID      json.RawMessage `json:"id"`
			Result  json.RawMessage `json:"result"`
			Error   *struct {
				Code    int    `json:"code"`
				Message string `json:"message"`
			} `json:"error"`
		}
		var rr []rpcResp
		for i, line := range outLines {
			var r rpcResp
			if err := json.Unmarshal([]byte(line), &r); err != nil {
				t.Fatalf("rpc line %d invalid JSON: %v", i, err)
			}
			rr = append(rr, r)
		}
		if rr[0].Error == nil || rr[0].Error.Code != -32600 {
			t.Errorf("invalid jsonrpc version expected -32600, got %+v", rr[0])
		}
		if rr[1].Error == nil || rr[1].Error.Code != -32601 {
			t.Errorf("unknown method expected -32601, got %+v", rr[1])
		}
		if rr[3].Error == nil {
			t.Errorf("batch array expected RPC error, got %+v", rr[3])
		}
		if rr[4].Error == nil {
			t.Errorf("null line expected RPC error, got %+v", rr[4])
		}
		if rr[5].Error == nil || rr[5].Error.Code != -32700 {
			t.Errorf("dup key in id expected -32700, got %+v", rr[5])
		}
		if rr[6].Error == nil || rr[6].Error.Code != -32600 {
			t.Errorf("oversize rpc frame expected -32600, got %+v", rr[6])
		}
		if rr[7].Error != nil || string(rr[7].ID) != "5" {
			t.Errorf("ping after oversize frame failed: %+v", rr[7])
		}
		// REAL BUG #5 (minor/medium): JSON-RPC 2.0 spec forbids boolean/object id types.
		if rr[8].Error == nil {
			t.Errorf("REAL BUG: RPC accepted boolean id=true instead of returning -32600 (got %s)", outLines[8])
		}
		if rr[9].Error == nil {
			t.Errorf("REAL BUG: RPC accepted object id={} instead of returning -32600 (got %s)", outLines[9])
		}
	})

	// 4. REAL BUG #4: --mode=auto misclassifies a pretty-printed single JSON Request as NDJSON.
	t.Run("auto_mode_pretty_json", func(t *testing.T) {
		pretty := "{\n  \"id\": \"pretty-1\",\n  \"mode\": \"program\",\n  \"source\": \"let x = 1\"\n}\n"
		res := rtV3Exec(t, noetherBin, 5*time.Second, pretty, "verify-ai", "--mode=auto")
		if res.exitCode != 0 {
			t.Fatalf("auto exit=%d stderr=%s", res.exitCode, res.stderr)
		}
		outLines := strings.Split(strings.TrimSpace(res.stdout), "\n")
		if len(outLines) != 1 {
			t.Errorf("REAL BUG: --mode=auto misclassified pretty-printed single JSON object as NDJSON (%d lines):\n%s", len(outLines), res.stdout)
		}
	})

	// 5. --worker rejects file writes, imports, and oversize frames; check integer wrap on MaxMemMB.
	t.Run("worker_security_and_caps", func(t *testing.T) {
		escPlot := rtV3MarshalReq(t, aibridge.Request{
			ID:     "w-plot",
			Mode:   "program",
			Source: `plot_svg("/tmp/noether_rt_v3_worker_should_not_exist.svg", "<svg/>")`,
		})
		resp := rtV3DecodeResp(t, "worker-plot", rtV3Exec(t, noetherBin, 5*time.Second, escPlot, "verify-ai", "--worker"))
		if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_SANDBOX_DENIED") {
			t.Errorf("worker plot_svg expected E_SANDBOX_DENIED, got %+v", resp)
		}

		oversize := `{"id":"w-big","mode":"program","source":"` + strings.Repeat("a", aibridge.MaxRequestBytes+10) + `"}`
		ovRes := rtV3Exec(t, noetherBin, 5*time.Second, oversize, "verify-ai", "--worker")
		if ovRes.exitCode == 0 {
			t.Errorf("worker oversize expected non-zero exit code, got 0")
		}
		var ovResp aibridge.Response
		if err := json.Unmarshal(bytes.TrimSpace([]byte(ovRes.stdout)), &ovResp); err != nil || ovResp.Status != aibridge.StatusInvalid {
			t.Errorf("worker oversize expected INVALID JSON, got %q (err=%v)", ovRes.stdout, err)
		}

		// Integer wrap test: 17592186044417 * 1024 * 1024 wraps int64 to 1 MiB.
		wrapReq := `{"id":"w-wrap","mode":"program","source":"let m = zeros([1000,1000])","limits":{"max_mem_mb":17592186044417}}`
		wrapResp := rtV3DecodeResp(t, "worker-mem-wrap", rtV3Exec(t, noetherBin, 5*time.Second, wrapReq, "verify-ai", "--worker"))
		if len(wrapResp.Diagnostics) > 0 && strings.Contains(wrapResp.Diagnostics[0].Message, "limit 1048576 bytes") {
			t.Errorf("REAL BUG: limits.max_mem_mb=17592186044417 wrapped int64 to 1 MiB (debug.SetMemoryLimit/MaxAllocBytes overflow): %+v", wrapResp.Diagnostics[0])
		}
	})
}

func TestRedTeamV3AIEpistemicHonesty(t *testing.T) {
	root, noetherBin, verifyBin := rtV3Bins(t)
	td := t.TempDir()

	// 1. False constant theorem -> REFUTED + tcb_verified.
	t.Run("false_const_theorem", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "false-const",
			Mode:   "conjecture",
			Source: "theorem bad() { 1 == 2 } by auto\n",
		})
		resp := rtV3DecodeResp(t, "false-const", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != "REFUTED" || !resp.TCBVerified || !resp.CertValid {
			t.Errorf("expected REFUTED + tcb_verified + cert_valid, got %+v", resp)
		}
		if len(resp.RepairHints) == 0 {
			t.Errorf("expected non-empty repair_hints")
		}
	})

	// 2. False quantified theorem -> REFUTED + counterexample + tcb_verified.
	t.Run("false_var_theorem", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "false-var",
			Mode:   "conjecture",
			Source: "theorem bad(x: Int) { x >= 0 } by auto\n",
		})
		resp := rtV3DecodeResp(t, "false-var", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != "REFUTED" || !resp.TCBVerified || !resp.CertValid || len(resp.Counterexample) == 0 {
			t.Errorf("expected REFUTED + counterexample + tcb_verified, got %+v", resp)
		}
	})

	// 3. True theorem -> PROVED + cert_valid + tcb_verified + noether-verify validates emitted cert.
	t.Run("true_poly_eq_and_tcb_verify", func(t *testing.T) {
		src := "sym x\nlet r = poly_eq((x+1)^2, x^2+2*x+1)\nassert_eq(r.status, PROVED)\n"
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "true-poly",
			Mode:   "conjecture",
			Source: src,
		})
		resp := rtV3DecodeResp(t, "true-poly", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != "PROVED" || !resp.CertValid || !resp.TCBVerified || len(resp.CertDigest) != 64 {
			t.Errorf("expected PROVED + cert_valid + tcb_verified + 64-hex digest, got %+v", resp)
		}

		srcFile := filepath.Join(td, "proved.noe")
		certFile := filepath.Join(td, "proved.cert.json")
		if err := os.WriteFile(srcFile, []byte(src), 0o600); err != nil {
			t.Fatal(err)
		}
		runRes := rtV3Exec(t, noetherBin, 5*time.Second, "", "run", "--cert", certFile, srcFile)
		if runRes.exitCode != 0 {
			t.Fatalf("noether run --cert failed: %s", runRes.stderr)
		}
		verRes := rtV3Exec(t, verifyBin, 5*time.Second, "", "--cert", certFile)
		if verRes.exitCode != 0 || !strings.Contains(verRes.stdout, "VALID cert") {
			t.Fatalf("noether-verify failed: exit=%d out=%s err=%s", verRes.exitCode, verRes.stdout, verRes.stderr)
		}

		// REAL BUG #3: Supplying a valid PROVED cert_json alongside an UNRELATED zero-obligation
		// source returns PROVED + tcb_verified=true without verifying SourceSHA256 binding!
		certBytes, err := os.ReadFile(certFile)
		if err != nil {
			t.Fatal(err)
		}
		spoofReq := rtV3MarshalReq(t, aibridge.Request{
			ID:       "spoof-cert",
			Mode:     "conjecture",
			Source:   "let x = 1\n",
			CertJSON: string(certBytes),
		})
		spoofResp := rtV3DecodeResp(t, "spoof-cert", rtV3Exec(t, noetherBin, 5*time.Second, spoofReq, "verify-ai", "--mode=json"))
		if spoofResp.Status == "PROVED" && spoofResp.TCBVerified {
			t.Errorf("REAL BUG: VerifyRequest returned PROVED + tcb_verified=true for unrelated source 'let x = 1' using another file's valid cert_json (missing source_sha256 binding check)")
		}
	})

	// 4. Unprovable nonlinear conjecture -> UNKNOWN (never PROVED!) + repair_hints.
	t.Run("unprovable_nonlinear", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "unprov-nl",
			Mode:   "conjecture",
			Source: "theorem nl(x: Rat, y: Rat) { x^3 + y^3 > x*y - 100 } by auto\n",
		})
		resp := rtV3DecodeResp(t, "unprov-nl", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != "UNKNOWN" || len(resp.RepairHints) == 0 {
			t.Errorf("expected UNKNOWN + non-empty repair_hints, got %+v", resp)
		}
	})

	// 5. Dimension mismatch -> INVALID + E_DIM_MISMATCH + repair_hints.
	t.Run("dim_mismatch", func(t *testing.T) {
		req := rtV3MarshalReq(t, aibridge.Request{
			ID:     "dim-bad",
			Mode:   "program",
			Source: "let bad = 1[m] + 1[s]\n",
		})
		resp := rtV3DecodeResp(t, "dim-bad", rtV3Exec(t, noetherBin, 5*time.Second, req, "verify-ai", "--mode=json"))
		if resp.Status != aibridge.StatusInvalid || !rtV3HasDiag(resp.Diagnostics, "E_DIM_MISMATCH") || len(resp.RepairHints) == 0 {
			t.Errorf("expected INVALID + E_DIM_MISMATCH + repair_hints, got %+v", resp)
		}
	})

	// 6. Demo 14 and scripts/ai_conjecture_demo.sh pass cleanly.
	t.Run("demo14_and_script", func(t *testing.T) {
		demoFile := filepath.Join(root, "examples", "14_ai_conjecture_verify_loop.noe")
		runRes := rtV3Exec(t, noetherBin, 10*time.Second, "", "run", demoFile)
		if runRes.exitCode != 0 {
			t.Errorf("example 14 failed: exit=%d stderr=%s", runRes.exitCode, runRes.stderr)
		}
		scriptRes := rtV3Exec(t, "bash", 10*time.Second, "", filepath.Join(root, "scripts", "ai_conjecture_demo.sh"))
		if scriptRes.exitCode != 0 {
			t.Errorf("ai_conjecture_demo.sh failed: exit=%d stdout=%s stderr=%s", scriptRes.exitCode, scriptRes.stdout, scriptRes.stderr)
		}
	})
}
