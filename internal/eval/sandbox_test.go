package eval

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"noether/internal/diag"
	"noether/internal/parser"
	"noether/internal/value"
)

func evalWithOpts(t *testing.T, src string, opts Options) (*Evaluator, value.Value, string, error) {
	t.Helper()
	f, bag := parser.Parse("sandbox_test.noe", src)
	if bag.HasErrors() {
		t.Fatalf("parse errors: %v", bag.Items)
	}
	var out strings.Builder
	if opts.Stdout == nil {
		opts.Stdout = func(s string) { out.WriteString(s) }
	}
	ev := NewEvaluator(opts)
	val, err := ev.ExecFile(f, ev.Global, false)
	return ev, val, out.String(), err
}

func requireErrCode(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil {
		t.Fatalf("expected error %s, got nil", want)
	}
	var re *diag.RuntimeError
	if !errors.As(err, &re) {
		t.Fatalf("expected RuntimeError %s, got %T: %v", want, err, err)
	}
	if re.Diag.Code != want {
		t.Fatalf("expected error code %s, got %s (%s)", want, re.Diag.Code, re.Diag.Message)
	}
}

func TestSandboxDeniesPlotSVGButAllowsInMemorySVG(t *testing.T) {
	tmpSVG := filepath.Join(t.TempDir(), "should_not_exist.svg")
	src := `
let svg = plot_curve_svg(#{ title: "ok", xs: [0.0f, 1.0f], ys: [0.0f, 1.0f], width: 100, height: 80 })
let hm = plot_heatmap_svg(#{ title: "hm", rows: 2, cols: 2, data: [0.0f, 1.0f, 1.0f, 0.0f], width: 100, height: 80 })
plot_svg("` + filepath.ToSlash(tmpSVG) + `", svg)
`
	_, _, _, err := evalWithOpts(t, src, Options{Sandbox: true})
	requireErrCode(t, err, "E_SANDBOX_DENIED")
	if _, statErr := os.Stat(tmpSVG); !os.IsNotExist(statErr) {
		t.Fatalf("plot_svg created file %s inside sandbox", tmpSVG)
	}

	// Pure in-memory SVG renderers remain allowed.
	pureSrc := `
let svg = plot_curve_svg(#{ title: "ok", xs: [0.0f, 1.0f], ys: [0.0f, 1.0f], width: 100, height: 80 })
let hm = plot_heatmap_svg(#{ title: "hm", rows: 2, cols: 2, data: [0.0f, 1.0f, 1.0f, 0.0f], width: 100, height: 80 })
len(svg) > 0 && len(hm) > 0
`
	_, val, _, err := evalWithOpts(t, pureSrc, Options{Sandbox: true})
	if err != nil {
		t.Fatalf("expected pure in-memory plot renderers to succeed in sandbox, got %v", err)
	}
	if bv, ok := val.(value.BoolVal); !ok || !bv.V {
		t.Fatalf("expected true, got %v", val)
	}
}

func TestSandboxCtxTimeoutCancelsInfiniteLoop(t *testing.T) {
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Millisecond)
	defer cancel()

	src := `
let mut i = 0
while true {
	i = i + 1
}
`
	_, _, _, err := evalWithOpts(t, src, Options{
		Sandbox:  true,
		MaxSteps: 100_000_000,
		Ctx:      ctx,
	})
	requireErrCode(t, err, "E_TIMEOUT")
}

func TestSandboxMaxAllocBytesBlocksLargeTensorAndRange(t *testing.T) {
	// Default 256 MiB blocks zeros([10000, 10000]) (~800 MB).
	_, _, _, err := evalWithOpts(t, `let a = zeros([10000, 10000])`, Options{Sandbox: true})
	requireErrCode(t, err, "E_OOM")

	_, _, _, err = evalWithOpts(t, `let a = ones([10000, 10000])`, Options{Sandbox: true})
	requireErrCode(t, err, "E_OOM")

	_, _, _, err = evalWithOpts(t, `let a = eye(10000)`, Options{Sandbox: true})
	requireErrCode(t, err, "E_OOM")

	_, _, _, err = evalWithOpts(t, `let r = range(0, 100000)`, Options{
		Sandbox:       true,
		MaxAllocBytes: 1024,
	})
	requireErrCode(t, err, "E_OOM")
}

func TestSandboxStdoutCap(t *testing.T) {
	src := `
println("0123456789")
println("0123456789")
println("0123456789")
`
	_, _, _, err := evalWithOpts(t, src, Options{
		Sandbox:        true,
		MaxStdoutBytes: 20,
	})
	requireErrCode(t, err, "E_STEP_LIMIT")
}

func TestSandboxParMapSharesStepBudget(t *testing.T) {
	src := `
fn work(x) {
	let mut s = 0
	for i in 0..10 {
		s = s + x + i
	}
	return s
}
let out = par_map([1, 2, 3, 4, 5, 6, 7, 8], work, 64)
out
`
	// In sandbox mode, par_map runs sequentially on the shared parent Meter,
	// so a tight budget stops execution instead of multiplying across 64 workers.
	_, _, _, err := evalWithOpts(t, src, Options{
		Sandbox:  true,
		MaxSteps: 120,
	})
	requireErrCode(t, err, "E_STEP_LIMIT")

	// With enough budget, par_map still computes the exact deterministic result.
	ev, val, _, err := evalWithOpts(t, src, Options{
		Sandbox:  true,
		MaxSteps: 10_000,
	})
	if err != nil {
		t.Fatalf("unexpected error: %v", err)
	}
	lv, ok := val.(value.ListVal)
	if !ok || len(lv.Items) != 8 {
		t.Fatalf("unexpected par_map result: %v", val)
	}
	if ev.Meter.Steps <= 120 {
		t.Fatalf("expected shared step count > 120, got %d", ev.Meter.Steps)
	}
}
