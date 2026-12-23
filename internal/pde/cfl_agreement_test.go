package pde_test

import (
	"math"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/eval"
	"noether/internal/loader"
	"noether/internal/parser"
	"noether/internal/pde"
	"noether/internal/types"
)

// These tests pin the fix for the check-vs-run CFL disagreement on
// testdata/fail/13_pde_cfl_violation.noe: the static checker reported CFL 16 (closed grid,
// dx = L/(n-1)) while the runtime computed 25 (the builtin default is a PERIODIC grid,
// dx = L/n), so a repaired dt = 1/32 passed `check` (0.5) and still failed `run` (0.78).
// Both stages now take the number from internal/pde/cfl.go.

var (
	staticCFLRe  = regexp.MustCompile(`= ([0-9.eE+-]+) >=? ([0-9.eE+-]+)`)
	runtimeCFLRe = regexp.MustCompile(`cfl=([0-9.eE+-]+) exceeds limit=([0-9.eE+-]+)`)
)

func load(t *testing.T, src string) *types.TypedProgram {
	t.Helper()
	file, pbag := parser.Parse("t.noe", src)
	if pbag.HasErrors() {
		t.Fatalf("parse: %s", pbag.Render(map[string]string{"t.noe": src}))
	}
	g := &loader.Graph{
		Entry: "t.noe", Order: []string{"t.noe"},
		Modules: map[string]*loader.Module{"t.noe": {Path: "t.noe", File: file, Source: src}},
		Sources: map[string]string{"t.noe": src},
	}
	prog, bag := types.CheckProgram(g, types.Options{})
	staticCFL = nil
	for _, d := range bag.Items {
		if d.Code == "E_CFL_VIOLATION" {
			dd := d
			staticCFL = &dd
		}
	}
	return prog
}

var staticCFL *diag.Diagnostic

func num(t *testing.T, re *regexp.Regexp, s string) float64 {
	t.Helper()
	m := re.FindStringSubmatch(s)
	if m == nil {
		t.Fatalf("no CFL number in %q", s)
	}
	v, err := strconv.ParseFloat(m[1], 64)
	if err != nil {
		t.Fatal(err)
	}
	return v
}

// stages checks one source at both stages. It returns (staticCFL, runtimeCFL, violationAtStatic,
// violationAtRuntime). The runtime stage is exercised by running the typed program even when the
// static stage already flagged it, so the two numbers can be compared.
func stages(t *testing.T, src string) (sv, rv float64, sViol, rViol bool) {
	t.Helper()
	prog := load(t, src)
	if staticCFL != nil {
		sViol = true
		sv = num(t, staticCFLRe, staticCFL.Message)
	}
	if prog == nil {
		t.Fatalf("no typed program for %q", src)
	}
	_, err := eval.Run(prog, eval.Options{})
	if err != nil && strings.Contains(err.Error(), "E_CFL_VIOLATION") || err != nil && strings.Contains(err.Error(), "CFL violation") {
		rViol = true
		rv = num(t, runtimeCFLRe, err.Error())
	} else if err != nil {
		t.Fatalf("unexpected runtime error for %q: %v", src, err)
	}
	return
}

func TestFixture13CheckAndRunAgree(t *testing.T) {
	b, err := os.ReadFile(filepath.Join("..", "..", "testdata", "fail", "13_pde_cfl_violation.noe"))
	if err != nil {
		t.Fatal(err)
	}
	src := string(b)
	sv, rv, sViol, rViol := stages(t, src)
	if !sViol || !rViol {
		t.Fatalf("fixture 13 must be a violation at both stages: static=%v runtime=%v", sViol, rViol)
	}
	// periodic default: dx = 1/5 -> alpha*dt/dx^2 = 25 (the old checker said 16).
	if sv != 25 || rv != 25 {
		t.Fatalf("fixture 13: static CFL=%v runtime CFL=%v, both must be 25", sv, rv)
	}
}

// At the previously-repaired dt = 1/32 the old checker said 0.5 (pass) while run said 0.78.
func TestRepairedDtAgrees(t *testing.T) {
	b, _ := os.ReadFile(filepath.Join("..", "..", "testdata", "fail", "13_pde_cfl_violation.noe"))
	src := strings.Replace(string(b), "dt: 1.0f", "dt: 0.03125f", 1)
	sv, rv, sViol, rViol := stages(t, src)
	if !sViol || !rViol || math.Abs(sv-0.78125) > 1e-3 || math.Abs(rv-0.78125) > 1e-12 {
		t.Fatalf("dt=1/32: static (%v,%v) runtime (%v,%v), both must flag 0.78125", sViol, sv, rViol, rv)
	}
	// dt = 1/64 is stable at both stages (0.390625).
	src = strings.Replace(string(b), "dt: 1.0f", "dt: 0.015625f", 1)
	_, _, sViol, rViol = stages(t, src)
	if sViol || rViol {
		t.Fatalf("dt=1/64 must be accepted at both stages: static=%v runtime=%v", sViol, rViol)
	}
}

func TestStaticAndRuntimeCFLAgreeOnEverySpecShape(t *testing.T) {
	cases := []struct{ name, src string }{
		{"heat periodic default, u0", `let r = pde_heat_1d(#{ u0: [0.0f, 1.0f, 0.0f, 1.0f, 0.0f], length: 1.0f, alpha: 1.0f, dt: 0.1f, steps: 2 })`},
		{"heat closed grid, u0", `let r = pde_heat_1d(#{ u0: [0.0f, 1.0f, 0.0f, 1.0f, 0.0f], length: 1.0f, alpha: 1.0f, dt: 0.1f, steps: 2, periodic: false })`},
		{"heat closed grid stable at 1/32", `let r = pde_heat_1d(#{ u0: [0.0f, 1.0f, 0.0f, 1.0f, 0.0f], length: 1.0f, alpha: 1.0f, dt: 0.03125f, steps: 2, periodic: false })`},
		{"heat l alias, n key", `let r = pde_heat_1d(#{ l: 2.0f, n: 16, alpha: 0.5f, dt: 0.01f, steps: 2 })`},
		{"heat n key violating", `let r = pde_heat_1d(#{ n: 16, alpha: 0.1f, dt: 0.05f, steps: 2 })`},
		{"heat all defaults", `let r = pde_heat_1d(#{})`},
		{"heat dx key is ignored by runtime", `let r = pde_heat_1d(#{ alpha: 1.0f, dt: 0.1f, dx: 0.5f, steps: 2 })`},
		{"heat cn never violates", `let r = pde_heat_1d(#{ alpha: 1.0f, dt: 1.0f, scheme: "cn", steps: 2 })`},
		{"wave periodic default", `let r = pde_wave_1d(#{ n: 16, c: 2.0f, dt: 0.05f, steps: 2 })`},
		{"wave closed grid", `let r = pde_wave_1d(#{ n: 16, c: 2.0f, dt: 0.05f, steps: 2, periodic: false })`},
		{"wave stable", `let r = pde_wave_1d(#{ n: 16, c: 1.0f, dt: 0.01f, steps: 2 })`},
		{"ns2d diffusion", `let r = navier_stokes_2d(#{ nu: 1.0f, dt: 0.1f, n: 16, steps: 1 })`},
		{"ns2d ab2_cn diffusion", `let r = navier_stokes_2d(#{ nu: 1.0f, dt: 0.1f, n: 16, steps: 1, scheme: "ab2_cn" })`},
		{"ns2d stable", `let r = navier_stokes_2d(#{ nu: 0.01f, dt: 0.01f, n: 16, steps: 1 })`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			sv, rv, sViol, rViol := stages(t, tc.src)
			if sViol != rViol {
				t.Fatalf("check and run disagree on whether this violates CFL: static=%v (%v) runtime=%v (%v)", sViol, sv, rViol, rv)
			}
			if sViol && math.Abs(sv-rv) > 1e-3*math.Max(1, math.Abs(rv)) {
				t.Fatalf("check and run disagree on the CFL number: static=%v runtime=%v", sv, rv)
			}
		})
	}
}

// The grid-spacing convention is single-sourced.
func TestSharedCFLHelpers(t *testing.T) {
	if got := pde.GridDx1D(1.0, 5, true); got != 0.2 {
		t.Fatalf("periodic dx = %v", got)
	}
	if got := pde.GridDx1D(1.0, 5, false); got != 0.25 {
		t.Fatalf("closed dx = %v", got)
	}
	if got := pde.HeatFTCSCFL(1, 1, 1, 5, true); math.Abs(got-25) > 1e-12 {
		t.Fatalf("heat cfl = %v", got)
	}
	if got := pde.HeatFTCSCFL(1, 1, 1, 5, false); math.Abs(got-16) > 1e-12 {
		t.Fatalf("heat cfl closed = %v", got)
	}
	u0 := []float64{0, 1, 0, -1, 0}
	_, err := pde.Heat1D(pde.Heat1DConfig{U0: u0, L: 1, Alpha: 1, Dt: 1, Steps: 5, Scheme: pde.HeatFTCS, Periodic: true})
	if err == nil || !strings.Contains(err.Error(), "cfl=25") {
		t.Fatalf("Heat1D must report the shared CFL (25), got %v", err)
	}
}
