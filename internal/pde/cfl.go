package pde

import "math"

// ---------------------------------------------------------------------------
// ONE SHARED CFL COMPUTATION
//
// The static checker (internal/types: E_CFL_VIOLATION at `noether check`) and the runtime solvers
// (Heat1D / Wave1D / NavierStokes2D at `noether run`) MUST agree on the CFL number of a
// configuration. They used to compute it independently with different grid-spacing conventions
// (the checker assumed a closed grid dx = L/(n-1); the runtime defaults to a periodic grid
// dx = L/n), which made `check` report CFL 16 for testdata/fail/13_pde_cfl_violation.noe while
// `run` computed 25 for the same program and still failed at the repaired dt = 1/32.
//
// Every CFL number and limit now comes from this file; the checker and the evaluator also take the
// builtin defaults (what an omitted spec key means) from here.
// ---------------------------------------------------------------------------

// Stability limits.
const (
	HeatFTCSLimit = 0.5  // FTCS heat:     alpha*dt/dx^2 <= 0.5
	WaveLimit     = 1.0  // leapfrog wave: |c|*dt/dx     <= 1.0
	NS2DDiffLimit = 0.25 // NS2D viscous:  nu*dt/dx^2    <  0.25
)

// Builtin defaults for omitted spec keys (pde_heat_1d / pde_wave_1d / navier_stokes_2d).
const (
	DefaultLength   = 1.0
	DefaultPeriodic = true // an omitted `periodic` key means a PERIODIC grid
	DefaultGridN    = 32   // grid size when neither `u0` nor `n` is given

	DefaultHeatAlpha = 0.1
	DefaultHeatDt    = 0.001
	DefaultHeatSteps = 50
	DefaultWaveC     = 1.0
	DefaultWaveDt    = 0.005
	DefaultWaveSteps = 50

	DefaultNS2DNu    = 0.05
	DefaultNS2DDt    = 0.01
	DefaultNS2DSteps = 50
)

// GridDx1D is the grid spacing of an n-point 1-D grid on [0, length]: length/n when periodic
// (the last point is the wrap-around image of the first), length/(n-1) otherwise.
func GridDx1D(length float64, n int, periodic bool) float64 {
	if periodic {
		return length / float64(n)
	}
	return length / float64(n-1)
}

// HeatFTCSCFL is the FTCS diffusion number alpha*dt/dx^2 for the given 1-D grid.
func HeatFTCSCFL(alpha, dt, length float64, n int, periodic bool) float64 {
	dx := GridDx1D(length, n, periodic)
	return alpha * dt / (dx * dx)
}

// WaveCFL is the leapfrog Courant number |c|*dt/dx for the given 1-D grid.
func WaveCFL(c, dt, length float64, n int, periodic bool) float64 {
	dx := GridDx1D(length, n, periodic)
	if c < 0 {
		c = -c
	}
	return c * dt / dx
}

// NS2DDx is the grid spacing of the N x N periodic 2-pi box.
func NS2DDx(n int) float64 { return 2.0 * math.Pi / float64(n) }

// NS2DDiffCFL is the viscous number nu*dt/dx^2 of the N x N periodic 2-pi box.
func NS2DDiffCFL(nu, dt float64, n int) float64 {
	dx := NS2DDx(n)
	return nu * dt / (dx * dx)
}
