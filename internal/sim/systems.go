package sim

import (
	"math"

	"noether/internal/dim"
)

// KeplerSystem constructs a 2D planar Kepler two-body central-force system
// with gravitational parameter gm = G*M and orbiting body mass m.
func KeplerSystem(gm, m float64) System {
	dimL := dim.BaseSI(dim.L)
	dimP := dim.BaseSI(dim.M).Add(dimL).Sub(dim.BaseSI(dim.T))
	invM := 1.0 / m
	k := gm * m
	return System{
		Names: []string{"x", "y"},
		DimQ:  []dim.Vec{dimL, dimL},
		DimP:  []dim.Vec{dimP, dimP},
		H: func(q, p []float64) float64 {
			r := math.Hypot(q[0], q[1])
			ke := 0.5 * (p[0]*p[0] + p[1]*p[1]) * invM
			pe := -k / r
			return ke + pe
		},
		Vel: func(p []float64) []float64 {
			return []float64{p[0] * invM, p[1] * invM}
		},
		Force: func(q []float64) []float64 {
			r2 := q[0]*q[0] + q[1]*q[1]
			r := math.Sqrt(r2)
			s := -k / (r2 * r)
			return []float64{s * q[0], s * q[1]}
		},
		GradQ: func(q, p []float64) []float64 {
			r2 := q[0]*q[0] + q[1]*q[1]
			r := math.Sqrt(r2)
			s := k / (r2 * r)
			return []float64{s * q[0], s * q[1]}
		},
		GradP: func(q, p []float64) []float64 {
			return []float64{p[0] * invM, p[1] * invM}
		},
	}
}

// KeplerInitialState returns the periastron phase-space state for an elliptic
// 2D Kepler orbit with semi-major axis a and eccentricity e (0 <= e < 1).
func KeplerInitialState(gm, m, a, e float64) State {
	x0 := a * (1.0 - e)
	vy0 := math.Sqrt(gm * (1.0 + e) / x0)
	return State{
		Q: []float64{x0, 0.0},
		P: []float64{0.0, m * vy0},
	}
}

// HarmonicSystem constructs a 1D simple harmonic oscillator with mass m and spring constant k.
func HarmonicSystem(m, k float64) System {
	dimL := dim.BaseSI(dim.L)
	dimP := dim.BaseSI(dim.M).Add(dimL).Sub(dim.BaseSI(dim.T))
	invM := 1.0 / m
	return System{
		Names: []string{"x"},
		DimQ:  []dim.Vec{dimL},
		DimP:  []dim.Vec{dimP},
		H: func(q, p []float64) float64 {
			return 0.5*p[0]*p[0]*invM + 0.5*k*q[0]*q[0]
		},
		Vel: func(p []float64) []float64 {
			return []float64{p[0] * invM}
		},
		Force: func(q []float64) []float64 {
			return []float64{-k * q[0]}
		},
		GradQ: func(q, p []float64) []float64 {
			return []float64{k * q[0]}
		},
		GradP: func(q, p []float64) []float64 {
			return []float64{p[0] * invM}
		},
	}
}
