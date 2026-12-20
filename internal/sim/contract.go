package sim

import (
	"noether/internal/dim"
)

// Method selects an ODE integrator.
type Method string

const (
	Euler    Method = "euler"
	RK4      Method = "rk4"
	Verlet   Method = "verlet"
	Yoshida4 Method = "yoshida4"
)

// State holds canonical phase-space coordinates (Q, P).
type State struct {
	Q []float64
	P []float64
}

// System defines a separable/general Hamiltonian system.
type System struct {
	Names []string
	DimQ  []dim.Vec
	DimP  []dim.Vec
	H     func(q, p []float64) float64
	Vel   func(p []float64) []float64    // dT/dp
	Force func(q []float64) []float64    // -dV/dq
	GradQ func(q, p []float64) []float64 // dH/dq (optional fallback for general H)
	GradP func(q, p []float64) []float64 // dH/dp (optional fallback for general H)
}

// Config configures a simulation run.
type Config struct {
	Method Method
	DT     float64
	Steps  int
	Tol    float64
}

// Monitor records conservation-law & symplectic diagnostics.
type Monitor struct {
	H0            float64
	HEnd          float64
	MaxDH         float64
	EndDH         float64
	RelDrift      float64
	DriftSlope    float64
	MaxDP         float64
	MaxDL         float64
	LiouvilleErr  float64
	SymplecticErr float64
	Violation     bool
}

// Result holds final state and conservation metrics.
type Result struct {
	Method  Method
	Steps   int
	Final   State
	Monitor Monitor
}
