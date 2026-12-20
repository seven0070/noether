package pde

import (
	_ "noether/internal/diag"
	_ "noether/internal/dim"
	_ "noether/internal/num"
	_ "noether/internal/tensor"
)

// Monitor records CFL, divergence, energy, and enstrophy conservation diagnostics.
type Monitor struct {
	Scheme      string
	CFL         float64
	CFLLimit    float64
	MaxDiv      float64
	Energy0     float64
	EnergyEnd   float64
	EnergyRatio float64
	Enstrophy0  float64
	Enstrophy   float64
	ExactErr    float64
	Violation   bool
}
