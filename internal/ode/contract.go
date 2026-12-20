package ode

import (
	_ "noether/internal/diag"
	_ "noether/internal/dim"
	"noether/internal/num"
	_ "noether/internal/sym"
)

// Step holds one certified Picard-Lindelof + interval Taylor step.
type Step struct {
	T0    *num.Interval
	T1    *num.Interval
	YIn   []*num.Interval
	YHull []*num.Interval
	YOut  []*num.Interval
	Order int
}

// Result holds the full certified ODE enclosure trajectory.
type Result struct {
	Steps    []Step
	Verified bool
}
