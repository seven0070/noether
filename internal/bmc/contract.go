package bmc

import (
	_ "noether/internal/diag"
	_ "noether/internal/kernel"
	_ "noether/internal/num"
	_ "noether/internal/sat"
	_ "noether/internal/sat/rup"
	_ "noether/internal/smt"
)

// Result holds a bounded model checking or k-induction verification outcome.
type Result struct {
	Status string // "PROVED" | "REFUTED" | "BOUNDED" | "UNKNOWN"
	Bound  int
}
