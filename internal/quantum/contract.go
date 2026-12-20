package quantum

import (
	_ "noether/internal/diag"
	_ "noether/internal/dim"
	"noether/internal/num"
	_ "noether/internal/tensor"
)

// Result holds a quantum operator / state verification result.
type Result struct {
	Status  string // "PROVED" | "CERTIFIED" | "CHECKED" | "REFUTED" | "UNKNOWN"
	Value   float64
	NormErr float64
	Energy  float64
	Wave    []num.ComplexFloat
}
