package tensor

import "noether/internal/dim"

// Structured diagnostic error codes returned via *diag.RuntimeError.
const (
	ErrShapeMismatch = "E_SHAPE_MISMATCH"
	ErrDimMismatch   = "E_DIM_MISMATCH"
	ErrFFTSize       = "E_FFT_SIZE"
	ErrRuntimeDomain = "E_RUNTIME_DOMAIN"
)

// Tensor is a flat row-major N-D tensor with optional physical dimension metadata.
//
// When Dims is empty, Dim applies uniformly to every element (the zero value is
// dimensionless). When Dims is non-empty, len(Dims) == Numel() stores per-element
// physical dimensions in flat row-major order for heterogeneous tensors.
type Tensor struct {
	Shape   []int
	Strides []int
	Data    []float64
	Dim     dim.Vec
	Dims    []dim.Vec
}
