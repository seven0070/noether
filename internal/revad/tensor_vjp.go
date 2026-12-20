package revad

import (
	"fmt"

	"noether/internal/dim"
	"noether/internal/tensor"
)

// TapeTensor is a flat row-major N-D tensor of tape Var nodes supporting
// differentiable tensor ops with exact physical dimension tracking.
type TapeTensor struct {
	Shape   []int
	Strides []int
	Vars    []Var
	Dim     dim.Vec
}

func rowMajorStrides(shape []int) []int {
	if len(shape) == 0 {
		return nil
	}
	strides := make([]int, len(shape))
	s := 1
	for i := len(shape) - 1; i >= 0; i-- {
		strides[i] = s
		s *= shape[i]
	}
	return strides
}

func shapeSize(shape []int) (int, error) {
	if len(shape) == 0 {
		return 0, shapeMismatchErr("tensor", "non-empty shape", "[]")
	}
	n := 1
	for _, s := range shape {
		if s < 0 {
			return 0, shapeMismatchErr("tensor", "non-negative dims", fmt.Sprintf("%v", shape))
		}
		n *= s
	}
	return n, nil
}

func sameShape(a, b []int) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func validateTensor(op string, x *tensor.Tensor) error {
	if x == nil {
		return shapeMismatchErr(op, "non-nil tensor", "nil")
	}
	n, err := shapeSize(x.Shape)
	if err != nil {
		return err
	}
	if len(x.Data) != n {
		return shapeMismatchErr(op, fmt.Sprintf("%d elements for shape %v", n, x.Shape), fmt.Sprintf("%d elements", len(x.Data)))
	}
	if len(x.Dims) != 0 && len(x.Dims) != n {
		return shapeMismatchErr(op, fmt.Sprintf("%d dims", n), fmt.Sprintf("%d dims", len(x.Dims)))
	}
	return nil
}

func tensorElemDim(x *tensor.Tensor, idx int) dim.Vec {
	if len(x.Dims) == len(x.Data) && idx < len(x.Dims) {
		return x.Dims[idx].Canonical()
	}
	return x.Dim.Canonical()
}

func (t *Tape) recordTensor(op string, x *tensor.Tensor, isParam bool) (*TapeTensor, error) {
	if err := validateTensor(op, x); err != nil {
		return nil, err
	}
	shape := make([]int, len(x.Shape))
	copy(shape, x.Shape)
	vars := make([]Var, len(x.Data))
	for i, v := range x.Data {
		d := tensorElemDim(x, i)
		if isParam {
			vars[i] = t.Param(v, d)
		} else {
			vars[i] = t.Const(v, d)
		}
	}
	return &TapeTensor{
		Shape:   shape,
		Strides: rowMajorStrides(shape),
		Vars:    vars,
		Dim:     x.Dim.Canonical(),
	}, nil
}

// ParamTensor records each element of x as a differentiable Param node on t.
func (t *Tape) ParamTensor(x *tensor.Tensor) (*TapeTensor, error) {
	return t.recordTensor("param_tensor", x, true)
}

// ConstTensor records each element of x as a Const node on t.
func (t *Tape) ConstTensor(x *tensor.Tensor) (*TapeTensor, error) {
	return t.recordTensor("const_tensor", x, false)
}

// TensorAdd records elementwise a + b with exact dimension checking.
func (t *Tape) TensorAdd(a, b *TapeTensor) (*TapeTensor, error) {
	if a == nil || b == nil {
		return nil, shapeMismatchErr("tensor_add", "non-nil tensors", "nil")
	}
	if !sameShape(a.Shape, b.Shape) {
		return nil, shapeMismatchErr("tensor_add", fmt.Sprintf("%v", a.Shape), fmt.Sprintf("%v", b.Shape))
	}
	vars := make([]Var, len(a.Vars))
	for i := range a.Vars {
		v, err := t.Add(a.Vars[i], b.Vars[i])
		if err != nil {
			return nil, err
		}
		vars[i] = v
	}
	shape := append([]int(nil), a.Shape...)
	return &TapeTensor{Shape: shape, Strides: rowMajorStrides(shape), Vars: vars, Dim: a.Dim}, nil
}

// TensorSub records elementwise a - b with exact dimension checking.
func (t *Tape) TensorSub(a, b *TapeTensor) (*TapeTensor, error) {
	if a == nil || b == nil {
		return nil, shapeMismatchErr("tensor_sub", "non-nil tensors", "nil")
	}
	if !sameShape(a.Shape, b.Shape) {
		return nil, shapeMismatchErr("tensor_sub", fmt.Sprintf("%v", a.Shape), fmt.Sprintf("%v", b.Shape))
	}
	vars := make([]Var, len(a.Vars))
	for i := range a.Vars {
		v, err := t.Sub(a.Vars[i], b.Vars[i])
		if err != nil {
			return nil, err
		}
		vars[i] = v
	}
	shape := append([]int(nil), a.Shape...)
	return &TapeTensor{Shape: shape, Strides: rowMajorStrides(shape), Vars: vars, Dim: a.Dim}, nil
}

// TensorMul records elementwise (Hadamard) a * b with dimension addition.
func (t *Tape) TensorMul(a, b *TapeTensor) (*TapeTensor, error) {
	if a == nil || b == nil {
		return nil, shapeMismatchErr("tensor_mul", "non-nil tensors", "nil")
	}
	if !sameShape(a.Shape, b.Shape) {
		return nil, shapeMismatchErr("tensor_mul", fmt.Sprintf("%v", a.Shape), fmt.Sprintf("%v", b.Shape))
	}
	vars := make([]Var, len(a.Vars))
	for i := range a.Vars {
		v, err := t.Mul(a.Vars[i], b.Vars[i])
		if err != nil {
			return nil, err
		}
		vars[i] = v
	}
	shape := append([]int(nil), a.Shape...)
	return &TapeTensor{Shape: shape, Strides: rowMajorStrides(shape), Vars: vars, Dim: a.Dim.Add(b.Dim)}, nil
}

// TensorMatMul records a 2D matrix multiply [m,k] @ [k,n] -> [m,n] on the Wengert tape
// using arena-allocated Dot nodes.
func (t *Tape) TensorMatMul(a, b *TapeTensor) (*TapeTensor, error) {
	if a == nil || b == nil {
		return nil, shapeMismatchErr("matmul", "non-nil 2D tensors", "nil")
	}
	if len(a.Shape) != 2 || len(b.Shape) != 2 {
		return nil, shapeMismatchErr("matmul", "2D matrices", fmt.Sprintf("%v @ %v", a.Shape, b.Shape))
	}
	m, k1 := a.Shape[0], a.Shape[1]
	k2, n := b.Shape[0], b.Shape[1]
	if k1 != k2 {
		return nil, shapeMismatchErr("matmul", fmt.Sprintf("[%d, %d] @ [%d, _]", m, k1, k1), fmt.Sprintf("[%d, %d] @ [%d, %d]", m, k1, k2, n))
	}
	outShape := []int{m, n}
	vars := make([]Var, m*n)
	col := make([]Var, k1)
	for i := 0; i < m; i++ {
		row := a.Vars[i*k1 : (i+1)*k1]
		for j := 0; j < n; j++ {
			for p := 0; p < k1; p++ {
				col[p] = b.Vars[p*n+j]
			}
			v, err := t.Dot(row, col)
			if err != nil {
				return nil, err
			}
			vars[i*n+j] = v
		}
	}
	return &TapeTensor{
		Shape:   outShape,
		Strides: rowMajorStrides(outShape),
		Vars:    vars,
		Dim:     a.Dim.Add(b.Dim),
	}, nil
}

// TensorSum reduces all elements of a into a scalar Var via Tape.Sum.
func (t *Tape) TensorSum(a *TapeTensor) (Var, error) {
	if a == nil {
		return Var{}, shapeMismatchErr("tensor_sum", "non-nil tensor", "nil")
	}
	return t.Sum(a.Vars)
}

// TensorNorm2 reduces all elements of a into the squared L2 norm via Tape.Norm2.
func (t *Tape) TensorNorm2(a *TapeTensor) (Var, error) {
	if a == nil {
		return Var{}, shapeMismatchErr("tensor_norm2", "non-nil tensor", "nil")
	}
	return t.Norm2(a.Vars)
}

func effectiveStrides2D(op string, x *tensor.Tensor) (int, int, error) {
	rows, cols := x.Shape[0], x.Shape[1]
	var s0, s1 int
	switch len(x.Strides) {
	case 0:
		s0, s1 = cols, 1
	case 2:
		s0, s1 = x.Strides[0], x.Strides[1]
	default:
		return 0, 0, shapeMismatchErr(op, "2 strides for 2D tensor", fmt.Sprintf("%d strides", len(x.Strides)))
	}
	if rows > 0 && cols > 0 {
		for _, r := range [2]int{0, rows - 1} {
			for _, c := range [2]int{0, cols - 1} {
				off := r*s0 + c*s1
				if off < 0 || off >= len(x.Data) {
					return 0, 0, shapeMismatchErr(op, fmt.Sprintf("in-bounds offset in [0,%d)", len(x.Data)), fmt.Sprintf("offset %d at (%d,%d) with strides %v", off, r, c, []int{s0, s1}))
				}
			}
		}
	}
	return s0, s1, nil
}

func uniformTensorDim(op string, x *tensor.Tensor) (dim.Vec, error) {
	if len(x.Dims) == 0 {
		return x.Dim.Canonical(), nil
	}
	base := x.Dims[0].Canonical()
	for i := 1; i < len(x.Dims); i++ {
		d := x.Dims[i].Canonical()
		if !d.Equal(base) {
			return dim.Dimensionless(), dimMismatchErr(op, base, d)
		}
	}
	return base, nil
}

// RevGradMatMul computes the exact analytical VJP for 2D matrix multiplication C = A @ B
// given upstream cotangent dL/dC:
//
//	gradA = upstream @ B^T   with Dim(gradA) = Dim(upstream) + Dim(B)
//	gradB = A^T @ upstream   with Dim(gradB) = Dim(upstream) + Dim(A)
//
// All tensors must have uniform element dimensions (either via Tensor.Dim or
// uniform Tensor.Dims); heterogeneous Tensor.Dims are rejected with E_DIM_MISMATCH.
func RevGradMatMul(a, b, upstream *tensor.Tensor) (gradA, gradB *tensor.Tensor, err error) {
	if err := validateTensor("rev_grad_matmul(a)", a); err != nil {
		return nil, nil, err
	}
	if err := validateTensor("rev_grad_matmul(b)", b); err != nil {
		return nil, nil, err
	}
	if err := validateTensor("rev_grad_matmul(upstream)", upstream); err != nil {
		return nil, nil, err
	}
	if len(a.Shape) != 2 || len(b.Shape) != 2 || len(upstream.Shape) != 2 {
		return nil, nil, shapeMismatchErr("rev_grad_matmul", "2D matrices", fmt.Sprintf("a=%v b=%v upstream=%v", a.Shape, b.Shape, upstream.Shape))
	}
	m, k := a.Shape[0], a.Shape[1]
	if b.Shape[0] != k {
		return nil, nil, shapeMismatchErr("rev_grad_matmul", fmt.Sprintf("b rows=%d", k), fmt.Sprintf("b=%v", b.Shape))
	}
	n := b.Shape[1]
	if upstream.Shape[0] != m || upstream.Shape[1] != n {
		return nil, nil, shapeMismatchErr("rev_grad_matmul", fmt.Sprintf("upstream=[%d, %d]", m, n), fmt.Sprintf("upstream=%v", upstream.Shape))
	}

	aDim, err := uniformTensorDim("rev_grad_matmul(a)", a)
	if err != nil {
		return nil, nil, err
	}
	bDim, err := uniformTensorDim("rev_grad_matmul(b)", b)
	if err != nil {
		return nil, nil, err
	}
	upDim, err := uniformTensorDim("rev_grad_matmul(upstream)", upstream)
	if err != nil {
		return nil, nil, err
	}

	aS0, aS1, err := effectiveStrides2D("rev_grad_matmul(a)", a)
	if err != nil {
		return nil, nil, err
	}
	bS0, bS1, err := effectiveStrides2D("rev_grad_matmul(b)", b)
	if err != nil {
		return nil, nil, err
	}
	uS0, uS1, err := effectiveStrides2D("rev_grad_matmul(upstream)", upstream)
	if err != nil {
		return nil, nil, err
	}

	gAData := make([]float64, m*k)
	for i := 0; i < m; i++ {
		for p := 0; p < k; p++ {
			sum := 0.0
			for j := 0; j < n; j++ {
				sum += upstream.Data[i*uS0+j*uS1] * b.Data[p*bS0+j*bS1]
			}
			gAData[i*k+p] = sum
		}
	}

	gBData := make([]float64, k*n)
	for p := 0; p < k; p++ {
		for j := 0; j < n; j++ {
			sum := 0.0
			for i := 0; i < m; i++ {
				sum += a.Data[i*aS0+p*aS1] * upstream.Data[i*uS0+j*uS1]
			}
			gBData[p*n+j] = sum
		}
	}

	gradA = &tensor.Tensor{
		Shape:   []int{m, k},
		Strides: []int{k, 1},
		Data:    gAData,
		Dim:     upDim.Add(bDim),
	}
	gradB = &tensor.Tensor{
		Shape:   []int{k, n},
		Strides: []int{n, 1},
		Data:    gBData,
		Dim:     upDim.Add(aDim),
	}
	return gradA, gradB, nil
}
