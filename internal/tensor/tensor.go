package tensor

import (
	"fmt"
	"math"
	"sort"
	"strings"

	"noether/internal/diag"
	"noether/internal/dim"
)

func tensorErr(code, msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     code,
			Severity: "error",
			Message:  msg,
		},
	}
}

func dimMismatchErr(op string, expected, actual dim.Vec) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     ErrDimMismatch,
			Severity: "error",
			Message:  fmt.Sprintf("%s: incompatible dimensions %s and %s", op, expected.String(), actual.String()),
			Expected: expected.String(),
			Actual:   actual.String(),
			DimDiff:  expected.Diff(actual),
		},
	}
}

func checkedNumel(shape []int) (int, error) {
	n := 1
	for i, s := range shape {
		if s < 0 {
			return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("negative shape dimension %d at axis %d", s, i))
		}
		if s == 0 {
			return 0, nil
		}
		if n > math.MaxInt/s {
			return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("tensor shape %v overflows int", shape))
		}
		n *= s
	}
	return n, nil
}

func rowMajorStrides(shape []int) []int {
	if len(shape) == 0 {
		return []int{}
	}
	strides := make([]int, len(shape))
	acc := 1
	for i := len(shape) - 1; i >= 0; i-- {
		strides[i] = acc
		if shape[i] == 0 {
			// Any valid index along a 0-length axis cannot exist; keep non-zero stride
			// structure consistent for metadata inspection.
			continue
		}
		acc *= shape[i]
	}
	return strides
}

func formatShape(s []int) string {
	return fmt.Sprintf("%v", s)
}

func cloneInts(s []int) []int {
	if len(s) == 0 {
		return []int{}
	}
	out := make([]int, len(s))
	copy(out, s)
	return out
}

func cloneDims(ds []dim.Vec) []dim.Vec {
	if len(ds) == 0 {
		return nil
	}
	out := make([]dim.Vec, len(ds))
	for i, d := range ds {
		out[i] = d.Canonical()
	}
	return out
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

func isContiguous(t *Tensor) bool {
	if len(t.Shape) == 0 {
		return len(t.Data) >= 1
	}
	if len(t.Strides) != len(t.Shape) {
		return false
	}
	expected := 1
	for i := len(t.Shape) - 1; i >= 0; i-- {
		if t.Shape[i] == 0 {
			return true
		}
		if t.Shape[i] > 1 && t.Strides[i] != expected {
			return false
		}
		expected *= t.Shape[i]
	}
	return true
}

func (t *Tensor) validate(name string) error {
	if t == nil {
		return tensorErr(ErrRuntimeDomain, fmt.Sprintf("%s: nil tensor", name))
	}
	numel, err := checkedNumel(t.Shape)
	if err != nil {
		return err
	}
	if len(t.Strides) != len(t.Shape) {
		return tensorErr(ErrShapeMismatch, fmt.Sprintf("%s: strides length %d does not match rank %d", name, len(t.Strides), len(t.Shape)))
	}
	if numel > len(t.Data) && isContiguous(t) {
		return tensorErr(ErrShapeMismatch, fmt.Sprintf("%s: data length %d smaller than numel %d", name, len(t.Data), numel))
	}
	if len(t.Dims) > 0 && len(t.Dims) != numel {
		return tensorErr(ErrShapeMismatch, fmt.Sprintf("%s: dims length %d does not match numel %d", name, len(t.Dims), numel))
	}
	return nil
}

func (t *Tensor) flatOffset(idx []int) (int, error) {
	if len(idx) != len(t.Shape) {
		return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("index rank %d does not match tensor rank %d", len(idx), len(t.Shape)))
	}
	off := 0
	for i, k := range idx {
		if k < 0 || k >= t.Shape[i] {
			return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("index %d out of bounds for axis %d with size %d", k, i, t.Shape[i]))
		}
		off += k * t.Strides[i]
	}
	return off, nil
}

func (t *Tensor) elemDim(flat int) dim.Vec {
	if len(t.Dims) > 0 {
		return t.Dims[flat]
	}
	return t.Dim
}

func (t *Tensor) contiguousData() ([]float64, []dim.Vec) {
	numel, err := checkedNumel(t.Shape)
	if err != nil || numel == 0 {
		var d []dim.Vec
		if len(t.Dims) > 0 {
			d = []dim.Vec{}
		}
		return []float64{}, d
	}
	if isContiguous(t) && len(t.Data) == numel {
		data := make([]float64, numel)
		copy(data, t.Data)
		return data, cloneDims(t.Dims)
	}
	data := make([]float64, numel)
	var dims []dim.Vec
	if len(t.Dims) > 0 {
		dims = make([]dim.Vec, numel)
	}
	rank := len(t.Shape)
	if rank == 0 {
		data[0] = t.Data[0]
		if dims != nil {
			dims[0] = t.Dims[0].Canonical()
		}
		return data, dims
	}
	coords := make([]int, rank)
	off := 0
	for i := 0; i < numel; i++ {
		data[i] = t.Data[off]
		if dims != nil {
			dims[i] = t.Dims[off].Canonical()
		}
		for a := rank - 1; a >= 0; a-- {
			coords[a]++
			off += t.Strides[a]
			if coords[a] < t.Shape[a] {
				break
			}
			off -= coords[a] * t.Strides[a]
			coords[a] = 0
		}
	}
	return data, dims
}

func parseOptionalDim(op string, d []dim.Vec) (dim.Vec, error) {
	if len(d) > 1 {
		return dim.Dimensionless(), tensorErr(ErrRuntimeDomain, fmt.Sprintf("%s: expected at most 1 dimension vector, got %d", op, len(d)))
	}
	if len(d) == 1 {
		return d[0].Canonical(), nil
	}
	return dim.Dimensionless(), nil
}

// New constructs a contiguous row-major Tensor from shape and flat data, with an
// optional uniform physical dimension vector.
func New(shape []int, data []float64, d ...dim.Vec) (*Tensor, error) {
	dv, err := parseOptionalDim("New", d)
	if err != nil {
		return nil, err
	}
	numel, err := checkedNumel(shape)
	if err != nil {
		return nil, err
	}
	if len(data) != numel {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("New: data length %d does not match shape %v (numel %d)", len(data), shape, numel))
	}
	sh := cloneInts(shape)
	out := make([]float64, numel)
	copy(out, data)
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    out,
		Dim:     dv,
	}, nil
}

// NewWithDims constructs a heterogeneous Tensor where each element carries its
// own physical dimension vector in flat row-major order.
func NewWithDims(shape []int, data []float64, dims []dim.Vec) (*Tensor, error) {
	numel, err := checkedNumel(shape)
	if err != nil {
		return nil, err
	}
	if len(data) != numel {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("NewWithDims: data length %d does not match shape %v (numel %d)", len(data), shape, numel))
	}
	if len(dims) != 0 && len(dims) != numel {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("NewWithDims: dims length %d does not match shape %v (numel %d)", len(dims), shape, numel))
	}
	sh := cloneInts(shape)
	out := make([]float64, numel)
	copy(out, data)
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    out,
		Dims:    cloneDims(dims),
	}, nil
}

// FromSlice builds a contiguous dimensionless Tensor from data. When shape is
// omitted, a 1D tensor of length len(data) is created.
func FromSlice(data []float64, shape ...int) (*Tensor, error) {
	if len(shape) == 0 {
		shape = []int{len(data)}
	}
	return New(shape, data)
}

// Zeros returns a contiguous Tensor filled with 0.0.
func Zeros(shape []int, d ...dim.Vec) (*Tensor, error) {
	dv, err := parseOptionalDim("Zeros", d)
	if err != nil {
		return nil, err
	}
	numel, err := checkedNumel(shape)
	if err != nil {
		return nil, err
	}
	sh := cloneInts(shape)
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    make([]float64, numel),
		Dim:     dv,
	}, nil
}

// Ones returns a contiguous Tensor filled with 1.0.
func Ones(shape []int, d ...dim.Vec) (*Tensor, error) {
	dv, err := parseOptionalDim("Ones", d)
	if err != nil {
		return nil, err
	}
	numel, err := checkedNumel(shape)
	if err != nil {
		return nil, err
	}
	data := make([]float64, numel)
	for i := range data {
		data[i] = 1.0
	}
	sh := cloneInts(shape)
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    data,
		Dim:     dv,
	}, nil
}

// Eye returns an n×n identity matrix Tensor with optional uniform dimension.
func Eye(n int, d ...dim.Vec) (*Tensor, error) {
	if n < 0 {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Eye: negative size %d", n))
	}
	dv, err := parseOptionalDim("Eye", d)
	if err != nil {
		return nil, err
	}
	if n > 0 && n > math.MaxInt/n {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Eye: size %d overflows int", n))
	}
	data := make([]float64, n*n)
	for i := 0; i < n; i++ {
		data[i*n+i] = 1.0
	}
	sh := []int{n, n}
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    data,
		Dim:     dv,
	}, nil
}

// Clone returns a deep contiguous copy of t.
func (t *Tensor) Clone() *Tensor {
	if t == nil {
		return nil
	}
	data, dims := t.contiguousData()
	sh := cloneInts(t.Shape)
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    data,
		Dim:     t.Dim.Canonical(),
		Dims:    dims,
	}
}

// Rank returns the number of axes of t.
func (t *Tensor) Rank() int {
	if t == nil {
		return 0
	}
	return len(t.Shape)
}

// Numel returns the total number of elements in t.
// A 0-D scalar tensor has 1 element; a nil tensor or one with any 0-sized axis has 0.
func (t *Tensor) Numel() int {
	if t == nil {
		return 0
	}
	n, err := checkedNumel(t.Shape)
	if err != nil {
		return 0
	}
	return n
}

// At returns the element at multi-index idx.
func (t *Tensor) At(idx ...int) (float64, error) {
	if err := t.validate("At"); err != nil {
		return 0, err
	}
	off, err := t.flatOffset(idx)
	if err != nil {
		return 0, err
	}
	return t.Data[off], nil
}

// DimAt returns the physical dimension of the element at multi-index idx.
func (t *Tensor) DimAt(idx ...int) (dim.Vec, error) {
	if err := t.validate("DimAt"); err != nil {
		return dim.Dimensionless(), err
	}
	off, err := t.flatOffset(idx)
	if err != nil {
		return dim.Dimensionless(), err
	}
	return t.elemDim(off).Canonical(), nil
}

// Set writes val to the element at multi-index idx.
func (t *Tensor) Set(val float64, idx ...int) error {
	if err := t.validate("Set"); err != nil {
		return err
	}
	off, err := t.flatOffset(idx)
	if err != nil {
		return err
	}
	t.Data[off] = val
	return nil
}

// Reshape returns a contiguous copy of t with shape newShape. At most one entry
// in newShape may be -1, in which case its size is inferred from t.Numel().
func (t *Tensor) Reshape(newShape ...int) (*Tensor, error) {
	if err := t.validate("Reshape"); err != nil {
		return nil, err
	}
	numel := t.Numel()
	inferIdx := -1
	known := 1
	hasZero := false
	sh := make([]int, len(newShape))
	for i, s := range newShape {
		if s < -1 {
			return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Reshape: invalid dimension %d at axis %d", s, i))
		}
		if s == -1 {
			if inferIdx >= 0 {
				return nil, tensorErr(ErrShapeMismatch, "Reshape: can only specify one unknown dimension (-1)")
			}
			inferIdx = i
			continue
		}
		sh[i] = s
		if s == 0 {
			hasZero = true
		} else if !hasZero {
			if known > math.MaxInt/s {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Reshape: shape %v overflows int", newShape))
			}
			known *= s
		}
	}
	if inferIdx >= 0 {
		if hasZero {
			if numel != 0 {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Reshape: cannot reshape numel %d into %v", numel, newShape))
			}
			sh[inferIdx] = 0
		} else {
			if numel%known != 0 {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Reshape: cannot reshape numel %d into %v", numel, newShape))
			}
			sh[inferIdx] = numel / known
		}
	} else {
		newNumel := known
		if hasZero {
			newNumel = 0
		}
		if newNumel != numel {
			return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Reshape: cannot reshape shape %v (numel %d) into %v (numel %d)", t.Shape, numel, newShape, newNumel))
		}
	}
	data, dims := t.contiguousData()
	return &Tensor{
		Shape:   sh,
		Strides: rowMajorStrides(sh),
		Data:    data,
		Dim:     t.Dim.Canonical(),
		Dims:    dims,
	}, nil
}

// Transpose returns a contiguous copy of t with axes permuted.
// When axes is omitted, all axes are reversed (for 2D this swaps rows and columns).
func (t *Tensor) Transpose(axes ...int) (*Tensor, error) {
	if err := t.validate("Transpose"); err != nil {
		return nil, err
	}
	rank := len(t.Shape)
	var perm []int
	if len(axes) == 0 {
		perm = make([]int, rank)
		for i := 0; i < rank; i++ {
			perm[i] = rank - 1 - i
		}
	} else {
		if len(axes) != rank {
			return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Transpose: permutation length %d does not match rank %d", len(axes), rank))
		}
		seen := make([]bool, rank)
		perm = make([]int, rank)
		for i, a := range axes {
			if a < 0 || a >= rank {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Transpose: axis %d out of range for rank %d", a, rank))
			}
			if seen[a] {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Transpose: repeated axis %d in permutation %v", a, axes))
			}
			seen[a] = true
			perm[i] = a
		}
	}

	outShape := make([]int, rank)
	inStridesPerm := make([]int, rank)
	for i, a := range perm {
		outShape[i] = t.Shape[a]
		inStridesPerm[i] = t.Strides[a]
	}
	outStrides := rowMajorStrides(outShape)
	numel, err := checkedNumel(outShape)
	if err != nil {
		return nil, err
	}
	outData := make([]float64, numel)
	var outDims []dim.Vec
	if len(t.Dims) > 0 {
		outDims = make([]dim.Vec, numel)
	}
	if numel > 0 {
		if rank == 0 {
			outData[0] = t.Data[0]
			if outDims != nil {
				outDims[0] = t.Dims[0].Canonical()
			}
		} else {
			coords := make([]int, rank)
			inOff := 0
			for i := 0; i < numel; i++ {
				outData[i] = t.Data[inOff]
				if outDims != nil {
					outDims[i] = t.Dims[inOff].Canonical()
				}
				for a := rank - 1; a >= 0; a-- {
					coords[a]++
					inOff += inStridesPerm[a]
					if coords[a] < outShape[a] {
						break
					}
					inOff -= coords[a] * inStridesPerm[a]
					coords[a] = 0
				}
			}
		}
	}
	return &Tensor{
		Shape:   outShape,
		Strides: outStrides,
		Data:    outData,
		Dim:     t.Dim.Canonical(),
		Dims:    outDims,
	}, nil
}

// Slice returns a contiguous copy containing elements [start, end) along the
// leading axis (axis 0).
func (t *Tensor) Slice(start, end int) (*Tensor, error) {
	return t.SliceAxis(0, start, end)
}

// SliceAxis returns a contiguous copy containing elements [start, end) along axis.
func (t *Tensor) SliceAxis(axis, start, end int) (*Tensor, error) {
	if err := t.validate("Slice"); err != nil {
		return nil, err
	}
	rank := len(t.Shape)
	if rank == 0 {
		return nil, tensorErr(ErrShapeMismatch, "Slice: cannot slice a 0-D scalar tensor")
	}
	if axis < 0 || axis >= rank {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Slice: axis %d out of range for rank %d", axis, rank))
	}
	if start < 0 || end < start || end > t.Shape[axis] {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Slice: range [%d, %d) out of bounds for axis %d with size %d", start, end, axis, t.Shape[axis]))
	}
	outShape := cloneInts(t.Shape)
	outShape[axis] = end - start
	outStrides := rowMajorStrides(outShape)
	numel, err := checkedNumel(outShape)
	if err != nil {
		return nil, err
	}
	outData := make([]float64, numel)
	var outDims []dim.Vec
	if len(t.Dims) > 0 {
		outDims = make([]dim.Vec, numel)
	}
	if numel > 0 {
		coords := make([]int, rank)
		inOff := start * t.Strides[axis]
		for i := 0; i < numel; i++ {
			outData[i] = t.Data[inOff]
			if outDims != nil {
				outDims[i] = t.Dims[inOff].Canonical()
			}
			for a := rank - 1; a >= 0; a-- {
				coords[a]++
				inOff += t.Strides[a]
				if coords[a] < outShape[a] {
					break
				}
				inOff -= coords[a] * t.Strides[a]
				coords[a] = 0
			}
		}
	}
	return &Tensor{
		Shape:   outShape,
		Strides: outStrides,
		Data:    outData,
		Dim:     t.Dim.Canonical(),
		Dims:    outDims,
	}, nil
}

// BroadcastShape computes the right-aligned NumPy broadcast shape of a and b.
func BroadcastShape(a, b []int) ([]int, error) {
	if _, err := checkedNumel(a); err != nil {
		return nil, err
	}
	if _, err := checkedNumel(b); err != nil {
		return nil, err
	}
	ra, rb := len(a), len(b)
	rank := ra
	if rb > rank {
		rank = rb
	}
	out := make([]int, rank)
	for i := 0; i < rank; i++ {
		da := 1
		if idx := ra - 1 - i; idx >= 0 {
			da = a[idx]
		}
		db := 1
		if idx := rb - 1 - i; idx >= 0 {
			db = b[idx]
		}
		switch {
		case da == db:
			out[rank-1-i] = da
		case da == 1:
			out[rank-1-i] = db
		case db == 1:
			out[rank-1-i] = da
		default:
			return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("cannot broadcast shapes %s and %s", formatShape(a), formatShape(b)))
		}
	}
	if _, err := checkedNumel(out); err != nil {
		return nil, err
	}
	return out, nil
}

type elemOp uint8

const (
	opAdd elemOp = iota
	opSub
	opMul
	opDiv
)

func (op elemOp) name() string {
	switch op {
	case opAdd:
		return "Add"
	case opSub:
		return "Sub"
	case opMul:
		return "Mul"
	case opDiv:
		return "Div"
	default:
		return "ElemOp"
	}
}

func combineDim(op elemOp, da, db dim.Vec) (dim.Vec, error) {
	switch op {
	case opAdd, opSub:
		if !da.Equal(db) {
			return dim.Dimensionless(), dimMismatchErr(op.name(), da, db)
		}
		return da.Canonical(), nil
	case opMul:
		return da.Add(db), nil
	case opDiv:
		return da.Sub(db), nil
	default:
		return dim.Dimensionless(), tensorErr(ErrRuntimeDomain, "unknown elementwise op")
	}
}

func broadcastStrides(shape, strides, outShape []int) []int {
	rank := len(outShape)
	bStrides := make([]int, rank)
	diff := rank - len(shape)
	for i := 0; i < len(shape); i++ {
		if shape[i] == 1 {
			bStrides[diff+i] = 0
		} else {
			bStrides[diff+i] = strides[i]
		}
	}
	return bStrides
}

func binaryOp(a, b *Tensor, op elemOp) (*Tensor, error) {
	name := op.name()
	if err := a.validate(name); err != nil {
		return nil, err
	}
	if err := b.validate(name); err != nil {
		return nil, err
	}
	outShape, err := BroadcastShape(a.Shape, b.Shape)
	if err != nil {
		return nil, err
	}
	numel, err := checkedNumel(outShape)
	if err != nil {
		return nil, err
	}
	outStrides := rowMajorStrides(outShape)
	hetero := len(a.Dims) > 0 || len(b.Dims) > 0

	if !hetero {
		outDim, err := combineDim(op, a.Dim, b.Dim)
		if err != nil {
			return nil, err
		}
		outData := make([]float64, numel)
		if numel > 0 && sameShape(a.Shape, b.Shape) && isContiguous(a) && isContiguous(b) {
			ad, bd := a.Data, b.Data
			switch op {
			case opAdd:
				for i := 0; i < numel; i++ {
					outData[i] = ad[i] + bd[i]
				}
			case opSub:
				for i := 0; i < numel; i++ {
					outData[i] = ad[i] - bd[i]
				}
			case opMul:
				for i := 0; i < numel; i++ {
					outData[i] = ad[i] * bd[i]
				}
			case opDiv:
				for i := 0; i < numel; i++ {
					outData[i] = ad[i] / bd[i]
				}
			}
		} else if numel > 0 {
			rank := len(outShape)
			if rank == 0 {
				outData[0] = applyScalarOp(op, a.Data[0], b.Data[0])
			} else {
				sa := broadcastStrides(a.Shape, a.Strides, outShape)
				sb := broadcastStrides(b.Shape, b.Strides, outShape)
				coords := make([]int, rank)
				oa, ob := 0, 0
				for i := 0; i < numel; i++ {
					outData[i] = applyScalarOp(op, a.Data[oa], b.Data[ob])
					for ax := rank - 1; ax >= 0; ax-- {
						coords[ax]++
						oa += sa[ax]
						ob += sb[ax]
						if coords[ax] < outShape[ax] {
							break
						}
						oa -= coords[ax] * sa[ax]
						ob -= coords[ax] * sb[ax]
						coords[ax] = 0
					}
				}
			}
		}
		return &Tensor{
			Shape:   outShape,
			Strides: outStrides,
			Data:    outData,
			Dim:     outDim,
		}, nil
	}

	// Heterogeneous per-element dimension path.
	outData := make([]float64, numel)
	outDims := make([]dim.Vec, numel)
	if numel > 0 {
		rank := len(outShape)
		if rank == 0 {
			dv, err := combineDim(op, a.elemDim(0), b.elemDim(0))
			if err != nil {
				return nil, err
			}
			outData[0] = applyScalarOp(op, a.Data[0], b.Data[0])
			outDims[0] = dv
		} else {
			sa := broadcastStrides(a.Shape, a.Strides, outShape)
			sb := broadcastStrides(b.Shape, b.Strides, outShape)
			coords := make([]int, rank)
			oa, ob := 0, 0
			for i := 0; i < numel; i++ {
				dv, err := combineDim(op, a.elemDim(oa), b.elemDim(ob))
				if err != nil {
					return nil, err
				}
				outData[i] = applyScalarOp(op, a.Data[oa], b.Data[ob])
				outDims[i] = dv
				for ax := rank - 1; ax >= 0; ax-- {
					coords[ax]++
					oa += sa[ax]
					ob += sb[ax]
					if coords[ax] < outShape[ax] {
						break
					}
					oa -= coords[ax] * sa[ax]
					ob -= coords[ax] * sb[ax]
					coords[ax] = 0
				}
			}
		}
	}
	return &Tensor{
		Shape:   outShape,
		Strides: outStrides,
		Data:    outData,
		Dims:    outDims,
	}, nil
}

func applyScalarOp(op elemOp, a, b float64) float64 {
	switch op {
	case opAdd:
		return a + b
	case opSub:
		return a - b
	case opMul:
		return a * b
	case opDiv:
		return a / b
	default:
		return math.NaN()
	}
}

// Add returns the elementwise sum a + b with right-aligned NumPy broadcasting.
func (a *Tensor) Add(b *Tensor) (*Tensor, error) { return binaryOp(a, b, opAdd) }

// Sub returns the elementwise difference a - b with right-aligned NumPy broadcasting.
func (a *Tensor) Sub(b *Tensor) (*Tensor, error) { return binaryOp(a, b, opSub) }

// Mul returns the elementwise product a * b with right-aligned NumPy broadcasting.
func (a *Tensor) Mul(b *Tensor) (*Tensor, error) { return binaryOp(a, b, opMul) }

// Div returns the elementwise quotient a / b with right-aligned NumPy broadcasting.
func (a *Tensor) Div(b *Tensor) (*Tensor, error) { return binaryOp(a, b, opDiv) }

// Scale multiplies every element of t by the dimensionless scalar s.
func (t *Tensor) Scale(s float64) *Tensor {
	if t == nil {
		return nil
	}
	out := t.Clone()
	for i := range out.Data {
		out.Data[i] *= s
	}
	return out
}

// ScaleDim multiplies every element of t by scalar s carrying dimension d.
func (t *Tensor) ScaleDim(s float64, d dim.Vec) *Tensor {
	if t == nil {
		return nil
	}
	out := t.Clone()
	for i := range out.Data {
		out.Data[i] *= s
	}
	if len(out.Dims) > 0 {
		for i := range out.Dims {
			out.Dims[i] = out.Dims[i].Add(d)
		}
	} else {
		out.Dim = out.Dim.Add(d)
	}
	return out
}

// Map applies fn to each element of t, returning a new contiguous Tensor with
// preserved shape and physical dimensions.
func (t *Tensor) Map(fn func(float64) float64) *Tensor {
	if t == nil {
		return nil
	}
	out := t.Clone()
	if fn == nil {
		return out
	}
	for i, v := range out.Data {
		out.Data[i] = fn(v)
	}
	return out
}

func (t *Tensor) checkUniformDim(op string) (dim.Vec, error) {
	if len(t.Dims) == 0 {
		return t.Dim.Canonical(), nil
	}
	first := t.Dims[0].Canonical()
	for i := 1; i < len(t.Dims); i++ {
		if !first.Equal(t.Dims[i]) {
			return dim.Dimensionless(), dimMismatchErr(op, first, t.Dims[i])
		}
	}
	return first, nil
}

// neumaierSum returns a compensated sum of data.
func neumaierSum(data []float64) float64 {
	var sum, c float64
	for _, x := range data {
		t := sum + x
		if math.Abs(sum) >= math.Abs(x) {
			c += (sum - t) + x
		} else {
			c += (x - t) + sum
		}
		sum = t
	}
	return sum + c
}

// Sum returns the sum of all elements in t. Heterogeneous tensors with differing
// element dimensions return E_DIM_MISMATCH.
func (t *Tensor) Sum() (float64, error) {
	if err := t.validate("Sum"); err != nil {
		return 0, err
	}
	if _, err := t.checkUniformDim("Sum"); err != nil {
		return 0, err
	}
	data, _ := t.contiguousData()
	return neumaierSum(data), nil
}

// Mean returns the arithmetic mean of all elements in t.
func (t *Tensor) Mean() (float64, error) {
	if err := t.validate("Mean"); err != nil {
		return 0, err
	}
	if _, err := t.checkUniformDim("Mean"); err != nil {
		return 0, err
	}
	data, _ := t.contiguousData()
	if len(data) == 0 {
		return 0, tensorErr(ErrRuntimeDomain, "Mean: empty tensor")
	}
	return neumaierSum(data) / float64(len(data)), nil
}

// Norm returns the Euclidean (L2) norm of t using overflow/underflow-safe scaling.
func (t *Tensor) Norm() (float64, error) {
	if err := t.validate("Norm"); err != nil {
		return 0, err
	}
	if _, err := t.checkUniformDim("Norm"); err != nil {
		return 0, err
	}
	data, _ := t.contiguousData()
	if len(data) == 0 {
		return 0, nil
	}
	maxAbs := 0.0
	for _, v := range data {
		a := math.Abs(v)
		if math.IsNaN(a) {
			return math.NaN(), nil
		}
		if a > maxAbs {
			maxAbs = a
		}
	}
	if maxAbs == 0 || math.IsInf(maxAbs, 1) {
		return maxAbs, nil
	}
	var sum, c float64
	for _, v := range data {
		r := v / maxAbs
		x := r * r
		t := sum + x
		if math.Abs(sum) >= math.Abs(x) {
			c += (sum - t) + x
		} else {
			c += (x - t) + sum
		}
		sum = t
	}
	return maxAbs * math.Sqrt(sum+c), nil
}

// NormInf returns the infinity (max-abs) norm of t.
func (t *Tensor) NormInf() (float64, error) {
	if err := t.validate("NormInf"); err != nil {
		return 0, err
	}
	if _, err := t.checkUniformDim("NormInf"); err != nil {
		return 0, err
	}
	data, _ := t.contiguousData()
	maxAbs := 0.0
	for _, v := range data {
		a := math.Abs(v)
		if math.IsNaN(a) {
			return math.NaN(), nil
		}
		if a > maxAbs {
			maxAbs = a
		}
	}
	return maxAbs, nil
}

// Dot computes the inner product of two 1D tensors, returning both the scalar
// value and the resulting physical dimension vector.
func Dot(a, b *Tensor) (float64, dim.Vec, error) {
	if err := a.validate("Dot"); err != nil {
		return 0, dim.Dimensionless(), err
	}
	if err := b.validate("Dot"); err != nil {
		return 0, dim.Dimensionless(), err
	}
	if len(a.Shape) != 1 || len(b.Shape) != 1 {
		return 0, dim.Dimensionless(), tensorErr(ErrShapeMismatch, fmt.Sprintf("Dot: expected 1D tensors, got shapes %v and %v", a.Shape, b.Shape))
	}
	n := a.Shape[0]
	if n != b.Shape[0] {
		return 0, dim.Dimensionless(), tensorErr(ErrShapeMismatch, fmt.Sprintf("Dot: length mismatch %d vs %d", n, b.Shape[0]))
	}
	sa, sb := a.Strides[0], b.Strides[0]
	hetero := len(a.Dims) > 0 || len(b.Dims) > 0
	var outDim dim.Vec
	if !hetero {
		outDim = a.Dim.Add(b.Dim)
	}
	if n == 0 {
		return 0, outDim, nil
	}
	var sum, c float64
	for i := 0; i < n; i++ {
		oa := i * sa
		ob := i * sb
		if hetero {
			d := a.elemDim(oa).Add(b.elemDim(ob))
			if i == 0 {
				outDim = d
			} else if !outDim.Equal(d) {
				return 0, dim.Dimensionless(), dimMismatchErr("Dot", outDim, d)
			}
		}
		x := a.Data[oa] * b.Data[ob]
		t := sum + x
		if math.Abs(sum) >= math.Abs(x) {
			c += (sum - t) + x
		} else {
			c += (x - t) + sum
		}
		sum = t
	}
	return sum + c, outDim, nil
}

// MatMul multiplies two 2D matrices [m,k]×[k,n] -> [m,n] or batched tensors
// [B...,m,k]×[B...,k,n] -> [B...,m,n] with right-aligned NumPy broadcasting over
// leading batch axes.
func MatMul(a, b *Tensor) (*Tensor, error) {
	if err := a.validate("MatMul"); err != nil {
		return nil, err
	}
	if err := b.validate("MatMul"); err != nil {
		return nil, err
	}
	ra, rb := len(a.Shape), len(b.Shape)
	if ra < 2 || rb < 2 {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("MatMul: expected rank >= 2, got shapes %v and %v", a.Shape, b.Shape))
	}
	m, kA := a.Shape[ra-2], a.Shape[ra-1]
	kB, n := b.Shape[rb-2], b.Shape[rb-1]
	if kA != kB {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("MatMul: inner dimension mismatch %v vs %v (%d != %d)", a.Shape, b.Shape, kA, kB))
	}
	batchShape, err := BroadcastShape(a.Shape[:ra-2], b.Shape[:rb-2])
	if err != nil {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("MatMul: batch broadcast failed for %v and %v: %v", a.Shape, b.Shape, err))
	}
	outShape := make([]int, len(batchShape)+2)
	copy(outShape, batchShape)
	outShape[len(batchShape)] = m
	outShape[len(batchShape)+1] = n
	outStrides := rowMajorStrides(outShape)
	numel, err := checkedNumel(outShape)
	if err != nil {
		return nil, err
	}
	batchNumel, err := checkedNumel(batchShape)
	if err != nil {
		return nil, err
	}

	hetero := len(a.Dims) > 0 || len(b.Dims) > 0
	outData := make([]float64, numel)
	var outDim dim.Vec
	var outDims []dim.Vec
	if !hetero {
		outDim = a.Dim.Add(b.Dim)
	} else {
		outDims = make([]dim.Vec, numel)
	}

	if numel == 0 || kA == 0 {
		return &Tensor{
			Shape:   outShape,
			Strides: outStrides,
			Data:    outData,
			Dim:     outDim,
			Dims:    outDims,
		}, nil
	}

	saM, saK := a.Strides[ra-2], a.Strides[ra-1]
	sbK, sbN := b.Strides[rb-2], b.Strides[rb-1]
	bStrA := broadcastStrides(a.Shape[:ra-2], a.Strides[:ra-2], batchShape)
	bStrB := broadcastStrides(b.Shape[:rb-2], b.Strides[:rb-2], batchShape)
	batchRank := len(batchShape)
	batchCoords := make([]int, batchRank)
	batchOffA, batchOffB := 0, 0
	matSize := m * n

	for bi := 0; bi < batchNumel; bi++ {
		outBase := bi * matSize
		if !hetero {
			// Cache-friendly i-p-j order.
			for i := 0; i < m; i++ {
				rowA := batchOffA + i*saM
				rowOut := outBase + i*n
				for p := 0; p < kA; p++ {
					av := a.Data[rowA+p*saK]
					rowB := batchOffB + p*sbK
					for j := 0; j < n; j++ {
						outData[rowOut+j] += av * b.Data[rowB+j*sbN]
					}
				}
			}
		} else {
			for i := 0; i < m; i++ {
				rowA := batchOffA + i*saM
				rowOut := outBase + i*n
				for j := 0; j < n; j++ {
					var acc float64
					var cellDim dim.Vec
					for p := 0; p < kA; p++ {
						oa := rowA + p*saK
						ob := batchOffB + p*sbK + j*sbN
						d := a.elemDim(oa).Add(b.elemDim(ob))
						if p == 0 {
							cellDim = d
						} else if !cellDim.Equal(d) {
							return nil, dimMismatchErr("MatMul", cellDim, d)
						}
						acc += a.Data[oa] * b.Data[ob]
					}
					outData[rowOut+j] = acc
					outDims[rowOut+j] = cellDim
				}
			}
		}
		for ax := batchRank - 1; ax >= 0; ax-- {
			batchCoords[ax]++
			batchOffA += bStrA[ax]
			batchOffB += bStrB[ax]
			if batchCoords[ax] < batchShape[ax] {
				break
			}
			batchOffA -= batchCoords[ax] * bStrA[ax]
			batchOffB -= batchCoords[ax] * bStrB[ax]
			batchCoords[ax] = 0
		}
	}

	return &Tensor{
		Shape:   outShape,
		Strides: outStrides,
		Data:    outData,
		Dim:     outDim,
		Dims:    outDims,
	}, nil
}

func isASCIILetter(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z')
}

// Einsum evaluates an Einstein summation specification over one or more tensors,
// such as "ij,jk->ik", "ij->ji", "ii->", "i,j->ij", or implicit "ij,jk".
func Einsum(spec string, operands ...*Tensor) (*Tensor, error) {
	if len(operands) == 0 {
		return nil, tensorErr(ErrRuntimeDomain, "Einsum: at least one operand required")
	}
	for i, op := range operands {
		if err := op.validate(fmt.Sprintf("Einsum operand %d", i)); err != nil {
			return nil, err
		}
	}

	clean := strings.Map(func(r rune) rune {
		if r == ' ' || r == '\t' || r == '\n' || r == '\r' {
			return -1
		}
		return r
	}, spec)

	var lhs, rhs string
	explicit := false
	if idx := strings.Index(clean, "->"); idx >= 0 {
		if strings.Contains(clean[idx+2:], "->") {
			return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: multiple '->' in spec %q", spec))
		}
		lhs = clean[:idx]
		rhs = clean[idx+2:]
		explicit = true
	} else {
		lhs = clean
	}

	inSpecs := strings.Split(lhs, ",")
	if len(inSpecs) != len(operands) {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: spec %q expects %d operands, got %d", spec, len(inSpecs), len(operands)))
	}

	labelSize := make(map[byte]int)
	labelCount := make(map[byte]int)
	var allLabels []byte
	for o, s := range inSpecs {
		op := operands[o]
		if len(s) != len(op.Shape) {
			return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: operand %d label %q rank %d does not match tensor rank %d", o, s, len(s), len(op.Shape)))
		}
		for ax := 0; ax < len(s); ax++ {
			ch := s[ax]
			if !isASCIILetter(ch) {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: invalid index label %q in spec %q", ch, spec))
			}
			sz := op.Shape[ax]
			if prev, ok := labelSize[ch]; ok {
				if prev != sz {
					return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: label %q size mismatch %d vs %d", ch, prev, sz))
				}
			} else {
				labelSize[ch] = sz
				allLabels = append(allLabels, ch)
			}
			labelCount[ch]++
		}
	}

	var outLabels []byte
	outSeen := make(map[byte]bool)
	if explicit {
		outLabels = make([]byte, 0, len(rhs))
		for i := 0; i < len(rhs); i++ {
			ch := rhs[i]
			if !isASCIILetter(ch) {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: invalid output label %q in spec %q", ch, spec))
			}
			if _, ok := labelSize[ch]; !ok {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: output label %q does not appear in inputs of %q", ch, spec))
			}
			if outSeen[ch] {
				return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("Einsum: repeated output label %q in spec %q", ch, spec))
			}
			outSeen[ch] = true
			outLabels = append(outLabels, ch)
		}
	} else {
		for _, ch := range allLabels {
			if labelCount[ch] == 1 {
				outLabels = append(outLabels, ch)
				outSeen[ch] = true
			}
		}
		sort.Slice(outLabels, func(i, j int) bool { return outLabels[i] < outLabels[j] })
	}

	var sumLabels []byte
	for _, ch := range allLabels {
		if !outSeen[ch] {
			sumLabels = append(sumLabels, ch)
		}
	}

	outShape := make([]int, len(outLabels))
	for i, ch := range outLabels {
		outShape[i] = labelSize[ch]
	}
	outStrides := rowMajorStrides(outShape)
	outNumel, err := checkedNumel(outShape)
	if err != nil {
		return nil, err
	}

	sumShape := make([]int, len(sumLabels))
	for i, ch := range sumLabels {
		sumShape[i] = labelSize[ch]
	}
	sumNumel, err := checkedNumel(sumShape)
	if err != nil {
		return nil, err
	}

	hetero := false
	for _, op := range operands {
		if len(op.Dims) > 0 {
			hetero = true
			break
		}
	}

	outData := make([]float64, outNumel)
	var outDim dim.Vec
	var outDims []dim.Vec
	if !hetero {
		for _, op := range operands {
			outDim = outDim.Add(op.Dim)
		}
	} else {
		outDims = make([]dim.Vec, outNumel)
	}

	if outNumel == 0 || sumNumel == 0 {
		return &Tensor{
			Shape:   outShape,
			Strides: outStrides,
			Data:    outData,
			Dim:     outDim,
			Dims:    outDims,
		}, nil
	}

	// Build summed stride tables indexed by label position in outLabels and sumLabels.
	nOps := len(operands)
	nOut := len(outLabels)
	nSum := len(sumLabels)
	outLabelIdx := make(map[byte]int, nOut)
	for i, ch := range outLabels {
		outLabelIdx[ch] = i
	}
	sumLabelIdx := make(map[byte]int, nSum)
	for i, ch := range sumLabels {
		sumLabelIdx[ch] = i
	}
	opOutStrides := make([][]int, nOps)
	opSumStrides := make([][]int, nOps)
	for o, s := range inSpecs {
		opOutStrides[o] = make([]int, nOut)
		opSumStrides[o] = make([]int, nSum)
		op := operands[o]
		for ax := 0; ax < len(s); ax++ {
			ch := s[ax]
			if idx, ok := outLabelIdx[ch]; ok {
				opOutStrides[o][idx] += op.Strides[ax]
			} else {
				opSumStrides[o][sumLabelIdx[ch]] += op.Strides[ax]
			}
		}
	}

	outCoords := make([]int, nOut)
	sumCoords := make([]int, nSum)
	baseOff := make([]int, nOps)
	curOff := make([]int, nOps)

	for oi := 0; oi < outNumel; oi++ {
		copy(curOff, baseOff)
		for i := range sumCoords {
			sumCoords[i] = 0
		}
		var acc float64
		var cellDim dim.Vec
		for si := 0; si < sumNumel; si++ {
			prod := 1.0
			if hetero {
				var termDim dim.Vec
				for o := 0; o < nOps; o++ {
					off := curOff[o]
					prod *= operands[o].Data[off]
					termDim = termDim.Add(operands[o].elemDim(off))
				}
				if si == 0 {
					cellDim = termDim
				} else if !cellDim.Equal(termDim) {
					return nil, dimMismatchErr("Einsum", cellDim, termDim)
				}
			} else {
				for o := 0; o < nOps; o++ {
					prod *= operands[o].Data[curOff[o]]
				}
			}
			acc += prod

			for ax := nSum - 1; ax >= 0; ax-- {
				sumCoords[ax]++
				for o := 0; o < nOps; o++ {
					curOff[o] += opSumStrides[o][ax]
				}
				if sumCoords[ax] < sumShape[ax] {
					break
				}
				for o := 0; o < nOps; o++ {
					curOff[o] -= sumCoords[ax] * opSumStrides[o][ax]
				}
				sumCoords[ax] = 0
			}
		}
		outData[oi] = acc
		if hetero {
			outDims[oi] = cellDim
		}

		for ax := nOut - 1; ax >= 0; ax-- {
			outCoords[ax]++
			for o := 0; o < nOps; o++ {
				baseOff[o] += opOutStrides[o][ax]
			}
			if outCoords[ax] < outShape[ax] {
				break
			}
			for o := 0; o < nOps; o++ {
				baseOff[o] -= outCoords[ax] * opOutStrides[o][ax]
			}
			outCoords[ax] = 0
		}
	}

	return &Tensor{
		Shape:   outShape,
		Strides: outStrides,
		Data:    outData,
		Dim:     outDim,
		Dims:    outDims,
	}, nil
}
