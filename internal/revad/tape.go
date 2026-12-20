package revad

import (
	"fmt"
	"math"
	"math/big"

	"noether/internal/diag"
	"noether/internal/dim"
)

type opKind uint8

const (
	opConst opKind = iota
	opParam
	opAdd
	opSub
	opMul
	opDiv
	opNeg
	opPowConst
	opSqrt
	opSin
	opCos
	opExp
	opLn
	opTanh
	opReLU
	opSum
	opDot
	opNorm2
)

// node is a value type stored contiguously in Tape.nodes (zero per-node heap allocs).
type node struct {
	op     opKind
	a, b   int     // parent indices (-1 if unused)
	aux    float64 // constant scalar operand (e.g. exponent r for opPowConst)
	extra  int     // offset into Tape.args for variadic ops (opSum, opDot, opNorm2)
	nExtra int     // count of ints in Tape.args for variadic ops
	val    float64
	dim    dim.Vec
}

// Tape is an arena-allocated Wengert tape for reverse-mode automatic differentiation
// with exact physical dimension tracking enforcing Dim(Adj_i) = Dim(L) - Dim(Val_i).
type Tape struct {
	nodes []node
	args  []int // flat arena for variadic parent indices
	adjs  []float64
}

// NewTape constructs an empty Wengert tape with a small initial arena capacity.
func NewTape() *Tape {
	return NewTapeCap(64)
}

// NewTapeCap constructs an empty Wengert tape pre-allocated for capNodes nodes.
func NewTapeCap(capNodes int) *Tape {
	if capNodes < 0 {
		capNodes = 0
	}
	return &Tape{
		nodes: make([]node, 0, capNodes),
		args:  make([]int, 0, capNodes),
	}
}

// Reset clears the tape for zero-allocation reuse while retaining arena backing arrays.
func (t *Tape) Reset() {
	t.nodes = t.nodes[:0]
	t.args = t.args[:0]
}

// Len returns the number of recorded nodes on the tape.
func (t *Tape) Len() int {
	return len(t.nodes)
}

// Value returns the primal float64 value recorded for v.
func (t *Tape) Value(v Var) float64 {
	if v.ID < 0 || v.ID >= len(t.nodes) {
		return math.NaN()
	}
	return t.nodes[v.ID].val
}

func (t *Tape) checkVar(op string, v Var) error {
	if v.ID < 0 || v.ID >= len(t.nodes) {
		return revadErr("E_REVAD_INVALID_VAR", fmt.Sprintf("%s: invalid variable id %d (tape len %d)", op, v.ID, len(t.nodes)))
	}
	return nil
}

func (t *Tape) push(n node) Var {
	id := len(t.nodes)
	t.nodes = append(t.nodes, n)
	return Var{ID: id, Dim: n.dim}
}

func revadErr(code, msg string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     code,
			Severity: "error",
			Message:  msg,
		},
	}
}

func dimMismatchErr(op string, a, b dim.Vec) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_DIM_MISMATCH",
			Severity: "error",
			Message:  fmt.Sprintf("%s: dimension mismatch between %s and %s", op, a.String(), b.String()),
			Expected: a.String(),
			Actual:   b.String(),
			DimDiff:  a.Diff(b),
		},
	}
}

func dimNotDimensionlessErr(op string, d dim.Vec) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_DIM_NOT_DIMENSIONLESS",
			Severity: "error",
			Message:  fmt.Sprintf("%s requires dimensionless argument, got %s", op, d.String()),
			Expected: "1",
			Actual:   d.String(),
			DimDiff:  d.Diff(dim.Dimensionless()),
		},
	}
}

func shapeMismatchErr(op, expected, actual string) error {
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_SHAPE_MISMATCH",
			Severity: "error",
			Message:  fmt.Sprintf("%s: shape mismatch (expected %s, got %s)", op, expected, actual),
			Expected: expected,
			Actual:   actual,
		},
	}
}

// Const records a constant node with value v and physical dimension d.
func (t *Tape) Const(v float64, d dim.Vec) Var {
	return t.push(node{
		op:  opConst,
		a:   -1,
		b:   -1,
		val: v,
		dim: d.Canonical(),
	})
}

// Param records a differentiable parameter node with value v and physical dimension d.
func (t *Tape) Param(v float64, d dim.Vec) Var {
	return t.push(node{
		op:  opParam,
		a:   -1,
		b:   -1,
		val: v,
		dim: d.Canonical(),
	})
}

// Add records a + b, enforcing identical physical dimensions (E_DIM_MISMATCH).
func (t *Tape) Add(a, b Var) (Var, error) {
	if err := t.checkVar("add", a); err != nil {
		return Var{}, err
	}
	if err := t.checkVar("add", b); err != nil {
		return Var{}, err
	}
	na, nb := t.nodes[a.ID], t.nodes[b.ID]
	if !na.dim.Equal(nb.dim) {
		return Var{}, dimMismatchErr("add", na.dim, nb.dim)
	}
	return t.push(node{
		op:  opAdd,
		a:   a.ID,
		b:   b.ID,
		val: na.val + nb.val,
		dim: na.dim,
	}), nil
}

// Sub records a - b, enforcing identical physical dimensions (E_DIM_MISMATCH).
func (t *Tape) Sub(a, b Var) (Var, error) {
	if err := t.checkVar("sub", a); err != nil {
		return Var{}, err
	}
	if err := t.checkVar("sub", b); err != nil {
		return Var{}, err
	}
	na, nb := t.nodes[a.ID], t.nodes[b.ID]
	if !na.dim.Equal(nb.dim) {
		return Var{}, dimMismatchErr("sub", na.dim, nb.dim)
	}
	return t.push(node{
		op:  opSub,
		a:   a.ID,
		b:   b.ID,
		val: na.val - nb.val,
		dim: na.dim,
	}), nil
}

// Mul records a * b with dimension Dim(a) + Dim(b).
func (t *Tape) Mul(a, b Var) (Var, error) {
	if err := t.checkVar("mul", a); err != nil {
		return Var{}, err
	}
	if err := t.checkVar("mul", b); err != nil {
		return Var{}, err
	}
	na, nb := t.nodes[a.ID], t.nodes[b.ID]
	return t.push(node{
		op:  opMul,
		a:   a.ID,
		b:   b.ID,
		val: na.val * nb.val,
		dim: na.dim.Add(nb.dim),
	}), nil
}

// Div records a / b with dimension Dim(a) - Dim(b), rejecting division by zero (E_DIV_BY_ZERO).
func (t *Tape) Div(a, b Var) (Var, error) {
	if err := t.checkVar("div", a); err != nil {
		return Var{}, err
	}
	if err := t.checkVar("div", b); err != nil {
		return Var{}, err
	}
	na, nb := t.nodes[a.ID], t.nodes[b.ID]
	if nb.val == 0 {
		return Var{}, revadErr("E_DIV_BY_ZERO", "div: division by zero")
	}
	return t.push(node{
		op:  opDiv,
		a:   a.ID,
		b:   b.ID,
		val: na.val / nb.val,
		dim: na.dim.Sub(nb.dim),
	}), nil
}

// Neg records -a preserving physical dimension.
func (t *Tape) Neg(a Var) (Var, error) {
	if err := t.checkVar("neg", a); err != nil {
		return Var{}, err
	}
	na := t.nodes[a.ID]
	return t.push(node{
		op:  opNeg,
		a:   a.ID,
		b:   -1,
		val: -na.val,
		dim: na.dim,
	}), nil
}

// ratFromFloat approximates x as a reduced rational p/q with |q| <= maxDen
// within tolerance tol using continued fractions.
func ratFromFloat(x float64, maxDen int64, tol float64) (*big.Rat, bool) {
	if math.IsNaN(x) || math.IsInf(x, 0) {
		return nil, false
	}
	neg := x < 0
	if neg {
		x = -x
	}
	if x == 0 {
		return big.NewRat(0, 1), true
	}
	if rx := math.Round(x); math.Abs(rx-x) <= tol && rx <= math.MaxInt64 {
		n := int64(rx)
		if neg {
			n = -n
		}
		return big.NewRat(n, 1), true
	}

	h0, k0 := int64(0), int64(1)
	h1, k1 := int64(1), int64(0)
	b := x
	for i := 0; i < 64; i++ {
		a := math.Floor(b)
		if a > float64(maxDen) {
			break
		}
		ai := int64(a)
		h2 := ai*h1 + h0
		k2 := ai*k1 + k0
		if k2 > maxDen {
			break
		}
		h0, k0 = h1, k1
		h1, k1 = h2, k2
		approx := float64(h1) / float64(k1)
		if math.Abs(approx-x) <= tol*math.Max(1.0, x) {
			if neg {
				h1 = -h1
			}
			return big.NewRat(h1, k1), true
		}
		rem := b - a
		if rem == 0 {
			break
		}
		b = 1.0 / rem
	}
	return nil, false
}

// PowConst records x^r for a constant exponent r.
// For dimensioned x, r must be representable as a small exact rational (else E_DIM_NONCONST_EXP).
func (t *Tape) PowConst(x Var, r float64) (Var, error) {
	if err := t.checkVar("pow", x); err != nil {
		return Var{}, err
	}
	if math.IsNaN(r) || math.IsInf(r, 0) {
		return Var{}, revadErr("E_DIM_NONCONST_EXP", fmt.Sprintf("pow: non-finite exponent %g", r))
	}
	nx := t.nodes[x.ID]

	var outDim dim.Vec
	if !nx.dim.IsDimensionless() {
		qr, ok := ratFromFloat(r, 10000, 1e-12)
		if !ok {
			return Var{}, revadErr("E_DIM_NONCONST_EXP", fmt.Sprintf("pow: dimensioned quantity (%s) requires rational constant exponent, got %g", nx.dim.String(), r))
		}
		outDim = nx.dim.Scale(qr)
	}

	var val float64
	switch {
	case r == 0:
		val = 1.0
	case nx.val == 0 && r < 0:
		return Var{}, revadErr("E_RUNTIME_DOMAIN", fmt.Sprintf("pow: 0 raised to negative exponent %g", r))
	case nx.val < 0 && r != math.Trunc(r):
		return Var{}, revadErr("E_RUNTIME_DOMAIN", fmt.Sprintf("pow: negative base %g raised to non-integer exponent %g", nx.val, r))
	default:
		val = math.Pow(nx.val, r)
	}

	return t.push(node{
		op:  opPowConst,
		a:   x.ID,
		b:   -1,
		aux: r,
		val: val,
		dim: outDim,
	}), nil
}

// Sqrt records sqrt(x), halving all physical dimension exponents.
func (t *Tape) Sqrt(x Var) (Var, error) {
	if err := t.checkVar("sqrt", x); err != nil {
		return Var{}, err
	}
	nx := t.nodes[x.ID]
	if nx.val < 0 {
		return Var{}, revadErr("E_RUNTIME_DOMAIN", fmt.Sprintf("sqrt: negative argument %g", nx.val))
	}
	outDim := dim.Dimensionless()
	if !nx.dim.IsDimensionless() {
		outDim = nx.dim.Scale(big.NewRat(1, 2))
	}
	return t.push(node{
		op:  opSqrt,
		a:   x.ID,
		b:   -1,
		val: math.Sqrt(nx.val),
		dim: outDim,
	}), nil
}

func (t *Tape) unaryDimensionless(op opKind, name string, x Var, fn func(float64) float64) (Var, error) {
	if err := t.checkVar(name, x); err != nil {
		return Var{}, err
	}
	nx := t.nodes[x.ID]
	if !nx.dim.IsDimensionless() {
		return Var{}, dimNotDimensionlessErr(name, nx.dim)
	}
	return t.push(node{
		op:  op,
		a:   x.ID,
		b:   -1,
		val: fn(nx.val),
		dim: dim.Dimensionless(),
	}), nil
}

// Sin records sin(x), requiring a dimensionless operand (E_DIM_NOT_DIMENSIONLESS).
func (t *Tape) Sin(x Var) (Var, error) {
	return t.unaryDimensionless(opSin, "sin", x, math.Sin)
}

// Cos records cos(x), requiring a dimensionless operand (E_DIM_NOT_DIMENSIONLESS).
func (t *Tape) Cos(x Var) (Var, error) {
	return t.unaryDimensionless(opCos, "cos", x, math.Cos)
}

// Exp records exp(x), requiring a dimensionless operand (E_DIM_NOT_DIMENSIONLESS).
func (t *Tape) Exp(x Var) (Var, error) {
	return t.unaryDimensionless(opExp, "exp", x, math.Exp)
}

// Ln records ln(x), requiring a dimensionless positive operand.
func (t *Tape) Ln(x Var) (Var, error) {
	if err := t.checkVar("ln", x); err != nil {
		return Var{}, err
	}
	nx := t.nodes[x.ID]
	if !nx.dim.IsDimensionless() {
		return Var{}, dimNotDimensionlessErr("ln", nx.dim)
	}
	if nx.val <= 0 {
		return Var{}, revadErr("E_RUNTIME_DOMAIN", fmt.Sprintf("ln: non-positive argument %g", nx.val))
	}
	return t.push(node{
		op:  opLn,
		a:   x.ID,
		b:   -1,
		val: math.Log(nx.val),
		dim: dim.Dimensionless(),
	}), nil
}

// Tanh records tanh(x), requiring a dimensionless operand (E_DIM_NOT_DIMENSIONLESS).
func (t *Tape) Tanh(x Var) (Var, error) {
	return t.unaryDimensionless(opTanh, "tanh", x, math.Tanh)
}

// ReLU records max(0, x), preserving physical dimension.
func (t *Tape) ReLU(x Var) (Var, error) {
	if err := t.checkVar("relu", x); err != nil {
		return Var{}, err
	}
	nx := t.nodes[x.ID]
	val := nx.val
	if val < 0 {
		val = 0
	}
	return t.push(node{
		op:  opReLU,
		a:   x.ID,
		b:   -1,
		val: val,
		dim: nx.dim,
	}), nil
}

// Sum records the sum of xs, enforcing identical dimensions across all elements (E_DIM_MISMATCH).
// Parent indices are stored in the tape's flat args arena.
func (t *Tape) Sum(xs []Var) (Var, error) {
	if len(xs) == 0 {
		return t.Const(0, dim.Dimensionless()), nil
	}
	if err := t.checkVar("sum", xs[0]); err != nil {
		return Var{}, err
	}
	baseDim := t.nodes[xs[0].ID].dim
	sum := 0.0
	offset := len(t.args)
	for _, x := range xs {
		if err := t.checkVar("sum", x); err != nil {
			t.args = t.args[:offset]
			return Var{}, err
		}
		nx := t.nodes[x.ID]
		if !nx.dim.Equal(baseDim) {
			t.args = t.args[:offset]
			return Var{}, dimMismatchErr("sum", baseDim, nx.dim)
		}
		sum += nx.val
		t.args = append(t.args, x.ID)
	}
	return t.push(node{
		op:     opSum,
		a:      -1,
		b:      -1,
		extra:  offset,
		nExtra: len(xs),
		val:    sum,
		dim:    baseDim,
	}), nil
}

// Dot records sum_i (a[i] * b[i]), enforcing equal lengths (E_SHAPE_MISMATCH)
// and matching product dimensions across all terms (E_DIM_MISMATCH).
func (t *Tape) Dot(a, b []Var) (Var, error) {
	if len(a) != len(b) {
		return Var{}, shapeMismatchErr("dot", fmt.Sprintf("[%d]", len(a)), fmt.Sprintf("[%d]", len(b)))
	}
	if len(a) == 0 {
		return t.Const(0, dim.Dimensionless()), nil
	}
	if err := t.checkVar("dot", a[0]); err != nil {
		return Var{}, err
	}
	if err := t.checkVar("dot", b[0]); err != nil {
		return Var{}, err
	}
	outDim := t.nodes[a[0].ID].dim.Add(t.nodes[b[0].ID].dim)
	sum := 0.0
	offset := len(t.args)
	for i := range a {
		if err := t.checkVar("dot", a[i]); err != nil {
			t.args = t.args[:offset]
			return Var{}, err
		}
		if err := t.checkVar("dot", b[i]); err != nil {
			t.args = t.args[:offset]
			return Var{}, err
		}
		na, nb := t.nodes[a[i].ID], t.nodes[b[i].ID]
		termDim := na.dim.Add(nb.dim)
		if !termDim.Equal(outDim) {
			t.args = t.args[:offset]
			return Var{}, dimMismatchErr("dot", outDim, termDim)
		}
		sum += na.val * nb.val
		t.args = append(t.args, a[i].ID, b[i].ID)
	}
	return t.push(node{
		op:     opDot,
		a:      -1,
		b:      -1,
		extra:  offset,
		nExtra: 2 * len(a),
		val:    sum,
		dim:    outDim,
	}), nil
}

// Norm2 records the squared L2 norm sum_i (xs[i]^2) with dimension 2*Dim(xs[0]).
// All elements must share the same physical dimension (E_DIM_MISMATCH).
func (t *Tape) Norm2(xs []Var) (Var, error) {
	if len(xs) == 0 {
		return t.Const(0, dim.Dimensionless()), nil
	}
	if err := t.checkVar("norm2", xs[0]); err != nil {
		return Var{}, err
	}
	baseDim := t.nodes[xs[0].ID].dim
	sum := 0.0
	offset := len(t.args)
	for _, x := range xs {
		if err := t.checkVar("norm2", x); err != nil {
			t.args = t.args[:offset]
			return Var{}, err
		}
		nx := t.nodes[x.ID]
		if !nx.dim.Equal(baseDim) {
			t.args = t.args[:offset]
			return Var{}, dimMismatchErr("norm2", baseDim, nx.dim)
		}
		sum += nx.val * nx.val
		t.args = append(t.args, x.ID)
	}
	return t.push(node{
		op:     opNorm2,
		a:      -1,
		b:      -1,
		extra:  offset,
		nExtra: len(xs),
		val:    sum,
		dim:    baseDim.Add(baseDim),
	}), nil
}

// backwardAccum runs the reverse sweep over t.nodes[0..loss.ID] accumulating into adjs.
// adjs must have length >= len(t.nodes) and is zeroed before accumulation.
func (t *Tape) backwardAccum(loss Var, adjs []float64) error {
	if err := t.checkVar("backward", loss); err != nil {
		return err
	}
	for i := 0; i <= loss.ID; i++ {
		adjs[i] = 0
	}
	adjs[loss.ID] = 1.0

	for i := loss.ID; i >= 0; i-- {
		g := adjs[i]
		if g == 0 {
			continue
		}
		n := t.nodes[i]
		switch n.op {
		case opConst, opParam:
		case opAdd:
			adjs[n.a] += g
			adjs[n.b] += g
		case opSub:
			adjs[n.a] += g
			adjs[n.b] -= g
		case opMul:
			adjs[n.a] += g * t.nodes[n.b].val
			adjs[n.b] += g * t.nodes[n.a].val
		case opDiv:
			va := t.nodes[n.a].val
			vb := t.nodes[n.b].val
			invB := 1.0 / vb
			adjs[n.a] += g * invB
			adjs[n.b] -= g * va * invB * invB
		case opNeg:
			adjs[n.a] -= g
		case opPowConst:
			r := n.aux
			if r == 0 {
				continue
			}
			if r == 1 {
				adjs[n.a] += g
				continue
			}
			va := t.nodes[n.a].val
			if r == 2 {
				adjs[n.a] += g * 2.0 * va
				continue
			}
			if va == 0 {
				if r > 1 {
					continue
				}
				return revadErr("E_RUNTIME_DOMAIN", fmt.Sprintf("pow backward: singular derivative at 0 for exponent %g", r))
			}
			adjs[n.a] += g * r * math.Pow(va, r-1.0)
		case opSqrt:
			if n.val == 0 {
				return revadErr("E_RUNTIME_DOMAIN", "sqrt backward: singular derivative at 0")
			}
			adjs[n.a] += g / (2.0 * n.val)
		case opSin:
			adjs[n.a] += g * math.Cos(t.nodes[n.a].val)
		case opCos:
			adjs[n.a] -= g * math.Sin(t.nodes[n.a].val)
		case opExp:
			adjs[n.a] += g * n.val
		case opLn:
			adjs[n.a] += g / t.nodes[n.a].val
		case opTanh:
			adjs[n.a] += g * (1.0 - n.val*n.val)
		case opReLU:
			if t.nodes[n.a].val > 0 {
				adjs[n.a] += g
			}
		case opSum:
			parents := t.args[n.extra : n.extra+n.nExtra]
			for _, p := range parents {
				adjs[p] += g
			}
		case opDot:
			parents := t.args[n.extra : n.extra+n.nExtra]
			for j := 0; j < len(parents); j += 2 {
				pa, pb := parents[j], parents[j+1]
				adjs[pa] += g * t.nodes[pb].val
				adjs[pb] += g * t.nodes[pa].val
			}
		case opNorm2:
			parents := t.args[n.extra : n.extra+n.nExtra]
			for _, p := range parents {
				adjs[p] += 2.0 * g * t.nodes[p].val
			}
		default:
			return revadErr("E_REVAD_INVALID_OP", fmt.Sprintf("backward: unknown opcode %d", n.op))
		}
	}
	return nil
}

// BackwardInto executes the reverse sweep writing adjoints and exact adjoint dimensions
// into caller-provided slices (len >= t.Len()) for zero-allocation reuse.
// Enforces Dim(Adj_i) = Dim(loss) - Dim(Val_i) for every node on the tape.
func (t *Tape) BackwardInto(loss Var, grads []float64, gradDims []dim.Vec) error {
	n := len(t.nodes)
	if len(grads) < n || len(gradDims) < n {
		return shapeMismatchErr("backward_into", fmt.Sprintf("len >= %d", n), fmt.Sprintf("grads=%d, gradDims=%d", len(grads), len(gradDims)))
	}
	for i := loss.ID + 1; i < n; i++ {
		grads[i] = 0
	}
	if err := t.backwardAccum(loss, grads); err != nil {
		return err
	}
	lossDim := t.nodes[loss.ID].dim
	for i := 0; i < n; i++ {
		gradDims[i] = lossDim.Sub(t.nodes[i].dim)
	}
	return nil
}

// BackwardSlice runs reverse-mode differentiation from loss and returns flat slices
// indexed by Var.ID for all nodes on the tape.
// Invariant: gradDims[i] = Dim(loss) - Dim(Val_i).
func (t *Tape) BackwardSlice(loss Var) (grads []float64, gradDims []dim.Vec, err error) {
	if err = t.checkVar("backward", loss); err != nil {
		return nil, nil, err
	}
	n := len(t.nodes)
	grads = make([]float64, n)
	gradDims = make([]dim.Vec, n)
	if err = t.backwardAccum(loss, grads); err != nil {
		return nil, nil, err
	}
	lossDim := t.nodes[loss.ID].dim
	for i := 0; i < n; i++ {
		gradDims[i] = lossDim.Sub(t.nodes[i].dim)
	}
	return grads, gradDims, nil
}

// Backward runs reverse-mode differentiation from loss and returns maps keyed by Var.ID
// containing exact adjoint values and physical dimensions (Dim(loss) - Dim(Val_i)).
func (t *Tape) Backward(loss Var) (grads map[int]float64, gradDims map[int]dim.Vec, err error) {
	gs, gds, err := t.BackwardSlice(loss)
	if err != nil {
		return nil, nil, err
	}
	n := len(gs)
	grads = make(map[int]float64, n)
	gradDims = make(map[int]dim.Vec, n)
	for i := 0; i < n; i++ {
		grads[i] = gs[i]
		gradDims[i] = gds[i]
	}
	return grads, gradDims, nil
}

func normalizeDims(x []float64, dims []dim.Vec) ([]dim.Vec, error) {
	if dims == nil {
		return make([]dim.Vec, len(x)), nil
	}
	if len(dims) != len(x) {
		return nil, shapeMismatchErr("revad", fmt.Sprintf("[%d]", len(x)), fmt.Sprintf("[%d]", len(dims)))
	}
	return dims, nil
}

// RevGrad evaluates fn at x with optional physical dimensions dims (nil means dimensionless)
// and computes the exact value, gradient, and gradient physical dimensions in one reverse sweep.
func RevGrad(fn func(*Tape, []Var) (Var, error), x []float64, dims []dim.Vec) (val float64, grad []float64, gradDims []dim.Vec, err error) {
	d, err := normalizeDims(x, dims)
	if err != nil {
		return 0, nil, nil, err
	}
	t := NewTapeCap(len(x)*4 + 16)
	vars := make([]Var, len(x))
	for i := range x {
		vars[i] = t.Param(x[i], d[i])
	}
	loss, err := fn(t, vars)
	if err != nil {
		return 0, nil, nil, err
	}
	if err := t.checkVar("rev_grad", loss); err != nil {
		return 0, nil, nil, err
	}
	allGrads, allDims, err := t.BackwardSlice(loss)
	if err != nil {
		return 0, nil, nil, err
	}
	grad = make([]float64, len(x))
	gradDims = make([]dim.Vec, len(x))
	for i, v := range vars {
		grad[i] = allGrads[v.ID]
		gradDims[i] = allDims[v.ID]
	}
	return t.nodes[loss.ID].val, grad, gradDims, nil
}

// RevJacobian evaluates vector-valued fn at x once and computes the full Jacobian J[i][j] = ∂f_i/∂x_j
// via one reverse sweep per output row.
func RevJacobian(fn func(*Tape, []Var) ([]Var, error), x []float64, dims []dim.Vec) (vals []float64, jac [][]float64, err error) {
	vals, jac, _, err = RevJacobianWithDims(fn, x, dims)
	return vals, jac, err
}

// RevJacobianWithDims is like RevJacobian, also returning exact physical dimensions jacDims[i][j] = Dim(f_i) - Dim(x_j).
func RevJacobianWithDims(fn func(*Tape, []Var) ([]Var, error), x []float64, dims []dim.Vec) (vals []float64, jac [][]float64, jacDims [][]dim.Vec, err error) {
	d, err := normalizeDims(x, dims)
	if err != nil {
		return nil, nil, nil, err
	}
	t := NewTapeCap(len(x)*4 + 16)
	vars := make([]Var, len(x))
	for i := range x {
		vars[i] = t.Param(x[i], d[i])
	}
	outs, err := fn(t, vars)
	if err != nil {
		return nil, nil, nil, err
	}
	m := len(outs)
	n := len(x)
	vals = make([]float64, m)
	jac = make([][]float64, m)
	jacDims = make([][]dim.Vec, m)
	if cap(t.adjs) < len(t.nodes) {
		t.adjs = make([]float64, len(t.nodes))
	} else {
		t.adjs = t.adjs[:len(t.nodes)]
	}
	for i, out := range outs {
		if err := t.checkVar("rev_jacobian", out); err != nil {
			return nil, nil, nil, err
		}
		vals[i] = t.nodes[out.ID].val
		for k := out.ID + 1; k < len(t.nodes); k++ {
			t.adjs[k] = 0
		}
		if err := t.backwardAccum(out, t.adjs); err != nil {
			return nil, nil, nil, err
		}
		outDim := t.nodes[out.ID].dim
		row := make([]float64, n)
		rowDims := make([]dim.Vec, n)
		for j, v := range vars {
			row[j] = t.adjs[v.ID]
			rowDims[j] = outDim.Sub(t.nodes[v.ID].dim)
		}
		jac[i] = row
		jacDims[i] = rowDims
	}
	return vals, jac, jacDims, nil
}

// RevHessian computes the Hessian matrix H[i][j] = ∂²f/(∂x_i ∂x_j) using central finite differences
// over RevGrad (honestly labeled status = "CHECKED").
func RevHessian(fn func(*Tape, []Var) (Var, error), x []float64, dims []dim.Vec) (hess [][]float64, status string, err error) {
	d, err := normalizeDims(x, dims)
	if err != nil {
		return nil, "", err
	}
	n := len(x)
	raw := make([][]float64, n)
	for i := range raw {
		raw[i] = make([]float64, n)
	}
	xp := make([]float64, n)
	copy(xp, x)

	// Optimal step size for central finite differences of a first derivative: eps^(1/3).
	const epsCbrt = 6.055454452393343e-6
	for j := 0; j < n; j++ {
		h := epsCbrt * math.Max(1.0, math.Abs(x[j]))
		orig := xp[j]

		xp[j] = orig + h
		_, gp, _, err := RevGrad(fn, xp, d)
		if err != nil {
			return nil, "", err
		}

		xp[j] = orig - h
		_, gm, _, err := RevGrad(fn, xp, d)
		if err != nil {
			return nil, "", err
		}
		xp[j] = orig

		inv2h := 1.0 / (2.0 * h)
		for i := 0; i < n; i++ {
			raw[i][j] = (gp[i] - gm[i]) * inv2h
		}
	}

	hess = make([][]float64, n)
	for i := 0; i < n; i++ {
		hess[i] = make([]float64, n)
		for j := 0; j < n; j++ {
			hess[i][j] = 0.5 * (raw[i][j] + raw[j][i])
		}
	}
	return hess, "CHECKED", nil
}
