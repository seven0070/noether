package value

import (
	"errors"
	"math"
	"math/big"
	"reflect"
	"strings"
	"sync"
	"testing"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/num"
	"noether/internal/tensor"
)

func TestV2ValueKindsAndMapKeyRejection(t *testing.T) {
	cr := ComplexRat(num.NewComplexRat(num.NewRat(1, 2), num.NewRat(-3, 4)))
	iv := ComplexIV(num.NewComplexIV(
		num.NewIntervalFromRat(num.NewRat(1, 1), 128),
		num.NewIntervalFromRat(num.NewRat(2, 1), 128),
	))
	cf := ComplexFloat64(1.5, -2.5)
	ts, err := tensor.New([]int{2, 2}, []float64{1, 2, 3, 4})
	if err != nil {
		t.Fatalf("tensor.New failed: %v", err)
	}
	tv := Tensor(ts)
	tp := TapeVar(7, 3, 2.5, dim.BaseSI(dim.L), "opaque-tape")

	cases := []struct {
		v    Value
		kind Kind
		str  string
	}{
		{cr, KindComplex, "Complex"},
		{iv, KindComplex, "Complex"},
		{cf, KindComplex, "Complex"},
		{tv, KindTensor, "Tensor"},
		{tp, KindTapeVar, "TapeVar"},
	}
	for _, tc := range cases {
		if tc.v.Kind() != tc.kind {
			t.Errorf("got kind %v, want %v", tc.v.Kind(), tc.kind)
		}
		if tc.v.Kind().String() != tc.str {
			t.Errorf("got Kind.String()=%q, want %q", tc.v.Kind().String(), tc.str)
		}
		if tc.v.String() == "" {
			t.Errorf("empty String() for %v", tc.kind)
		}
		if _, err := MapKey(tc.v); err == nil {
			t.Errorf("expected MapKey error for %s", tc.v.Kind())
		} else {
			var re *diag.RuntimeError
			if !errors.As(err, &re) || re.Diag.Code != "E_TYPE_MISMATCH" {
				t.Errorf("expected E_TYPE_MISMATCH for %s, got %v", tc.v.Kind(), err)
			}
		}
	}
}

func TestComplexValModesNoSilentCoercionAndTriBool(t *testing.T) {
	r1 := ComplexRat(num.NewComplexRat(num.NewRat(1, 2), num.NewRat(1, 1))).(ComplexVal)
	r2 := ComplexRat(num.NewComplexRat(num.NewRat(2, 4), num.NewRat(3, 3))).(ComplexVal)
	r3 := ComplexRat(num.NewComplexRat(num.NewRat(1, 2), num.NewRat(2, 1))).(ComplexVal)

	if tb, err := r1.Equal(r2); err != nil || tb != num.TriTrue {
		t.Fatalf("expected r1 == r2 TriTrue, got %v, %v", tb, err)
	}
	if tb, err := r1.Equal(r3); err != nil || tb != num.TriFalse {
		t.Fatalf("expected r1 == r3 TriFalse, got %v, %v", tb, err)
	}
	if eq, err := Equal(r1, r2); err != nil || !eq {
		t.Fatalf("expected Equal(r1, r2) true, got %v, %v", eq, err)
	}
	if eq, err := Equal(r1, r3); err != nil || eq {
		t.Fatalf("expected Equal(r1, r3) false, got %v, %v", eq, err)
	}

	// Nil ComplexRat normalizes to 0+0i.
	rNil := ComplexRat(nil).(ComplexVal)
	rZero := ComplexRat(num.NewComplexRat(num.NewRat(0, 1), num.NewRat(0, 1))).(ComplexVal)
	if tb, err := rNil.Equal(rZero); err != nil || tb != num.TriTrue {
		t.Fatalf("expected nil ComplexRat == 0, got %v, %v", tb, err)
	}

	// Certified ComplexIV TriBool equality: point equal, disjoint, overlapping.
	pt1 := ComplexIV(num.NewComplexIV(
		num.NewIntervalFromInt(num.NewInt(1), 128),
		num.NewIntervalFromInt(num.NewInt(2), 128),
	)).(ComplexVal)
	pt2 := ComplexIV(num.NewComplexIV(
		num.NewIntervalFromInt(num.NewInt(1), 128),
		num.NewIntervalFromInt(num.NewInt(2), 128),
	)).(ComplexVal)
	mustIV := func(lo, hi *big.Rat) *num.Interval {
		t.Helper()
		iv, err := num.NewIntervalFromEndpoints(lo, hi, 128)
		if err != nil {
			t.Fatalf("NewIntervalFromEndpoints: %v", err)
		}
		return iv
	}
	wide := ComplexIV(num.NewComplexIV(
		mustIV(big.NewRat(1, 2), big.NewRat(3, 2)),
		mustIV(big.NewRat(3, 2), big.NewRat(5, 2)),
	)).(ComplexVal)
	disjoint := ComplexIV(num.NewComplexIV(
		mustIV(big.NewRat(5, 1), big.NewRat(6, 1)),
		mustIV(big.NewRat(3, 2), big.NewRat(5, 2)),
	)).(ComplexVal)

	if tb, err := pt1.Equal(pt2); err != nil || tb != num.TriTrue {
		t.Fatalf("expected pt1 == pt2 TriTrue, got %v, %v", tb, err)
	}
	if tb, err := pt1.Equal(wide); err != nil || tb != num.TriUnknown {
		t.Fatalf("expected pt1 == wide TriUnknown, got %v, %v", tb, err)
	}
	if tb, err := pt1.Equal(disjoint); err != nil || tb != num.TriFalse {
		t.Fatalf("expected pt1 == disjoint TriFalse, got %v, %v", tb, err)
	}
	if tb, err := EqualTri(pt1, wide); err != nil || tb != num.TriUnknown {
		t.Fatalf("expected EqualTri(pt1, wide) TriUnknown, got %v, %v", tb, err)
	}
	if tb, err := EqualTri(pt1, pt2); err != nil || tb != num.TriTrue {
		t.Fatalf("expected EqualTri(pt1, pt2) TriTrue, got %v, %v", tb, err)
	}
	// Package-level Equal must refuse coercing ComplexIV TriBool -> bool.
	if _, err := Equal(pt1, pt2); err == nil {
		t.Fatal("expected E_INTERVAL_COERCE for Equal(ComplexIV, ComplexIV)")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_INTERVAL_COERCE" {
			t.Fatalf("expected E_INTERVAL_COERCE, got %v", err)
		}
	}

	// ComplexFloat equality.
	f1 := ComplexFloat64(0.5, 1.0).(ComplexVal)
	f2 := ComplexFloat(num.NewComplexFloat(0.5, 1.0)).(ComplexVal)
	if tb, err := f1.Equal(f2); err != nil || tb != num.TriTrue {
		t.Fatalf("expected f1 == f2 TriTrue, got %v, %v", tb, err)
	}

	// No silent coercions across modes.
	crossCases := []struct {
		a, b     ComplexVal
		wantCode string
	}{
		{r1, f1, "E_PROMO_UNCERTIFIED"},
		{f1, r1, "E_PROMO_UNCERTIFIED"},
		{pt1, f1, "E_PROMO_UNCERTIFIED"},
		{f1, pt1, "E_PROMO_UNCERTIFIED"},
		{r1, pt1, "E_INTERVAL_COERCE"},
		{pt1, r1, "E_INTERVAL_COERCE"},
	}
	for _, tc := range crossCases {
		if _, err := tc.a.Equal(tc.b); err == nil {
			t.Fatalf("expected %s for %s vs %s", tc.wantCode, tc.a.Mode, tc.b.Mode)
		} else {
			var re *diag.RuntimeError
			if !errors.As(err, &re) || re.Diag.Code != tc.wantCode {
				t.Fatalf("got %v, want %s", err, tc.wantCode)
			}
		}
		if _, err := Equal(tc.a, tc.b); err == nil {
			t.Fatalf("expected Equal %s for %s vs %s", tc.wantCode, tc.a.Mode, tc.b.Mode)
		} else {
			var re *diag.RuntimeError
			if !errors.As(err, &re) || re.Diag.Code != tc.wantCode {
				t.Fatalf("Equal got %v, want %s", err, tc.wantCode)
			}
		}
		if _, err := EqualTri(tc.a, tc.b); err == nil {
			t.Fatalf("expected EqualTri %s for %s vs %s", tc.wantCode, tc.a.Mode, tc.b.Mode)
		}
	}

	// ComplexVal vs IntervalVal must return E_INTERVAL_COERCE.
	if _, err := Equal(r1, Interval(num.NewIntervalFromInt(num.NewInt(1), 128))); err == nil {
		t.Fatal("expected E_INTERVAL_COERCE for ComplexVal vs IntervalVal")
	}
}

func TestTensorValAndTapeVarVal(t *testing.T) {
	dLen := dim.BaseSI(dim.L)
	dTime := dim.BaseSI(dim.T)

	a, err := tensor.New([]int{2, 2}, []float64{1, 2, 3, 4}, dLen)
	if err != nil {
		t.Fatalf("tensor.New a: %v", err)
	}
	aT, err := a.Transpose()
	if err != nil {
		t.Fatalf("Transpose: %v", err)
	}
	b, err := tensor.New([]int{2, 2}, []float64{1, 3, 2, 4}, dLen)
	if err != nil {
		t.Fatalf("tensor.New b: %v", err)
	}
	// Non-contiguous transposed tensor equals contiguous tensor with matching elements.
	if eq, err := Equal(Tensor(aT), Tensor(b)); err != nil || !eq {
		t.Fatalf("expected transposed tensor == contiguous tensor, got %v, %v", eq, err)
	}

	// Different shape -> false, nil.
	c, _ := tensor.New([]int{4}, []float64{1, 3, 2, 4}, dLen)
	if eq, err := Equal(Tensor(b), Tensor(c)); err != nil || eq {
		t.Fatalf("expected shape mismatch -> false, nil; got %v, %v", eq, err)
	}

	// Uniform dim mismatch -> E_DIM_MISMATCH with DimDiff.
	d, _ := tensor.New([]int{2, 2}, []float64{1, 3, 2, 4}, dTime)
	if _, err := Equal(Tensor(b), Tensor(d)); err == nil {
		t.Fatal("expected E_DIM_MISMATCH for tensors")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_DIM_MISMATCH" || len(re.Diag.DimDiff) == 0 {
			t.Fatalf("expected E_DIM_MISMATCH with DimDiff, got %v", err)
		}
	}

	// Heterogeneous dim mismatch -> E_DIM_MISMATCH.
	h1, _ := tensor.NewWithDims([]int{2}, []float64{1, 2}, []dim.Vec{dLen, dTime})
	h2, _ := tensor.NewWithDims([]int{2}, []float64{1, 2}, []dim.Vec{dLen, dLen})
	if _, err := Equal(Tensor(h1), Tensor(h2)); err == nil {
		t.Fatal("expected E_DIM_MISMATCH for heterogeneous tensors")
	}

	// Nil tensor handling & truncation in String().
	if eq, err := Equal(Tensor(nil), Tensor(nil)); err != nil || !eq {
		t.Fatalf("expected nil == nil true, got %v, %v", eq, err)
	}
	if eq, err := Equal(Tensor(nil), Tensor(a)); err != nil || eq {
		t.Fatalf("expected nil == non-nil false, got %v, %v", eq, err)
	}
	bigT, _ := tensor.Zeros([]int{20})
	if s := Tensor(bigT).String(); !strings.Contains(s, "... (+4)") {
		t.Fatalf("expected truncated tensor repr, got %q", s)
	}

	// TapeVarVal equality and dimension guard.
	v1 := TapeVar(1, 0, 3.0, dLen, struct{}{})
	v2 := TapeVar(1, 0, 3.0, dLen, struct{}{})
	v3 := TapeVar(1, 1, 3.0, dLen, struct{}{})
	v4 := TapeVar(1, 0, 3.0, dTime, struct{}{})
	if eq, err := Equal(v1, v2); err != nil || !eq {
		t.Fatalf("expected v1 == v2 true, got %v, %v", eq, err)
	}
	if eq, err := Equal(v1, v3); err != nil || eq {
		t.Fatalf("expected v1 == v3 false, got %v, %v", eq, err)
	}
	if _, err := Equal(v1, v4); err == nil {
		t.Fatal("expected E_DIM_MISMATCH for TapeVarVal")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_DIM_MISMATCH" {
			t.Fatalf("expected E_DIM_MISMATCH, got %v", err)
		}
	}
	if s := v1.String(); !strings.Contains(s, "TapeVar(#0=3") {
		t.Fatalf("unexpected TapeVar String(): %q", s)
	}
}

func TestEnvSnapshotIsolationAndRaceSafety(t *testing.T) {
	root := NewEnv(nil)
	root.DefineConst("C", Int64(42))
	root.DefineLet("x", Int64(10), true)

	m := NewMapVal()
	m.SetString("k", Int64(1))
	root.DefineLet("m", m, false)

	ts, _ := tensor.New([]int{2}, []float64{5, 6})
	root.DefineLet("t", Tensor(ts), false)
	root.DefineLet("qty", QtyVal{Mag: Int64(10), Dim: dim.BaseSI(dim.L), Unit: "m", DisplayScale: big.NewRat(1, 1)}, false)

	child := NewEnv(root)
	child.DefineLet("x", Int64(99), false) // shadow mutable x with immutable x
	child.DefineLet("y", Int64(20), true)

	// Recursive closure referencing child env.
	recFn := &FnVal{Name: "rec", Params: []string{"n"}, Closure: child}
	child.DefineConst("rec", recFn)

	if !root.HasMutBinding("x") {
		t.Fatal("expected root.HasMutBinding(x) == true")
	}
	if child.HasMutBinding("x") {
		t.Fatal("expected child.HasMutBinding(x) == false due to shadowing")
	}
	if !child.HasMutBinding("y") {
		t.Fatal("expected child.HasMutBinding(y) == true")
	}
	if child.HasMutBinding("C") {
		t.Fatal("expected const C not mutable")
	}

	snap := child.Snapshot()
	if !snap.IsFrozen() || !snap.Parent.IsFrozen() {
		t.Fatal("expected snapshot chain to be frozen")
	}
	if !snap.HasMutBinding("y") || !snap.Parent.HasMutBinding("x") {
		t.Fatal("expected snapshot to preserve Binding.Mutable metadata")
	}

	// Mutating original root/containers must not affect snapshot.
	if err := root.Assign("x", Int64(777), diag.Span{}); err != nil {
		t.Fatalf("root.Assign failed: %v", err)
	}
	if err := child.Assign("y", Int64(888), diag.Span{}); err != nil {
		t.Fatalf("child.Assign failed: %v", err)
	}
	m.SetString("k", Int64(999))
	_ = ts.Set(100, 0)

	if v, ok := snap.Lookup("y"); !ok || v.String() != "20" {
		t.Fatalf("snapshot y mutated: got %v %v", v, ok)
	}
	if v, ok := snap.Parent.Lookup("x"); !ok || v.String() != "10" {
		t.Fatalf("snapshot parent x mutated: got %v %v", v, ok)
	}
	snapMVal, _ := snap.Lookup("m")
	if kv, ok := snapMVal.(*MapVal).GetString("k"); !ok || kv.String() != "1" {
		t.Fatalf("snapshot map mutated: got %v %v", kv, ok)
	}
	snapTVal, _ := snap.Lookup("t")
	if got, _ := snapTVal.(TensorVal).T.At(0); got != 5 {
		t.Fatalf("snapshot tensor mutated: got %v, want 5", got)
	}

	// Assigning through snapshot must fail with E_IMMUTABLE.
	if err := snap.Assign("y", Int64(1), diag.Span{}); err == nil {
		t.Fatal("expected E_IMMUTABLE assigning to snapshot binding")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_IMMUTABLE" {
			t.Fatalf("expected E_IMMUTABLE, got %v", err)
		}
	}

	// Recursive closure inside snapshot points to snapshot env (not original child).
	snapRecVal, _ := snap.Lookup("rec")
	snapRec := snapRecVal.(*FnVal)
	if snapRec == recFn || snapRec.Closure != snap {
		t.Fatalf("expected recursive closure to be memo-cloned onto snapshot env")
	}

	// Parallel workers reading snap and mutating their own child scopes: -race clean.
	const workers = 8
	var wg sync.WaitGroup
	errs := make([]error, workers)
	outs := make([]int64, workers)
	for i := 0; i < workers; i++ {
		i := i
		wg.Add(1)
		go func() {
			defer wg.Done()
			var ws *Env
			if i%2 == 0 {
				ws = snap
			} else {
				ws = snap.Snapshot()
			}
			local := NewEnv(ws)
			local.DefineLet("acc", Int64(int64(i)), true)
			for j := 0; j < 200; j++ {
				cur, _ := local.Lookup("acc")
				y, _ := local.Lookup("y")
				next := cur.(IntVal).V.V.Int64() + y.(IntVal).V.V.Int64()
				if err := local.Assign("acc", Int64(next), diag.Span{}); err != nil {
					errs[i] = err
					return
				}
			}
			// Lookup inside cloned closure env too.
			rf, _ := local.Lookup("rec")
			if _, ok := rf.(*FnVal).Closure.Lookup("x"); !ok {
				errs[i] = errors.New("missing x in cloned closure")
				return
			}
			acc, _ := local.Lookup("acc")
			outs[i] = acc.(IntVal).V.V.Int64()
		}()
	}
	wg.Wait()
	for i := 0; i < workers; i++ {
		if errs[i] != nil {
			t.Fatalf("worker %d failed: %v", i, errs[i])
		}
		want := int64(i) + 200*20
		if outs[i] != want {
			t.Fatalf("worker %d got %d, want %d", i, outs[i], want)
		}
	}
}

func TestClosureMutCaptureGuard(t *testing.T) {
	env := NewEnv(nil)
	env.DefineLet("imm", Int64(2), false)
	env.DefineLet("mut_acc", Int64(0), true)
	env.DefineLet("mut_arr", List([]Value{Int64(0)}), true)

	// Pure closure referencing only param + immutable outer binding.
	pureFn := &FnVal{
		Name:     "pure",
		Params:   []string{"x"},
		IsLambda: true,
		Closure:  env,
		ExprBody: &ast.BinaryExpr{
			Op:    "+",
			Left:  &ast.IdentExpr{Name: "x"},
			Right: &ast.IdentExpr{Name: "imm"},
		},
	}
	if err := CheckParCapture(pureFn, diag.Span{}); err != nil {
		t.Fatalf("expected pure closure allowed, got %v", err)
	}
	if got := ClosureFreeVars(pureFn); !reflect.DeepEqual(got, []string{"imm"}) {
		t.Fatalf("ClosureFreeVars got %v, want [imm]", got)
	}

	// Closure assigning to outer `let mut mut_acc` and indexing `mut_arr[0] = x`.
	badFn := &FnVal{
		Params:   []string{"x"},
		IsLambda: true,
		Closure:  env,
		BlockBody: &ast.Block{
			Stmts: []ast.Stmt{
				&ast.AssignStmt{
					Target: &ast.IdentExpr{Name: "mut_acc"},
					Value: &ast.BinaryExpr{
						Op:    "+",
						Left:  &ast.IdentExpr{Name: "mut_acc"},
						Right: &ast.IdentExpr{Name: "x"},
					},
				},
				&ast.AssignStmt{
					Target: &ast.IndexExpr{
						Target: &ast.IdentExpr{Name: "mut_arr"},
						Index:  &ast.IntLit{Raw: "0"},
					},
					Value: &ast.IdentExpr{Name: "x"},
				},
			},
			Tail: &ast.IdentExpr{Name: "x"},
		},
	}
	if err := CheckParCapture(badFn, diag.Span{Line: 5, Col: 2}); err == nil {
		t.Fatal("expected E_PAR_MUTABLE_CAPTURE")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_PAR_MUTABLE_CAPTURE" {
			t.Fatalf("expected E_PAR_MUTABLE_CAPTURE, got %v", err)
		}
	}
	if got := ClosureMutCaptures(badFn); !reflect.DeepEqual(got, []string{"mut_acc", "mut_arr"}) {
		t.Fatalf("ClosureMutCaptures got %v, want [mut_acc mut_arr]", got)
	}

	// Shadowed local `let mut mut_acc = x` must NOT be flagged.
	shadowFn := &FnVal{
		Params:   []string{"x"},
		IsLambda: true,
		Closure:  env,
		BlockBody: &ast.Block{
			Stmts: []ast.Stmt{
				&ast.LetDecl{Mutable: true, Name: "mut_acc", Value: &ast.IdentExpr{Name: "x"}},
				&ast.AssignStmt{
					Target: &ast.IdentExpr{Name: "mut_acc"},
					Value:  &ast.BinaryExpr{Op: "+", Left: &ast.IdentExpr{Name: "mut_acc"}, Right: &ast.IntLit{Raw: "1"}},
				},
			},
			Tail: &ast.IdentExpr{Name: "mut_acc"},
		},
	}
	if err := CheckParCapture(shadowFn, diag.Span{}); err != nil {
		t.Fatalf("expected locally shadowed mut allowed, got %v", err)
	}
}

func TestMeterFastOpsFlushMergeAndOOM(t *testing.T) {
	m1 := NewMeter(1000)
	m1.CountOpFast(OpAdd)
	m1.CountOpFast(OpAdd)
	m1.CountOpFast(OpMul)
	m1.CountOpFast(OpCmp)
	m1.CountOpFast(OpSat)
	m1.CountOpFast(OpSim)
	m1.CountOpFast(OpSym)
	m1.CountOpFast(OpCall)
	m1.CountOpFast(OpIndex)
	m1.CountOpFast(OpSub)
	m1.CountOpFast(OpDiv)
	m1.CountOpFast(OpMod)
	m1.CountOpFast(OpPow)
	m1.CountOpFast(OpCount) // out-of-range ignored safely
	m1.CountOp("custom")

	// Before FlushOps, map must not contain fast counters.
	if m1.Ops["+"] != 0 {
		t.Fatalf("expected Ops[+] == 0 before FlushOps, got %d", m1.Ops["+"])
	}
	if m1.OpCounts[OpAdd] != 2 {
		t.Fatalf("expected OpCounts[OpAdd] == 2, got %d", m1.OpCounts[OpAdd])
	}

	m2 := NewMeter(1000)
	m2.Steps = 10
	m2.AllocBytes = 64
	m2.CountOpFast(OpAdd)
	m2.CountOpFast(OpAdd)
	m2.CountOpFast(OpAdd)
	m2.CountOp("cmp")
	m2.CountOp("custom")

	m1.MergeMeter(m2)
	if m1.Steps != 10 || m1.AllocBytes != 64 {
		t.Fatalf("unexpected merged Steps=%d AllocBytes=%d", m1.Steps, m1.AllocBytes)
	}
	if m1.OpCounts[OpAdd] != 5 {
		t.Fatalf("expected merged OpCounts[OpAdd] == 5, got %d", m1.OpCounts[OpAdd])
	}

	m1.FlushOps()
	if m1.OpCounts != ([OpCount]int64{}) {
		t.Fatalf("expected OpCounts zeroed after FlushOps, got %v", m1.OpCounts)
	}
	wantOps := map[string]int64{
		"+":      5,
		"-":      1,
		"*":      1,
		"/":      1,
		"%":      1,
		"^":      1,
		"cmp":    2,
		"call":   1,
		"index":  1,
		"sat":    1,
		"sim":    1,
		"sym":    1,
		"custom": 2,
	}
	if !reflect.DeepEqual(m1.Ops, wantOps) {
		t.Fatalf("Ops mismatch:\ngot:  %v\nwant: %v", m1.Ops, wantOps)
	}

	// Allocation budget check -> E_OOM.
	m1.MaxAllocBytes = 100
	if err := m1.AddAlloc(36, diag.Span{}); err != nil {
		t.Fatalf("expected allocation at limit to succeed, got %v", err)
	}
	if err := m1.AddAlloc(1, diag.Span{Line: 9}); err == nil {
		t.Fatal("expected E_OOM exceeding MaxAllocBytes")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_OOM" {
			t.Fatalf("expected E_OOM, got %v", err)
		}
	}
	if err := m1.AddAlloc(math.MaxInt64, diag.Span{}); err == nil {
		t.Fatal("expected E_OOM on overflow")
	}

	// Reset clears counters while preserving limits.
	m1.Reset()
	if m1.Steps != 0 || m1.AllocBytes != 0 || len(m1.Ops) != 0 || m1.OpCounts != ([OpCount]int64{}) {
		t.Fatalf("Reset did not zero counters")
	}
	if m1.MaxSteps != 1000 || m1.MaxAllocBytes != 100 {
		t.Fatalf("Reset altered limits: MaxSteps=%d MaxAllocBytes=%d", m1.MaxSteps, m1.MaxAllocBytes)
	}
}

func TestV2ParRecursiveMutableCapture(t *testing.T) {
	innerEnv := NewEnv(nil)
	innerEnv.DefineLet("secret", Int64(0), true)
	innerFn := &FnVal{
		Name:     "<inner>",
		IsLambda: true,
		ExprBody: &ast.IdentExpr{Name: "secret"},
		Closure:  innerEnv,
	}

	makeOuter := func(bindingName string, val Value) *FnVal {
		env := NewEnv(nil)
		env.DefineLet(bindingName, val, false)
		return &FnVal{
			Name:     "<outer>",
			IsLambda: true,
			ExprBody: &ast.IdentExpr{Name: bindingName},
			Closure:  env,
		}
	}

	mv := NewMapVal()
	mv.SetString("f", innerFn)
	rv := NewRecordVal("Box", map[string]Value{"f": innerFn}, []string{"f"})
	av := &ADTVal{TypeName: "Wrap", Variant: "Some", Fields: []Value{innerFn}}

	cases := []struct {
		name string
		val  Value
	}{
		{"fn_val", innerFn},
		{"list_val", List([]Value{innerFn})},
		{"tuple_val", Tuple([]Value{Int64(1), innerFn})},
		{"map_val", mv},
		{"record_val", rv},
		{"adt_val", av},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			outer := makeOuter("cap", tc.val)
			err := CheckParCapture(outer, diag.Span{})
			if err == nil {
				t.Fatalf("expected E_PAR_MUTABLE_CAPTURE for %s, got nil", tc.name)
			}
			var re *diag.RuntimeError
			if !errors.As(err, &re) || re.Diag.Code != "E_PAR_MUTABLE_CAPTURE" {
				t.Fatalf("expected E_PAR_MUTABLE_CAPTURE for %s, got %v", tc.name, err)
			}
			if !strings.Contains(re.Diag.Message, "secret") {
				t.Fatalf("expected captured name 'secret' in error message, got %q", re.Diag.Message)
			}
		})
	}

	// Self-referential env/closure cycle must terminate without stack overflow and allow pure capture.
	pureEnv := NewEnv(nil)
	pureEnv.DefineLet("k", Int64(7), false)
	pureFn := &FnVal{
		Name:     "rec",
		ExprBody: &ast.CallExpr{Callee: &ast.IdentExpr{Name: "rec"}, Args: []ast.Expr{&ast.IdentExpr{Name: "k"}}},
		Closure:  pureEnv,
	}
	pureEnv.DefineConst("rec", pureFn)
	if err := CheckParCapture(pureFn, diag.Span{}); err != nil {
		t.Fatalf("expected pure cyclic closure to pass CheckParCapture, got %v", err)
	}
}
