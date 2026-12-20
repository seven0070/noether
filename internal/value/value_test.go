package value

import (
	"errors"
	"math/big"
	"testing"

	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/num"
)

func TestAllValueKinds(t *testing.T) {
	m := NewMapVal()
	if err := m.SetEntry(String("a"), Int64(1)); err != nil {
		t.Fatalf("SetEntry failed: %v", err)
	}
	rec := NewRecordVal("Point", map[string]Value{"x": Int64(1), "y": Int64(2)}, []string{"x", "y"})
	adt := &ADTVal{TypeName: "Option", Variant: "Some", Fields: []Value{Int64(42)}}
	fn := &FnVal{Name: "f", Params: []string{"x"}}
	bi := &BuiltinVal{Name: "abs"}
	cert := CertObl(&kernel.Obligation{ID: "ob1", Rule: kernel.RulePolyEq, Status: kernel.StatusProved})

	cases := []struct {
		v    Value
		kind Kind
	}{
		{Unit(), KindUnit},
		{Bool(true), KindBool},
		{Int64(7), KindInt},
		{Rat64(1, 3), KindRat},
		{Float(3.14), KindFloat},
		{Interval(&num.Interval{}), KindInterval},
		{Qty(Int64(5), dim.Dimensionless(), "m"), KindQty},
		{DualVal{Val: Int64(1), Deriv: Int64(1)}, KindDual},
		{SymVal{}, KindSym},
		{String("hi"), KindString},
		{List([]Value{Int64(1)}), KindList},
		{Tuple([]Value{Int64(1), Int64(2)}), KindTuple},
		{m, KindMap},
		{rec, KindRecord},
		{adt, KindADT},
		{fn, KindFn},
		{bi, KindBuiltin},
		{cert, KindCert},
		{Status(kernel.StatusProved), KindStatus},
	}

	for _, tc := range cases {
		if tc.v.Kind() != tc.kind {
			t.Errorf("got kind %v, want %v", tc.v.Kind(), tc.kind)
		}
		if tc.v.String() == "" {
			t.Errorf("empty String() for kind %v", tc.kind)
		}
	}
}

func TestEnvScopingAndImmutability(t *testing.T) {
	root := NewEnv(nil)
	root.DefineConst("PI_APPROX", Rat64(22, 7))
	root.DefineLet("x", Int64(10), false)
	root.DefineLet("y", Int64(20), true)

	child := NewEnv(root)
	child.DefineLet("x", Int64(99), false) // shadow

	if v, ok := child.Lookup("x"); !ok || v.String() != "99" {
		t.Fatalf("expected shadowed x=99, got %v %v", v, ok)
	}
	if v, ok := root.Lookup("x"); !ok || v.String() != "10" {
		t.Fatalf("expected root x=10, got %v %v", v, ok)
	}

	// Immutable assignment must fail with E_IMMUTABLE
	if err := root.Assign("x", Int64(11), diag.Span{Line: 1, Col: 1}); err == nil {
		t.Fatal("expected E_IMMUTABLE for x")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_IMMUTABLE" {
			t.Fatalf("expected E_IMMUTABLE, got %v", err)
		}
	}

	// Const assignment must fail with E_IMMUTABLE
	if err := child.Assign("PI_APPROX", Int64(3), diag.Span{}); err == nil {
		t.Fatal("expected E_IMMUTABLE for const")
	}

	// Mutable assignment succeeds across scopes
	if err := child.Assign("y", Int64(25), diag.Span{}); err != nil {
		t.Fatalf("unexpected error assigning mut y: %v", err)
	}
	if v, ok := root.Lookup("y"); !ok || v.String() != "25" {
		t.Fatalf("expected root y=25, got %v %v", v, ok)
	}

	// Undefined assignment fails with E_UNDEFINED
	if err := child.Assign("nope", Int64(1), diag.Span{}); err == nil {
		t.Fatal("expected E_UNDEFINED")
	} else {
		var re *diag.RuntimeError
		if !errors.As(err, &re) || re.Diag.Code != "E_UNDEFINED" {
			t.Fatalf("expected E_UNDEFINED, got %v", err)
		}
	}
}

func TestMeterStepLimit(t *testing.T) {
	m := NewMeter(3)
	span := diag.Span{File: "t.noe", Line: 1, Col: 1}
	for i := 0; i < 3; i++ {
		if err := m.Step(span); err != nil {
			t.Fatalf("step %d failed unexpectedly: %v", i+1, err)
		}
		m.CountOp("cmp")
	}
	if m.Ops["cmp"] != 3 {
		t.Fatalf("got cmp=%d, want 3", m.Ops["cmp"])
	}
	err := m.Step(span)
	var re *diag.RuntimeError
	if !errors.As(err, &re) || re.Diag.Code != "E_STEP_LIMIT" {
		t.Fatalf("expected E_STEP_LIMIT, got %v", err)
	}
}

func TestEqualAndMapKeySoundness(t *testing.T) {
	// Exact Int == Rat
	eq, err := Equal(Int64(2), Rat64(4, 2))
	if err != nil || !eq {
		t.Fatalf("expected 2 == 4/2, got %v, %v", eq, err)
	}

	// Big Int == Rat
	b := new(big.Int).Lsh(big.NewInt(1), 100)
	eq, err = Equal(IntBig(b), RatBig(new(big.Rat).SetInt(b)))
	if err != nil || !eq {
		t.Fatalf("expected large Int == Rat, got %v, %v", eq, err)
	}

	// Float vs Rat forbidden silently
	if _, err := Equal(Float(0.5), Rat64(1, 2)); err == nil {
		t.Fatal("expected E_PROMO_UNCERTIFIED comparing Float and Rat")
	}

	// Interval comparison forbidden silently
	if _, err := Equal(Interval(&num.Interval{}), Interval(&num.Interval{})); err == nil {
		t.Fatal("expected E_INTERVAL_COERCE comparing Intervals")
	}

	// Disallowed map keys
	for _, bad := range []Value{Float(1.0), Interval(&num.Interval{}), SymVal{}, &FnVal{}} {
		if _, err := MapKey(bad); err == nil {
			t.Fatalf("expected MapKey error for %s", bad.Kind())
		}
	}
}
