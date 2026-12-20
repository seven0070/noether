package rup

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLitHelpers(t *testing.T) {
	for v := 0; v < 10; v++ {
		pos := Lit(v, false)
		neg := Lit(v, true)
		if LitVar(pos) != v || LitNeg(pos) {
			t.Fatalf("pos lit mismatch for v=%d: got %d", v, pos)
		}
		if LitVar(neg) != v || !LitNeg(neg) {
			t.Fatalf("neg lit mismatch for v=%d: got %d", v, neg)
		}
		if Neg(pos) != neg || Neg(neg) != pos {
			t.Fatalf("Neg mismatch for v=%d", v)
		}
	}
}

func TestVerifyModel(t *testing.T) {
	orig := []Clause{
		{Lit(0, false), Lit(1, false)},
		{Lit(0, true), Lit(1, true)},
	}
	if err := VerifyModel(2, orig, []bool{true, false}); err != nil {
		t.Fatalf("expected valid model, got %v", err)
	}
	if err := VerifyModel(2, orig, []bool{false, false}); err == nil {
		t.Fatal("expected unsatisfied clause error")
	}
	if err := VerifyModel(2, orig, []bool{true}); err == nil {
		t.Fatal("expected short model error")
	}
	if err := VerifyModel(1, orig, []bool{true}); err == nil {
		t.Fatal("expected out-of-range literal error")
	}
	if err := VerifyModel(-1, nil, nil); err == nil {
		t.Fatal("expected negative numVars error")
	}
}

func TestVerifyUNSAT(t *testing.T) {
	a, b := Lit(0, false), Lit(1, false)
	na, nb := Neg(a), Neg(b)

	// Unsatisfiable 2-var formula: (a|b) & (a|!b) & (!a|b) & (!a|!b)
	orig := []Clause{{a, b}, {a, nb}, {na, b}, {na, nb}}
	trace := []Clause{{a}, {}}
	if err := VerifyUNSAT(2, orig, trace); err != nil {
		t.Fatalf("expected valid RUP proof, got %v", err)
	}

	// Deleting derived clause [a] must fail.
	if err := VerifyUNSAT(2, orig, []Clause{{}}); err == nil {
		t.Fatal("expected failure after deleting RUP clause [a]")
	}
	// Mutating derived clause [a] -> [b] is still RUP here; mutate to non-RUP [a, b] -> wait, [a,b] is in orig.
	// Missing empty clause must fail.
	if err := VerifyUNSAT(2, orig, []Clause{{a}}); err == nil {
		t.Fatal("expected failure when empty clause is missing")
	}
	// Out-of-range literals in orig and trace must fail.
	if err := VerifyUNSAT(2, []Clause{{Lit(2, false)}}, []Clause{{}}); err == nil {
		t.Fatal("expected out-of-range orig literal error")
	}
	if err := VerifyUNSAT(2, orig, []Clause{{Lit(2, false)}, {}}); err == nil {
		t.Fatal("expected out-of-range trace literal error")
	}
	// Negative numVars.
	if err := VerifyUNSAT(-1, nil, []Clause{{}}); err == nil {
		t.Fatal("expected negative numVars error")
	}
	// Empty clause in orig with [] in trace.
	if err := VerifyUNSAT(0, []Clause{{}}, []Clause{{}}); err != nil {
		t.Fatalf("expected valid proof for empty clause in orig: %v", err)
	}
	// Empty formula with numVars=0 must fail.
	if err := VerifyUNSAT(0, nil, []Clause{{}}); err == nil {
		t.Fatal("expected failure for empty formula")
	}
	// Duplicate literal unit propagation: (a|a) & (!a|!a) -> []
	dupOrig := []Clause{{a, a}, {na, na}}
	if err := VerifyUNSAT(1, dupOrig, []Clause{{}}); err != nil {
		t.Fatalf("expected duplicate literal contradiction to verify: %v", err)
	}
	// Duplicate literal in trace + tautology in trace.
	if err := VerifyUNSAT(2, orig, []Clause{{a, a}, {b, nb}, {}}); err != nil {
		t.Fatalf("expected valid proof with duplicate/tautology clause: %v", err)
	}
	// SAT formula must reject fake empty clause.
	satOrig := []Clause{{a, b}, {na}}
	if err := VerifyUNSAT(2, satOrig, []Clause{{b}, {}}); err == nil {
		t.Fatal("expected SAT formula to fail VerifyUNSAT")
	}
}

func TestRUPLineCountUnder150(t *testing.T) {
	entries, err := os.ReadDir(".")
	if err != nil {
		t.Fatalf("readdir: %v", err)
	}
	total := 0
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
			continue
		}
		data, err := os.ReadFile(filepath.Join(".", e.Name()))
		if err != nil {
			t.Fatalf("read %s: %v", e.Name(), err)
		}
		n := bytes.Count(data, []byte{'\n'})
		if len(data) > 0 && data[len(data)-1] != '\n' {
			n++
		}
		t.Logf("internal/sat/rup/%s: %d lines", e.Name(), n)
		total += n
	}
	if total >= 150 {
		t.Fatalf("internal/sat/rup total non-test LOC = %d, must be < 150", total)
	}
}
