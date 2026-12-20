package diag

import (
	"strings"
	"testing"
)

func TestBagOperationsAndMerge(t *testing.T) {
	b1 := &Bag{}
	if b1.HasErrors() {
		t.Fatal("empty bag should not have errors")
	}

	b1.Warn("W_VC_RUNTIME_GUARD", Span{File: "a.noe", Line: 2, Col: 1, EndCol: 5}, "runtime guard inserted")
	if b1.HasErrors() {
		t.Fatal("warning-only bag should not report HasErrors")
	}

	b2 := &Bag{}
	b2.Error("E_DIM_MISMATCH", Span{File: "a.noe", Line: 3, Col: 5, EndCol: 10}, "incompatible dimensions")
	b2.Note("N_INFO", Span{File: "a.noe", Line: 3, Col: 5, EndCol: 10}, "context")

	b1.Merge(nil)
	b1.Merge(b2)

	if len(b1.Items) != 3 {
		t.Fatalf("expected 3 diagnostics, got %d", len(b1.Items))
	}
	if !b1.HasErrors() {
		t.Fatal("expected HasErrors after merging error diagnostic")
	}

	var nilBag *Bag
	nilBag.Merge(b1) // must not panic
	if nilBag.HasErrors() {
		t.Fatal("nil bag should not report HasErrors")
	}
	if got := nilBag.Render(nil); got != "" {
		t.Fatalf("nil bag render should be empty, got %q", got)
	}
}

func TestBagRenderRichSnippet(t *testing.T) {
	src := "let x = 1.0 [m]\nlet y = x + 2.0 [s]\n"
	b := &Bag{}
	b.Add(Diagnostic{
		Code:           "E_DIM_MISMATCH",
		Severity:       "error",
		Span:           Span{File: "phys.noe", Line: 2, Col: 9, EndCol: 20},
		Message:        "cannot add m and s",
		Expected:       "m",
		Actual:         "s",
		DimDiff:        map[string]string{"L": "+1", "T": "-1"},
		Counterexample: map[string]string{"x": "1", "y": "2"},
		ProofStatus:    "UNKNOWN",
		Hint:           "convert units before adding",
	})

	rendered := b.Render(map[string]string{"phys.noe": src})
	checks := []string{
		"error[E_DIM_MISMATCH]: cannot add m and s",
		"--> phys.noe:2:9",
		"2 | let y = x + 2.0 [s]",
		"^^^^^^^^^^^",
		"expected: m",
		"actual:   s",
		"proof_status: UNKNOWN",
		"dim_diff: {L: +1, T: -1}",
		"counterexample: {x = 1, y = 2}",
		"hint: convert units before adding",
	}
	for _, want := range checks {
		if !strings.Contains(rendered, want) {
			t.Errorf("rendered diagnostic missing %q\nfull output:\n%s", want, rendered)
		}
	}
}

func TestBagRenderUnicodeCaretAlignment(t *testing.T) {
	src := "let p = ∀ x ≠ 0\n"
	b := &Bag{}
	// Column 13 is '≠' (1-indexed rune col)
	b.Error("E_TEST", Span{File: "u.noe", Line: 1, Col: 13, EndCol: 14}, "unicode col check")
	rendered := b.Render(map[string]string{"u.noe": src})
	wantCaret := "   |             ^\n"
	if !strings.Contains(rendered, wantCaret) {
		t.Fatalf("expected caret aligned at rune col 13 (%q)\ngot:\n%s", wantCaret, rendered)
	}
}

func TestRuntimeError(t *testing.T) {
	err := &RuntimeError{
		Diag: Diagnostic{
			Code:     "E_RUNTIME_DIV_ZERO",
			Severity: "error",
			Span:     Span{File: "calc.noe", Line: 10, Col: 7, EndCol: 10},
			Message:  "division by zero",
		},
	}
	got := err.Error()
	want := "error[E_RUNTIME_DIV_ZERO]: division by zero (calc.noe:10:7)"
	if got != want {
		t.Fatalf("got %q, want %q", got, want)
	}
}
