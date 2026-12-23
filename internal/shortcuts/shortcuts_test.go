package shortcuts

import (
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/diag"
	"noether/internal/kernel"
)

func TestHarvestAndLookupVerifiedShortcuts(t *testing.T) {
	sp := diag.Span{File: "demo.noe", Line: 1, Col: 1}
	o1, err := kernel.NewObligation("o1", sp, kernel.StatusProved, kernel.RulePolyEq,
		"(a + b)*(a - b) == a^2 - b^2", kernel.PolyEqEvidence{LHS: "(a + b)*(a - b)", RHS: "a^2 - b^2"})
	if err != nil {
		t.Fatal(err)
	}
	cert := kernel.FinalizeCert(strings.Repeat("b", 64), []kernel.Obligation{o1})

	path := filepath.Join(t.TempDir(), "shortcuts.json")
	lib, err := Load(path)
	if err != nil {
		t.Fatal(err)
	}
	added, err := lib.HarvestCert("demo.noe", cert)
	if err != nil || added != 1 {
		t.Fatalf("HarvestCert: added=%d err=%v", added, err)
	}
	if err := Save(path, lib); err != nil {
		t.Fatal(err)
	}

	reloaded, err := Load(path)
	if err != nil {
		t.Fatal(err)
	}
	sc, ok := reloaded.Lookup("  (a + b)*(a - b)   ==   a^2 - b^2 ")
	if !ok || sc.Status != kernel.StatusProved || sc.Rule != kernel.RulePolyEq {
		t.Fatalf("expected verified shortcut hit, got ok=%v sc=%+v", ok, sc)
	}
}
