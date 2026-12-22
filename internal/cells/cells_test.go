package cells

import (
	"os"
	"path/filepath"
	"testing"

	"noether/internal/kernel"
)

func TestAnalyzeValidAndRefutedCells(t *testing.T) {
	dir := t.TempDir()
	good := filepath.Join(dir, "good.noe")
	if err := os.WriteFile(good, []byte("let x = 2 + 3\nprintln(x)\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	rep, err := Analyze(good)
	if err != nil {
		t.Fatalf("Analyze good: %v", err)
	}
	if rep.OverallStatus != kernel.StatusChecked || rep.RefutedCells != 0 || rep.TotalCells != 2 {
		t.Fatalf("unexpected good mesh: %+v", rep)
	}

	bad := filepath.Join(dir, "bad.noe")
	// Unit mismatch triggers REFUTED cell on line 3, propagating to dependent line 4.
	src := "let a = 10 [m]\nlet b = 5 [s]\nlet c = a + b\nlet d = c\n"
	if err := os.WriteFile(bad, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	brep, err := Analyze(bad)
	if err != nil {
		t.Fatalf("Analyze bad: %v", err)
	}
	if brep.OverallStatus != kernel.StatusRefuted || brep.RefutedCells < 2 {
		t.Fatalf("expected monotone propagation to refute c and d, got: %+v", brep)
	}
}
