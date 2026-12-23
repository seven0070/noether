package effects

import (
	"os"
	"path/filepath"
	"testing"

	"noether/internal/kernel"
)

func TestAuditPureAndIOEffects(t *testing.T) {
	dir := t.TempDir()
	f := filepath.Join(dir, "eff.noe")
	src := "fn add(a: Int, b: Int) -> Int { a + b }\nprintln(add(2, 3))\n"
	if err := os.WriteFile(f, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	rep, err := Audit(f)
	if err != nil {
		t.Fatalf("Audit: %v", err)
	}
	if rep.Status != kernel.StatusChecked || len(rep.Items) != 1 || !rep.Items[0].Pure {
		t.Fatalf("expected pure fn add, got %+v", rep)
	}
	if len(rep.FileEffects) != 1 || rep.FileEffects[0] != "io" {
		t.Fatalf("expected top-level file effect [io], got %v", rep.FileEffects)
	}
}
