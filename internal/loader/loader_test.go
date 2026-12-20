package loader

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func writeTempFile(t *testing.T, dir, rel, content string) string {
	t.Helper()
	full := filepath.Join(dir, filepath.FromSlash(rel))
	if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", full, err)
	}
	if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
		t.Fatalf("write %s: %v", full, err)
	}
	abs, _ := filepath.Abs(full)
	return filepath.Clean(abs)
}

func indexOf(slice []string, target string) int {
	for i, s := range slice {
		if s == target {
			return i
		}
	}
	return -1
}

func TestLoadDiamondTopologicalOrder(t *testing.T) {
	dir := t.TempDir()
	dPath := writeTempFile(t, dir, "lib/d.noe", "pub const D = 42\n")
	bPath := writeTempFile(t, dir, "b.noe", "import lib.d\npub const B = D + 1\n")
	cPath := writeTempFile(t, dir, "c.noe", `import "./lib/d"`+"\npub const C = D + 2\n")
	aPath := writeTempFile(t, dir, "a.noe", "import b\nimport c\nlet total = B + C\n")

	g, bag := Load(aPath)
	if bag.HasErrors() {
		t.Fatalf("unexpected errors:\n%s", bag.Render(g.Sources))
	}
	if g.Entry != aPath {
		t.Fatalf("entry: got %q, want %q", g.Entry, aPath)
	}
	if len(g.Order) != 4 {
		t.Fatalf("expected 4 modules in Order, got %d: %v", len(g.Order), g.Order)
	}
	iD, iB, iC, iA := indexOf(g.Order, dPath), indexOf(g.Order, bPath), indexOf(g.Order, cPath), indexOf(g.Order, aPath)
	if iD < 0 || iB < 0 || iC < 0 || iA < 0 {
		t.Fatalf("missing module in Order: %v", g.Order)
	}
	if !(iD < iB && iD < iC && iB < iA && iC < iA) {
		t.Fatalf("invalid topological order: %v", g.Order)
	}
}

func TestLoadMissingImport(t *testing.T) {
	dir := t.TempDir()
	aPath := writeTempFile(t, dir, "main.noe", `import "does/not/exist"`+"\nlet x = 1\n")

	_, bag := Load(aPath)
	if !bag.HasErrors() {
		t.Fatalf("expected E_IMPORT_NOT_FOUND error")
	}
	if bag.Items[0].Code != "E_IMPORT_NOT_FOUND" {
		t.Fatalf("expected E_IMPORT_NOT_FOUND, got %s: %s", bag.Items[0].Code, bag.Items[0].Message)
	}
}

func TestLoadMissingEntry(t *testing.T) {
	dir := t.TempDir()
	_, bag := Load(filepath.Join(dir, "nope.noe"))
	if !bag.HasErrors() {
		t.Fatalf("expected E_IMPORT_NOT_FOUND for missing entry")
	}
	if bag.Items[0].Code != "E_IMPORT_NOT_FOUND" {
		t.Fatalf("expected E_IMPORT_NOT_FOUND, got %s", bag.Items[0].Code)
	}
}

func TestLoadImportCycleTwo(t *testing.T) {
	dir := t.TempDir()
	aPath := writeTempFile(t, dir, "a.noe", `import "./b.noe"`+"\nlet a = 1\n")
	writeTempFile(t, dir, "b.noe", `import "./a.noe"`+"\nlet b = 2\n")

	_, bag := Load(aPath)
	if !bag.HasErrors() {
		t.Fatalf("expected E_IMPORT_CYCLE")
	}
	found := false
	for _, d := range bag.Items {
		if d.Code == "E_IMPORT_CYCLE" {
			found = true
			if !strings.Contains(d.Message, "a.noe -> b.noe -> a.noe") {
				t.Errorf("expected cycle chain 'a.noe -> b.noe -> a.noe', got %q", d.Message)
			}
		}
	}
	if !found {
		t.Fatalf("expected E_IMPORT_CYCLE diagnostic, got: %+v", bag.Items)
	}
}

func TestLoadImportCycleThree(t *testing.T) {
	dir := t.TempDir()
	aPath := writeTempFile(t, dir, "a.noe", "import b\n")
	writeTempFile(t, dir, "b.noe", "import c\n")
	writeTempFile(t, dir, "c.noe", "import a\n")

	_, bag := Load(aPath)
	found := false
	for _, d := range bag.Items {
		if d.Code == "E_IMPORT_CYCLE" {
			found = true
			if !strings.Contains(d.Message, "a.noe -> b.noe -> c.noe -> a.noe") {
				t.Errorf("expected cycle chain 'a.noe -> b.noe -> c.noe -> a.noe', got %q", d.Message)
			}
		}
	}
	if !found {
		t.Fatalf("expected E_IMPORT_CYCLE diagnostic, got: %+v", bag.Items)
	}
}

func TestLoadSelfCycle(t *testing.T) {
	dir := t.TempDir()
	sPath := writeTempFile(t, dir, "self.noe", "import self\n")

	_, bag := Load(sPath)
	found := false
	for _, d := range bag.Items {
		if d.Code == "E_IMPORT_CYCLE" {
			found = true
			if !strings.Contains(d.Message, "self.noe -> self.noe") {
				t.Errorf("expected self cycle chain, got %q", d.Message)
			}
		}
	}
	if !found {
		t.Fatalf("expected E_IMPORT_CYCLE diagnostic, got: %+v", bag.Items)
	}
}

func TestLoadPropagatesParseError(t *testing.T) {
	dir := t.TempDir()
	aPath := writeTempFile(t, dir, "main.noe", "import bad\n")
	writeTempFile(t, dir, "bad.noe", "fn ( { }\n")

	_, bag := Load(aPath)
	found := false
	for _, d := range bag.Items {
		if d.Code == "E_PARSE_SYNTAX" {
			found = true
		}
	}
	if !found {
		t.Fatalf("expected E_PARSE_SYNTAX propagated from bad.noe, got: %+v", bag.Items)
	}
}
