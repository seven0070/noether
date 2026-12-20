package loader

import (
	"os"
	"path/filepath"
	"testing"
)

func TestLoadFromSourceDisableFSImport(t *testing.T) {
	dir := t.TempDir()
	_ = writeTempFile(t, dir, "secret.noe", "pub const S = 99\n")

	src := "import \"" + filepath.ToSlash(filepath.Join(dir, "secret.noe")) + "\"\nlet x = S\n"
	_, bag := LoadFromSource("inline.noe", src, LoadOptions{DisableFSImport: true})
	if !bag.HasErrors() {
		t.Fatal("expected E_SANDBOX_DENIED when DisableFSImport is true")
	}
	if bag.Items[0].Code != "E_SANDBOX_DENIED" {
		t.Fatalf("expected E_SANDBOX_DENIED, got %s (%s)", bag.Items[0].Code, bag.Items[0].Message)
	}
}

func TestLoadFromSourceNoImportsAllowed(t *testing.T) {
	g, bag := LoadFromSource("inline.noe", "let x = 1 + 2\n", LoadOptions{DisableFSImport: true})
	if bag.HasErrors() {
		t.Fatalf("unexpected errors: %v", bag.Items)
	}
	if len(g.Order) != 1 || g.Order[0] != "inline.noe" {
		t.Fatalf("unexpected order: %v", g.Order)
	}
}

func TestLoadWithOptionsAllowedImportDirs(t *testing.T) {
	allowed := t.TempDir()
	outside := t.TempDir()

	writeTempFile(t, allowed, "ok_lib.noe", "pub const OK = 7\n")
	outsideFile := writeTempFile(t, outside, "bad_lib.noe", "pub const BAD = 13\n")

	// Allowed import succeeds.
	g, bag := LoadFromSource("inline.noe", "import ok_lib\nlet x = OK\n", LoadOptions{
		AllowedImportDirs: []string{allowed},
	})
	if bag.HasErrors() {
		t.Fatalf("expected allowed import to succeed, got: %v", bag.Items)
	}
	if len(g.Order) != 2 {
		t.Fatalf("expected 2 modules in order, got %v", g.Order)
	}

	// Import outside AllowedImportDirs rejected with E_SANDBOX_DENIED.
	_, bag = LoadFromSource("inline.noe", `import "`+filepath.ToSlash(outsideFile)+`"`+"\nlet x = BAD\n", LoadOptions{
		AllowedImportDirs: []string{allowed},
	})
	if !bag.HasErrors() || bag.Items[0].Code != "E_SANDBOX_DENIED" {
		t.Fatalf("expected E_SANDBOX_DENIED for outside import, got: %v", bag.Items)
	}

	// Entry file with DisableFSImport rejects its own imports.
	entry := writeTempFile(t, allowed, "main.noe", "import ok_lib\nlet x = OK\n")
	_, bag = LoadWithOptions(entry, LoadOptions{DisableFSImport: true})
	if !bag.HasErrors() || bag.Items[0].Code != "E_SANDBOX_DENIED" {
		t.Fatalf("expected E_SANDBOX_DENIED for LoadWithOptions DisableFSImport, got: %v", bag.Items)
	}

	// Symlink escape inside allowed dir pointing outside is rejected with E_SANDBOX_DENIED.
	linkPath := filepath.Join(allowed, "escape.noe")
	if err := os.Symlink(outsideFile, linkPath); err == nil {
		_, bag = LoadFromSource("inline.noe", "import escape\nlet x = BAD\n", LoadOptions{
			AllowedImportDirs: []string{allowed},
		})
		if !bag.HasErrors() || bag.Items[0].Code != "E_SANDBOX_DENIED" {
			t.Fatalf("expected E_SANDBOX_DENIED for symlink escape, got: %v", bag.Items)
		}
	}
}
