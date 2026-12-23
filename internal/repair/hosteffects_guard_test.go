package repair

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"noether/internal/eval"
)

// The scanner is only a guard if it actually flags a missing builtin. Feed it a synthetic registry
// containing a direct writer, a writer reached through a helper, a method-reached writer, a process
// spawner and a clean builtin, then run the SAME missing-from-table comparison the real guard uses.
func TestGuardScannerFlagsHostWritingBuiltinMissingFromTable(t *testing.T) {
	dir := t.TempDir()
	src := `package eval

import (
	"os"
	"os/exec"
	"syscall"
)

func helper(p string) error { return os.WriteFile(p, nil, 0o644) }

type thing struct{}

func (thing) spawn() { exec.Command("sh").Run() }

func install(reg func(string, func())) {
	reg("zz_direct", func() { os.Create("x") })
	reg("zz_indirect", func() { _ = helper("x") })
	reg("zz_method", func() { thing{}.spawn() })
	reg("zz_syscall", func() { syscall.Exec("/bin/sh", nil, nil) })
	reg("zz_clean", func() { _ = len("abc") })
}
`
	if err := os.WriteFile(filepath.Join(dir, "fake.go"), []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}
	writing, total := scanRegistryDir(t, dir)
	if total != 5 {
		t.Fatalf("scanner saw %d builtins, want 5", total)
	}
	var missing []string
	table := map[string]bool{"zz_direct": true} // pretend only one was declared
	for name := range writing {
		if !table[name] {
			missing = append(missing, name)
		}
	}
	sort.Strings(missing)
	if strings.Join(missing, ",") != "zz_indirect,zz_method,zz_syscall" {
		t.Fatalf("scanner/guard must report the three undeclared host writers, got %v (writing=%v)", missing, writing)
	}
	if _, bad := writing["zz_clean"]; bad {
		t.Fatalf("clean builtin flagged: %v", writing)
	}
}

// No second copy of the deny list: the VM, the effect auditor and the repair screen must not carry
// a string literal equal to any declared host-effect builtin; they must ask internal/eval.
func TestNoHardcodedHostEffectNamesOutsideTheTable(t *testing.T) {
	table := eval.HostEffectBuiltins()
	if len(table) == 0 {
		t.Fatal("empty effect table")
	}
	files := []string{
		filepath.Join("..", "vm", "vm.go"),
		filepath.Join("..", "vm", "builtins.go"),
		filepath.Join("..", "vm", "compiler.go"),
		filepath.Join("..", "effects", "effects.go"),
		"escape.go", "repair.go", "verify.go", "suggest.go",
	}
	fset := token.NewFileSet()
	for _, f := range files {
		af, err := parser.ParseFile(fset, f, nil, 0)
		if err != nil {
			t.Fatalf("%s: %v", f, err)
		}
		ast.Inspect(af, func(n ast.Node) bool {
			lit, ok := n.(*ast.BasicLit)
			if !ok || lit.Kind != token.STRING {
				return true
			}
			v, _ := strconv.Unquote(lit.Value)
			if _, hit := table[v]; hit {
				t.Errorf("%s:%d hardcodes host-effect builtin name %q; derive it from eval.HostEffectBuiltins()", f, fset.Position(lit.Pos()).Line, v)
			}
			return true
		})
	}
}
