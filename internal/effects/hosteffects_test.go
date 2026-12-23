package effects

import (
	"os"
	"path/filepath"
	"testing"

	"noether/internal/eval"
	"noether/internal/kernel"
)

// The auditor's io classification must come from the evaluator's host-effect table.
func TestIOClassificationIsDerivedFromHostEffectTable(t *testing.T) {
	for name := range eval.HostEffectBuiltins() {
		if !isIOBuiltin(name) {
			t.Errorf("%s is a declared host effect but the auditor does not call it io", name)
		}
	}
	for _, name := range []string{"print", "println"} {
		if !isIOBuiltin(name) {
			t.Errorf("%s writes stdout and must be io", name)
		}
	}
	// names that exist nowhere in the registry are not an invented io list
	for _, name := range []string{"read_file", "write_file", "http_get", "exec", "len", "plot_curve_svg"} {
		if isIOBuiltin(name) {
			t.Errorf("%s must not be classified io", name)
		}
	}
}

func TestTheoremCallingHostWriterIsRefuted(t *testing.T) {
	for name := range eval.HostEffectBuiltins() {
		dir := t.TempDir()
		f := filepath.Join(dir, "t.noe")
		src := "fn w() -> String { " + name + "(\"/tmp/x\", \"y\") }\n"
		if err := os.WriteFile(f, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		rep, err := Audit(f)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if len(rep.Items) != 1 || rep.Items[0].Pure || len(rep.Items[0].Effects) != 1 || rep.Items[0].Effects[0] != "io" {
			t.Errorf("%s: fn calling a host writer must be io, got %+v", name, rep.Items)
		}
		if rep.Status != kernel.StatusChecked {
			t.Errorf("%s: status %s", name, rep.Status)
		}
	}
}
