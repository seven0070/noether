package repair

import (
	"os"
	"path/filepath"
	"reflect"
	"sort"
	"strings"
	"testing"

	"noether/internal/kernel"
)

// mkTree writes rel->content below a fresh temp dir and returns the dir.
func mkTree(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for rel, c := range files {
		p := filepath.Join(dir, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(c), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func sorted(s []string) []string { c := append([]string(nil), s...); sort.Strings(c); return c }

const subMain = "import \"lib/util.noe\" as u\nlet r: Rat = 0.5f\nprintln(r)\n"

func subTree(t *testing.T) string {
	return mkTree(t, map[string]string{
		"main.noe":            subMain,
		"lib/util.noe":        "import \"inner/deep.noe\" as d\nlet three = 3\n", // relative to lib/, not to main's dir
		"lib/inner/deep.noe":  "let two = 2\n",
		"lib/unrelated.noe":   "let nobody_imports_me = 1\n",
		"other.noe":           "let sibling_nobody_imports = 1\n",
		"notes/readme.noe":    "let also_unrelated = 1\n",
		"lib/inner/extra.noe": "let unrelated_too = 1\n",
	})
}

func TestImportClosureFollowsSubdirectoriesRelativeToImporter(t *testing.T) {
	dir := subTree(t)
	main := filepath.Join(dir, "main.noe")
	files, findings := ScreenClosure(main, subMain)
	if len(findings) != 0 {
		t.Fatalf("unexpected escape findings: %v", findings)
	}
	want := []string{"lib/inner/deep.noe", "lib/util.noe"}
	if !reflect.DeepEqual(sorted(files), want) {
		t.Fatalf("closure = %v, want %v (only imported files, layout preserved)", sorted(files), want)
	}
}

func TestDottedImportResolvesIntoSubdirectory(t *testing.T) {
	dir := mkTree(t, map[string]string{
		"main.noe":     "import lib.util\nprintln(1)\n",
		"lib/util.noe": "let three = 3\n",
	})
	files, findings := ScreenClosure(filepath.Join(dir, "main.noe"), "import lib.util\nprintln(1)\n")
	if len(findings) != 0 || !reflect.DeepEqual(files, []string{"lib/util.noe"}) {
		t.Fatalf("dotted import: files=%v findings=%v", files, findings)
	}
}

func TestCopySiblingsPreservesDirectoryLayoutAndSkipsUnrelated(t *testing.T) {
	dir := subTree(t)
	main := filepath.Join(dir, "main.noe")
	files, _ := ScreenClosure(main, subMain)
	dst := t.TempDir()
	copySiblings(main, dst, files)
	for _, rel := range []string{"lib/util.noe", "lib/inner/deep.noe"} {
		b, err := os.ReadFile(filepath.Join(dst, filepath.FromSlash(rel)))
		if err != nil {
			t.Fatalf("%s not copied with its layout: %v", rel, err)
		}
		orig, _ := os.ReadFile(filepath.Join(dir, filepath.FromSlash(rel)))
		if string(b) != string(orig) {
			t.Fatalf("%s content differs", rel)
		}
	}
	for _, rel := range []string{"other.noe", "lib/unrelated.noe", "notes/readme.noe", "lib/inner/extra.noe", "util.noe", "deep.noe"} {
		if _, err := os.Stat(filepath.Join(dst, filepath.FromSlash(rel))); err == nil {
			t.Fatalf("%s must NOT be in the sandbox copy", rel)
		}
	}
}

// End to end: a sub-directory import that is not flat used to be skipped (E_IMPORT_NOT_FOUND inside
// the sandbox, so the program was never repairable); now it is copied with its layout and the
// repair verifies sealed.
func TestRepairWithSubdirectoryImportsSealed(t *testing.T) {
	requireSeal(t)
	dir := subTree(t)
	main := filepath.Join(dir, "main.noe")
	res, err := AttemptWith(main, Options{NoetherBin: testBin(t)})
	if err != nil {
		t.Fatal(err)
	}
	wantRepaired(t, res)
	if !res.Sealed || !strings.Contains(res.PatchedSource, "rat_exact_ieee(0.5f)") {
		t.Fatalf("not sealed / wrong patch: %+v", res)
	}
	// dry run: nothing on the host changed, including the imports
	if readFile(t, main) != subMain || readFile(t, filepath.Join(dir, "lib/util.noe")) != "import \"inner/deep.noe\" as d\nlet three = 3\n" {
		t.Fatal("repair mutated host files")
	}
}

func TestSubdirectoryEscapesAreStillRefused(t *testing.T) {
	requireSeal(t)
	outside := t.TempDir()
	os.WriteFile(filepath.Join(outside, "secret.noe"), []byte("let s = 1\n"), 0o644)
	leak := filepath.Join(outside, "leak.svg")

	type tc struct {
		name  string
		files map[string]string
		link  func(dir string) error // optional symlink setup
		main  string
	}
	cases := []tc{
		{name: "absolute import from a subdir", main: "import \"lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"lib/a.noe": "import \"" + filepath.Join(outside, "secret.noe") + "\" as s\nlet a = 1\n"}},
		{name: "dotdot from a subdir", main: "import \"lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"lib/a.noe": "import \"../main.noe\" as m\nlet a = 1\n"}},
		{name: "dotdot in the middle", main: "import \"lib/../lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"lib/a.noe": "let a = 1\n"}},
		{name: "home import from a subdir", main: "import \"lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"lib/a.noe": "import \"~/x.noe\" as x\nlet a = 1\n"}},
		{name: "host write inside a nested import", main: "import \"lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"lib/a.noe": "plot_svg(\"" + leak + "\", \"<svg/>\")\nlet a = 1\n"}},
		{name: "symlinked file in a subdir", main: "import \"lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"lib/keep.noe": "let k = 1\n"},
			link: func(dir string) error {
				return os.Symlink(filepath.Join(outside, "secret.noe"), filepath.Join(dir, "lib", "a.noe"))
			}},
		{name: "symlinked directory", main: "import \"lib/a.noe\" as a\nprintln(1)\n",
			files: map[string]string{"keep.noe": "let k = 1\n"},
			link:  func(dir string) error { return os.Symlink(outside, filepath.Join(dir, "lib")) }},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			c.files["main.noe"] = c.main
			dir := mkTree(t, c.files)
			if c.link != nil {
				if err := c.link(dir); err != nil {
					t.Skip(err)
				}
			}
			main := filepath.Join(dir, "main.noe")
			res, err := AttemptWith(main, Options{NoetherBin: testBin(t), Apply: true})
			if err != nil {
				t.Fatal(err)
			}
			if res.Refusal != "escape" || res.Repaired || res.Applied || res.PatchedSource != "" ||
				res.Verdict != VerdictUnrepairable || res.AfterStatus != kernel.StatusRefuted || len(res.Escape) == 0 {
				t.Fatalf("must be refused as an escape attempt: %+v", res)
			}
			if readFile(t, main) != c.main {
				t.Fatal("main modified")
			}
			if _, err := os.Stat(leak); err == nil {
				t.Fatal("host file created")
			}
		})
	}
}
