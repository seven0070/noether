package nfmt

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/ast"
)

func assertIdempotentAndEquiv(t *testing.T, name, src string) string {
	t.Helper()
	f1, _, bag1 := parseSource(name, src)
	if bag1.HasErrors() {
		t.Fatalf("%s: initial parse errors: %v", name, bag1.Items)
	}
	out1, fbag1 := Format(name, src)
	if fbag1.HasErrors() {
		t.Fatalf("%s: Format errors: %v", name, fbag1.Items)
	}
	f2, _, bag2 := parseSource(name, out1)
	if bag2.HasErrors() {
		t.Fatalf("%s: formatted output failed to parse: %v\n---\n%s", name, bag2.Items, out1)
	}
	// Compare AST equivalence ignoring import order when imports are sorted.
	if len(f1.Imports) == 0 {
		p1 := ast.Print(*f1)
		p2 := ast.Print(*f2)
		if p1 != p2 {
			t.Fatalf("%s: AST mismatch after Format!\n--- before ---\n%s\n--- after ---\n%s\n--- formatted ---\n%s", name, p1, p2, out1)
		}
	}
	out2, fbag2 := Format(name, out1)
	if fbag2.HasErrors() {
		t.Fatalf("%s: second Format errors: %v", name, fbag2.Items)
	}
	if out1 != out2 {
		t.Fatalf("%s: Format is NOT idempotent!\n--- pass 1 ---\n%s\n--- pass 2 ---\n%s", name, out1, out2)
	}
	return out1
}

func TestFormatAllRepoNoeFiles(t *testing.T) {
	globs := []string{
		filepath.Join("..", "..", "examples", "*.noe"),
		filepath.Join("..", "..", "testdata", "pass", "*.noe"),
	}
	var files []string
	for _, g := range globs {
		matches, err := filepath.Glob(g)
		if err != nil {
			t.Fatalf("glob %q: %v", g, err)
		}
		files = append(files, matches...)
	}
	if len(files) < 9 {
		t.Fatalf("expected at least 9 .noe files, found %d: %v", len(files), files)
	}
	for _, path := range files {
		t.Run(filepath.Base(path), func(t *testing.T) {
			raw, err := os.ReadFile(path)
			if err != nil {
				t.Fatalf("read %s: %v", path, err)
			}
			formatted := assertIdempotentAndEquiv(t, path, string(raw))
			if strings.Contains(string(raw), "//") && !strings.Contains(formatted, "//") {
				t.Fatalf("%s: line comments were lost during Format", path)
			}
		})
	}
}

func TestFormatSortedImportsAndComments(t *testing.T) {
	src := `// File header

module demo.app

// zeta note
import zeta.mod { z, a, m }
import alpha.mod // alpha inline
import beta.mod as b

let x = 1 + 2 // trailing
// block comment test
/* nested /* inner */ comment */
let y = (3 + 4) * 5
`
	out := assertIdempotentAndEquiv(t, "imports.noe", src)
	alphaIdx := strings.Index(out, "import alpha.mod")
	betaIdx := strings.Index(out, "import beta.mod")
	zetaIdx := strings.Index(out, "import zeta.mod { a, m, z }")
	if alphaIdx < 0 || betaIdx < 0 || zetaIdx < 0 {
		t.Fatalf("missing sorted imports in:\n%s", out)
	}
	if !(alphaIdx < betaIdx && betaIdx < zetaIdx) {
		t.Fatalf("imports not sorted:\n%s", out)
	}
	for _, want := range []string{
		"// File header",
		"// zeta note",
		"// alpha inline",
		"// trailing",
		"// block comment test",
		"/* nested /* inner */ comment */",
	} {
		if !strings.Contains(out, want) {
			t.Fatalf("missing comment %q in:\n%s", want, out)
		}
	}
	// Verify zeta note moved with zeta.mod import.
	if strings.Index(out, "// zeta note") > zetaIdx || strings.Index(out, "// zeta note") < betaIdx {
		t.Fatalf("comment // zeta note did not stay attached to zeta.mod:\n%s", out)
	}
}

func TestFormatPrecedenceMinimalParens(t *testing.T) {
	src := `let a = (1 / 3) * 3
let b = a - (b - c)
let c = (a - b) - c
let d = a / (b * c)
let e = (-x)^2
let f = -x^2
let g = (a + b) to [m]
let h = (a == b) == c
let i = 2^(3^4)
let j = (2^3)^4
let k = a^(-2)
let l = !(p && q)
let m = (x + y) * z
let n = -(-x)
`
	out := assertIdempotentAndEquiv(t, "prec.noe", src)
	wants := []string{
		"let a = 1 / 3 * 3",
		"let b = a - (b - c)",
		"let c = a - b - c",
		"let d = a / (b * c)",
		"let e = (-x)^2",
		"let f = -x^2",
		"let g = (a + b) to [m]",
		"let h = (a == b) == c",
		"let i = 2^3^4",
		"let j = (2^3)^4",
		"let k = a^(-2)",
		"let l = !(p && q)",
		"let m = (x + y) * z",
		"let n = -(-x)",
	}
	for _, w := range wants {
		if !strings.Contains(out, w) {
			t.Fatalf("missing %q in formatted output:\n%s", w, out)
		}
	}
}

func TestFormatIndentAndEmptyBlockComment(t *testing.T) {
	src := `fn    foo(x:Int,y:Int)->Int{
if x>y{
    return x+1
}else{
// keep me
}
}
`
	out := assertIdempotentAndEquiv(t, "indent.noe", src)
	want := `fn foo(x: Int, y: Int) -> Int {
  if x > y {
    return x + 1
  } else {
    // keep me
  }
}
`
	if out != want {
		t.Fatalf("Format mismatch:\n--- got ---\n%s\n--- want ---\n%s", out, want)
	}
}

func TestFormatFileDoesNotMutateAndSyntaxErrorPreserved(t *testing.T) {
	f, _, bag := parseSource("test.noe", "import z { b, a }\nimport a\nlet x = (1 + 2)\n")
	if bag.HasErrors() {
		t.Fatalf("unexpected parse errors: %v", bag.Items)
	}
	origFirst := f.Imports[0].Path
	origName0 := f.Imports[0].Names[0]
	out := FormatFile(f)
	if f.Imports[0].Path != origFirst || f.Imports[0].Names[0] != origName0 {
		t.Fatalf("FormatFile mutated caller's AST Imports")
	}
	if !strings.Contains(out, "import a\nimport z { a, b }\n") {
		t.Fatalf("FormatFile unexpected output:\n%s", out)
	}
	if FormatFile(nil) != "" {
		t.Fatalf("FormatFile(nil) should return empty string")
	}

	broken := "let x = (\n"
	got, ebag := Format("broken.noe", broken)
	if !ebag.HasErrors() || got != broken {
		t.Fatalf("broken input: got=(%q, hasErr=%v), want original with error", got, ebag.HasErrors())
	}
}
