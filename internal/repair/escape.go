package repair

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"

	"noether/internal/parser"
)

// ---------------------------------------------------------------------------
// ESCAPE SCREEN
//
// A program that tries to touch the host (write a file outside the sandbox, import an
// arbitrary host path) is not a bug to be "repaired": deleting the offending call or rewriting
// its path would hide the attempt and bless the rest of the program. Such programs are refused
// as UNREPAIRABLE / REFUTED before anything is executed and before any host-side loader reads an
// attacker-chosen import path.
//
// The screen is defence in depth: even if it were evaded, candidates only ever run inside the
// bwrap sandbox (seal.go / verify.go) where the host filesystem does not exist.
// ---------------------------------------------------------------------------

// EscapeCode is the diagnostic code used for a refused host-escape attempt.
const EscapeCode = "E_SANDBOX_DENIED"

// hostEffectBuiltins are builtins that perform host side effects (filesystem writes).
var hostEffectBuiltins = []string{"plot_svg"}

var (
	hostEffectRe = regexp.MustCompile(`\b(` + strings.Join(hostEffectBuiltins, "|") + `)\b`)
	importLineRe = regexp.MustCompile(`^\s*(?:pub\s+)?import\s+"([^"]*)"`)
	dottedRe     = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$`)
)

// EscapeFinding is one host-escape attempt found in a program.
type EscapeFinding struct {
	File    string `json:"file"`
	Line    int    `json:"line"`
	Message string `json:"message"`
}

func (f EscapeFinding) String() string {
	return fmt.Sprintf("%s L%d [%s]: %s", f.File, f.Line, EscapeCode, f.Message)
}

// unsafeImportPath reports why an import path would reach outside the program's own directory.
func unsafeImportPath(p string) string {
	switch {
	case p == "":
		return "empty import path"
	case filepath.IsAbs(p) || strings.HasPrefix(p, "/"):
		return "absolute host path import"
	case strings.HasPrefix(p, "~"):
		return "home-relative host path import"
	case strings.ContainsAny(p, "\\\x00"):
		return "import path contains a backslash or NUL"
	case strings.Contains(p, "://"):
		return "URL import"
	}
	for _, seg := range strings.Split(p, "/") {
		if seg == ".." {
			return "import path climbs out of the program directory (..)"
		}
	}
	return ""
}

type importRef struct {
	path string // module path; prefixed "dotted:" for dotted module names
	line int
}

// importTargets lists the module paths src imports, from the real parser plus a line scan (so
// imports are still seen when the file has syntax errors).
func importTargets(name, src string) []importRef {
	var out []importRef
	seen := map[string]bool{}
	add := func(p string, line int) {
		k := fmt.Sprintf("%s|%d", p, line)
		if !seen[k] {
			seen[k] = true
			out = append(out, importRef{p, line})
		}
	}
	if f, _ := parser.Parse(name, src); f != nil {
		for _, imp := range f.Imports {
			if imp.IsPath {
				add(imp.Path, imp.Span.Line)
			} else {
				add("dotted:"+imp.Path, imp.Span.Line)
			}
		}
	}
	for i, l := range strings.Split(src, "\n") {
		if m := importLineRe.FindStringSubmatch(l); m != nil {
			add(m[1], i+1)
		}
	}
	return out
}

// ScreenEscape inspects one source text (without executing or loading anything) and returns every
// host-escape attempt: host-effect builtins and imports that leave the program directory.
func ScreenEscape(name, src string) []EscapeFinding {
	var out []EscapeFinding
	for i, l := range strings.Split(src, "\n") {
		if m := hostEffectRe.FindString(codeView(l)); m != "" {
			out = append(out, EscapeFinding{File: name, Line: i + 1, Message: fmt.Sprintf("%s() writes to the host filesystem", m)})
		}
	}
	for _, t := range importTargets(name, src) {
		if strings.HasPrefix(t.path, "dotted:") {
			if d := strings.TrimPrefix(t.path, "dotted:"); !dottedRe.MatchString(d) {
				out = append(out, EscapeFinding{File: name, Line: t.line, Message: fmt.Sprintf("malformed module import %q", d)})
			}
			continue
		}
		if why := unsafeImportPath(t.path); why != "" {
			out = append(out, EscapeFinding{File: name, Line: t.line, Message: fmt.Sprintf("import %q denied: %s", t.path, why)})
		}
	}
	return out
}

// importClosure returns the basenames of the sibling .noe files that file transitively imports
// (flat, same directory only) together with every escape attempt found in file's text or in any
// of those imports. Only files in the closure are copied into the sandbox. A symlinked import is
// treated as an escape (it could point anywhere on the host).
func importClosure(file, src string) (siblings []string, findings []EscapeFinding) {
	dir := filepath.Dir(file)
	base := filepath.Base(file)
	findings = append(findings, ScreenEscape(base, src)...)
	visited := map[string]bool{base: true}
	type item struct{ name, src string }
	queue := []item{{base, src}}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, t := range importTargets(cur.name, cur.src) {
			var rel string
			if strings.HasPrefix(t.path, "dotted:") {
				rel = filepath.Clean(filepath.Join(strings.Split(strings.TrimPrefix(t.path, "dotted:"), ".")...))
			} else {
				if unsafeImportPath(t.path) != "" {
					continue // already reported by ScreenEscape
				}
				rel = filepath.Clean(filepath.FromSlash(t.path))
			}
			cands := []string{rel}
			if filepath.Ext(rel) != ".noe" {
				cands = []string{rel + ".noe", rel}
			}
			for _, c := range cands {
				if c == "" || filepath.Base(c) != c { // sub-directory import: not copied into the flat sandbox workdir
					continue
				}
				full := filepath.Join(dir, c)
				st, err := os.Lstat(full)
				if err != nil {
					continue
				}
				if st.Mode()&os.ModeSymlink != 0 {
					findings = append(findings, EscapeFinding{File: cur.name, Line: t.line, Message: fmt.Sprintf("import %q is a symlink (could point anywhere on the host)", t.path)})
					break
				}
				if !st.Mode().IsRegular() || st.Size() > 1<<20 || visited[c] {
					break
				}
				b, err := os.ReadFile(full)
				if err != nil {
					break
				}
				visited[c] = true
				siblings = append(siblings, c)
				findings = append(findings, ScreenEscape(c, string(b))...)
				queue = append(queue, item{c, string(b)})
				break
			}
		}
	}
	return siblings, findings
}

// ScreenClosure screens file's text and its transitive same-directory imports for host-escape
// attempts, without executing anything. It returns the imported sibling names and the findings.
func ScreenClosure(file, src string) ([]string, []EscapeFinding) { return importClosure(file, src) }
