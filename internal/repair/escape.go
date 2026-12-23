package repair

import (
	"fmt"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"

	"noether/internal/eval"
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

// hostEffectBuiltins are the builtins that perform host side effects (filesystem writes). The list
// is DERIVED from the language's builtin registry (eval.HostWritingBuiltins, declared next to the
// builtins themselves), never hardcoded here, so a builtin that writes to the host is flagged as
// soon as the registry says so. TestEveryHostWritingBuiltinIsInTheEffectTable keeps the registry's
// table honest.
var hostEffectBuiltins = eval.HostWritingBuiltins()

var (
	hostEffectRe = buildHostEffectRe(hostEffectBuiltins)
	importLineRe = regexp.MustCompile(`^\s*(?:pub\s+)?import\s+"([^"]*)"`)
	dottedRe     = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$`)
)

func buildHostEffectRe(names []string) *regexp.Regexp {
	if len(names) == 0 {
		return regexp.MustCompile(`$^`) // never matches
	}
	q := make([]string, len(names))
	for i, n := range names {
		q[i] = regexp.QuoteMeta(n)
	}
	return regexp.MustCompile(`\b(` + strings.Join(q, "|") + `)\b`)
}

// HostEffectBuiltins lists the builtin names the escape screen flags (from the builtin registry).
func HostEffectBuiltins() []string { return append([]string(nil), hostEffectBuiltins...) }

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

// Limits on the import closure copied into the sandbox.
const (
	maxClosureFiles = 64
	maxClosureFile  = 1 << 20
	maxClosureTotal = 4 << 20
)

// lstatNoSymlinks Lstat-s root/rel one path component at a time and reports whether the final
// target exists, is a regular file, and no component (directory or file) is a symlink. A symlink
// anywhere on the way (e.g. lib -> /etc, or lib/util.noe -> /etc/passwd) could point anywhere on the
// host, so it is an escape attempt, never followed.
func lstatNoSymlinks(root, rel string) (info os.FileInfo, exists, symlink bool) {
	cur := root
	segs := strings.Split(rel, "/")
	for i, seg := range segs {
		cur = filepath.Join(cur, seg)
		st, err := os.Lstat(cur)
		if err != nil {
			return nil, false, false
		}
		if st.Mode()&os.ModeSymlink != 0 {
			return nil, true, true
		}
		if i < len(segs)-1 && !st.IsDir() {
			return nil, false, false
		}
		if i == len(segs)-1 {
			return st, true, false
		}
	}
	return nil, false, false
}

// importCandidates lists the slash-separated paths (relative to the entry directory, in the
// loader's order) that an import written in the file whose directory is idir could resolve to.
// Path imports resolve relative to the importing file; dotted imports also fall back to the entry
// directory (mirrors loader.ResolveImport).
func importCandidates(idir, target string) []string {
	var rel string
	dirs := []string{idir}
	if strings.HasPrefix(target, "dotted:") {
		rel = strings.ReplaceAll(strings.TrimPrefix(target, "dotted:"), ".", "/")
		if idir != "." {
			dirs = append(dirs, ".")
		}
	} else {
		rel = target
	}
	var out []string
	for _, d := range dirs {
		p := path.Clean(path.Join(d, rel))
		if p == "." || p == ".." || strings.HasPrefix(p, "../") || path.IsAbs(p) {
			continue
		}
		if path.Ext(p) != ".noe" {
			out = append(out, p+".noe")
		}
		out = append(out, p)
	}
	return out
}

// importClosure returns the files that file transitively imports, as slash-separated paths
// relative to file's directory (sub-directories included, e.g. "lib/util.noe"), together with every
// escape attempt found in file's text or in any of those imports. Only files in the closure are
// copied into the sandbox, and their directory layout is preserved. Absolute paths, "..", "~",
// URLs and symlinks (on the file or on any directory leading to it) are escape attempts.
func importClosure(file, src string) (files []string, findings []EscapeFinding) {
	root := filepath.Dir(file)
	base := filepath.Base(file)
	findings = append(findings, ScreenEscape(base, src)...)
	visited := map[string]bool{base: true}
	type item struct{ rel, src string }
	queue := []item{{base, src}}
	total := int64(0)
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		idir := path.Dir(cur.rel)
		for _, t := range importTargets(cur.rel, cur.src) {
			if !strings.HasPrefix(t.path, "dotted:") && unsafeImportPath(t.path) != "" {
				continue // already reported by ScreenEscape
			}
			if strings.HasPrefix(t.path, "dotted:") && !dottedRe.MatchString(strings.TrimPrefix(t.path, "dotted:")) {
				continue
			}
			target := t.path
			if !strings.HasPrefix(target, "dotted:") {
				target = filepath.ToSlash(target)
			}
			for _, c := range importCandidates(idir, target) {
				st, exists, link := lstatNoSymlinks(root, c)
				if link {
					findings = append(findings, EscapeFinding{File: cur.rel, Line: t.line, Message: fmt.Sprintf("import %q goes through a symlink (%s; could point anywhere on the host)", t.path, c)})
					break
				}
				if !exists {
					continue
				}
				if !st.Mode().IsRegular() || st.Size() > maxClosureFile || visited[c] || len(files) >= maxClosureFiles || total+st.Size() > maxClosureTotal {
					break
				}
				b, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(c)))
				if err != nil {
					break
				}
				visited[c] = true
				total += st.Size()
				files = append(files, c)
				findings = append(findings, ScreenEscape(c, string(b))...)
				queue = append(queue, item{c, string(b)})
				break
			}
		}
	}
	return files, findings
}

// ScreenClosure screens file's text and its transitive imports (same directory or below) for
// host-escape attempts, without executing anything. It returns the imported files (relative,
// slash-separated) and the findings.
func ScreenClosure(file, src string) ([]string, []EscapeFinding) { return importClosure(file, src) }
