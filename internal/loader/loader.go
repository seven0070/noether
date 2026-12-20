package loader

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/parser"
)

const (
	colorWhite = 0 // unvisited
	colorGray  = 1 // currently on DFS stack
	colorBlack = 2 // fully visited
)

// LoadOptions configures filesystem and sandbox policies for module loading.
type LoadOptions struct {
	DisableFSImport   bool
	AllowedImportDirs []string
}

// Load reads, parses, and resolves the module import graph rooted at path.
// Module paths are canonicalized via filepath.Abs + filepath.Clean.
// Graph.Order is in topological order (dependencies before dependents).
func Load(path string) (*Graph, *diag.Bag) {
	return LoadWithOptions(path, LoadOptions{})
}

// LoadWithOptions reads, parses, and resolves the module import graph rooted at path
// under the given filesystem/sandbox options.
func LoadWithOptions(path string, opts LoadOptions) (*Graph, *diag.Bag) {
	bag := &diag.Bag{}
	g := &Graph{
		Modules: map[string]*Module{},
		Sources: map[string]string{},
	}

	absEntry, err := canonicalPath(path)
	if err != nil {
		bag.Error("E_IMPORT_NOT_FOUND", diag.Span{File: path, Line: 1, Col: 1, EndCol: 1},
			fmt.Sprintf("cannot resolve entry path %q: %v", path, err))
		return g, bag
	}
	if !fileExists(absEntry) && filepath.Ext(absEntry) == "" && fileExists(absEntry+".noe") {
		absEntry += ".noe"
	}
	g.Entry = absEntry

	if !fileExists(absEntry) {
		bag.Error("E_IMPORT_NOT_FOUND", diag.Span{File: path, Line: 1, Col: 1, EndCol: 1},
			fmt.Sprintf("file not found: %s", absEntry))
		return g, bag
	}

	entryDir := filepath.Dir(absEntry)
	l := &loaderState{
		graph:       g,
		bag:         bag,
		entryDir:    entryDir,
		color:       map[string]int{},
		opts:        opts,
		allowedDirs: canonicalizeDirs(opts.AllowedImportDirs),
	}
	l.visit(absEntry, diag.Span{File: absEntry, Line: 1, Col: 1, EndCol: 1})
	return g, bag
}

// LoadFromSource parses an in-memory source module without reading the entry file from disk.
// Any import declaration is rejected with E_SANDBOX_DENIED when opts.DisableFSImport is true,
// or when it resolves outside opts.AllowedImportDirs (if non-empty).
func LoadFromSource(name, src string, opts LoadOptions) (*Graph, *diag.Bag) {
	bag := &diag.Bag{}
	g := &Graph{
		Entry:   name,
		Modules: map[string]*Module{},
		Sources: map[string]string{},
	}

	entryDir := ""
	baseDir := ""
	if filepath.IsAbs(name) {
		entryDir = filepath.Dir(name)
		baseDir = entryDir
	} else if dir := filepath.Dir(name); dir != "." && dir != "" {
		if abs, err := canonicalPath(dir); err == nil {
			entryDir = abs
			baseDir = abs
		}
	}

	l := &loaderState{
		graph:       g,
		bag:         bag,
		entryDir:    entryDir,
		color:       map[string]int{},
		opts:        opts,
		allowedDirs: canonicalizeDirs(opts.AllowedImportDirs),
	}

	l.color[name] = colorGray
	l.stack = append(l.stack, name)

	file, parseBag := parser.Parse(name, src)
	bag.Merge(parseBag)

	mod := &Module{
		Path:   name,
		File:   file,
		Source: src,
	}
	g.Sources[name] = src
	g.Modules[name] = mod

	l.processImports(mod, file, baseDir)

	l.stack = l.stack[:len(l.stack)-1]
	l.color[name] = colorBlack
	g.Order = append(g.Order, name)
	return g, bag
}

// ResolveImport resolves an import declaration relative to baseDir (and falls
// back to entryDir for dotted imports). It appends ".noe" when omitted.
func ResolveImport(baseDir, entryDir string, imp ast.ImportDecl) (string, bool) {
	var rel string
	if imp.IsPath {
		rel = filepath.FromSlash(imp.Path)
	} else {
		rel = filepath.Join(strings.Split(imp.Path, ".")...)
	}

	var candidates []string
	if filepath.IsAbs(rel) {
		candidates = append(candidates, rel)
		if filepath.Ext(rel) != ".noe" {
			candidates = append(candidates, rel+".noe")
		}
	} else {
		addCandidates := func(dir string) {
			if dir == "" {
				return
			}
			p := filepath.Join(dir, rel)
			if filepath.Ext(p) != ".noe" {
				candidates = append(candidates, p+".noe")
			}
			candidates = append(candidates, p)
		}
		addCandidates(baseDir)
		if !imp.IsPath && entryDir != "" && entryDir != baseDir {
			addCandidates(entryDir)
		}
	}

	seen := map[string]bool{}
	for _, c := range candidates {
		abs, err := canonicalPath(c)
		if err != nil || seen[abs] {
			continue
		}
		seen[abs] = true
		if fileExists(abs) {
			return abs, true
		}
	}

	// Fallback canonical path for error reporting
	fallback := rel
	if !filepath.IsAbs(rel) {
		fallback = filepath.Join(baseDir, rel)
	}
	if filepath.Ext(fallback) != ".noe" {
		fallback += ".noe"
	}
	abs, err := canonicalPath(fallback)
	if err != nil {
		return fallback, false
	}
	return abs, false
}

type loaderState struct {
	graph       *Graph
	bag         *diag.Bag
	entryDir    string
	color       map[string]int
	stack       []string
	opts        LoadOptions
	allowedDirs []string
}

func (l *loaderState) processImports(mod *Module, file *ast.File, baseDir string) {
	if file == nil {
		return
	}
	for _, imp := range file.Imports {
		if l.opts.DisableFSImport {
			l.bag.Error("E_SANDBOX_DENIED", imp.Span,
				fmt.Sprintf("import %q is denied in sandbox mode (filesystem imports disabled)", imp.Path))
			continue
		}
		var resolved string
		var ok bool
		if len(l.allowedDirs) > 0 && baseDir == "" {
			for _, dir := range l.allowedDirs {
				cand, found := ResolveImport(dir, dir, imp)
				if found {
					resolved, ok = cand, true
					break
				}
				if resolved == "" {
					resolved = cand
				}
			}
		} else {
			resolved, ok = ResolveImport(baseDir, l.entryDir, imp)
			if !ok && len(l.allowedDirs) > 0 {
				for _, dir := range l.allowedDirs {
					if cand, found := ResolveImport(dir, dir, imp); found {
						resolved, ok = cand, true
						break
					}
				}
			}
		}
		if len(l.allowedDirs) > 0 && !isPathWithinAny(resolved, l.allowedDirs) {
			l.bag.Error("E_SANDBOX_DENIED", imp.Span,
				fmt.Sprintf("import %q (%s) is outside allowed import directories", imp.Path, resolved))
			continue
		}
		if !ok {
			l.bag.Error("E_IMPORT_NOT_FOUND", imp.Span,
				fmt.Sprintf("imported module %q not found (looked for %s)", imp.Path, resolved))
			continue
		}
		mod.Imports = append(mod.Imports, resolved)
		l.visit(resolved, imp.Span)
	}
}

func (l *loaderState) visit(absPath string, refSpan diag.Span) {
	switch l.color[absPath] {
	case colorBlack:
		return
	case colorGray:
		chain := l.formatCycle(absPath)
		l.bag.Error("E_IMPORT_CYCLE", refSpan, fmt.Sprintf("import cycle detected: %s", chain))
		return
	}

	data, err := os.ReadFile(absPath)
	if err != nil {
		l.bag.Error("E_IMPORT_NOT_FOUND", refSpan, fmt.Sprintf("cannot read imported file %q: %v", absPath, err))
		return
	}

	src := string(data)
	l.color[absPath] = colorGray
	l.stack = append(l.stack, absPath)

	file, parseBag := parser.Parse(absPath, src)
	l.bag.Merge(parseBag)

	mod := &Module{
		Path:   absPath,
		File:   file,
		Source: src,
	}
	l.graph.Sources[absPath] = src
	l.graph.Modules[absPath] = mod

	l.processImports(mod, file, filepath.Dir(absPath))

	l.stack = l.stack[:len(l.stack)-1]
	l.color[absPath] = colorBlack
	l.graph.Order = append(l.graph.Order, absPath)
}

func (l *loaderState) formatCycle(target string) string {
	start := 0
	for i, p := range l.stack {
		if p == target {
			start = i
			break
		}
	}
	var parts []string
	for i := start; i < len(l.stack); i++ {
		parts = append(parts, filepath.Base(l.stack[i]))
	}
	parts = append(parts, filepath.Base(target))
	return strings.Join(parts, " -> ")
}

func canonicalPath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	return filepath.Clean(abs), nil
}

func canonicalizeDirs(dirs []string) []string {
	if len(dirs) == 0 {
		return nil
	}
	out := make([]string, 0, len(dirs))
	for _, d := range dirs {
		if strings.TrimSpace(d) == "" {
			continue
		}
		abs, err := canonicalPath(d)
		if err != nil {
			continue
		}
		if real, err := filepath.EvalSymlinks(abs); err == nil {
			abs = filepath.Clean(real)
		}
		out = append(out, abs)
	}
	return out
}

func isPathWithinAny(target string, allowedDirs []string) bool {
	if len(allowedDirs) == 0 {
		return false
	}
	abs, err := canonicalPath(target)
	if err != nil {
		return false
	}
	realTarget := abs
	if real, err := filepath.EvalSymlinks(abs); err == nil {
		realTarget = filepath.Clean(real)
	}
	for _, dir := range allowedDirs {
		if rel, err := filepath.Rel(dir, realTarget); err == nil &&
			rel != ".." &&
			!strings.HasPrefix(rel, ".."+string(filepath.Separator)) &&
			!filepath.IsAbs(rel) {
			return true
		}
	}
	return false
}

func fileExists(p string) bool {
	info, err := os.Stat(p)
	return err == nil && !info.IsDir()
}
