// Command vendorrt derives the stdlib-only runtime sections of the Level-6 compiler from the
// reference engines in internal/*.
//
// The compiled Go/WASM programs must be standalone (one main package, standard library only), so the
// engines that the interpreter calls (quantum, pde, revad, ode, smt, bmc, plot ...) cannot be imported.
// Instead of hand-transcribing thousands of lines, vendorrt type-checks the engine packages, keeps only
// the declarations reachable from a root set, prefixes every package-level identifier so that vendored
// code can never collide with user programs or the hand-written runtime, and writes one embeddable
// ".txt" per package plus an index. The output is UNTRUSTED compiler input exactly like the rest of
// internal/codegen: it never touches the TCB (kernel, cmd/noether-verify) and compiled programs stay CHECKED.
//
// Run from the repository root:  go run ./tools/vendorrt
package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/build"
	"go/format"
	"go/importer"
	"go/parser"
	"go/printer"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"sort"
	"strings"
)

const modPath = "noether/"

// discoverRoots derives the entry points of the vendored engines from the glue (internal/codegen/rtglue):
// every identifier of the form noeV<pkg>_<Name> names package-level symbol <Name> of internal/<pkg>
// (with "/" written as "_"; the longest matching package name wins). Methods of kept types are kept too.
func discoverRoots(root string) (map[string][]string, error) {
	shorts := map[string]string{} // short -> dir relative to internal/
	base := filepath.Join(root, "internal")
	err := filepath.Walk(base, func(path string, info os.FileInfo, err error) error {
		if err != nil || !info.IsDir() {
			return err
		}
		ents, _ := os.ReadDir(path)
		has := false
		for _, e := range ents {
			if strings.HasSuffix(e.Name(), ".go") && !strings.HasSuffix(e.Name(), "_test.go") {
				has = true
			}
		}
		if has {
			rel, _ := filepath.Rel(base, path)
			rel = filepath.ToSlash(rel)
			shorts[strings.ReplaceAll(rel, "/", "_")] = rel
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	var names []string
	for k := range shorts {
		names = append(names, k)
	}
	sort.Slice(names, func(i, j int) bool { return len(names[i]) > len(names[j]) })
	re := regexp.MustCompile(`noeV([A-Za-z0-9_]+)`)
	out := map[string][]string{}
	seen := map[string]bool{}
	files, _ := filepath.Glob(filepath.Join(root, "internal", "codegen", "rtglue", "*.txt"))
	for _, f := range files {
		data, err := os.ReadFile(f)
		if err != nil {
			return nil, err
		}
		for _, m := range re.FindAllStringSubmatch(string(data), -1) {
			id := m[1]
			matched := false
			for _, n := range names {
				if strings.HasPrefix(id, n+"_") && len(id) > len(n)+1 {
					sym := id[len(n)+1:]
					key := n + "." + sym
					if !seen[key] {
						seen[key] = true
						out[shorts[n]] = append(out[shorts[n]], sym)
					}
					matched = true
					break
				}
			}
			if !matched {
				return nil, fmt.Errorf("%s: cannot resolve vendored identifier noeV%s", f, id)
			}
		}
	}
	return out, nil
}

type pkgInfo struct {
	path   string // noether/internal/x
	short  string // x or sat_rup
	dir    string
	fset   *token.FileSet
	files  []*ast.File
	names  []string
	tpkg   *types.Package
	info   *types.Info
	imps   map[string]bool // noether imports
	stdimp map[string]string
}

type node struct {
	pkg   *pkgInfo
	file  *ast.File
	decl  ast.Decl // FuncDecl or GenDecl
	spec  ast.Spec // nil for FuncDecl and const groups
	whole bool     // whole GenDecl (const groups)
	objs  []types.Object
	deps  []*node
	keep  bool
	order int
}

type loader struct {
	fset  *token.FileSet
	pkgs  map[string]*pkgInfo
	std   types.Importer
	root  string
	stack []string
}

func (l *loader) Import(path string) (*types.Package, error) {
	if strings.HasPrefix(path, modPath) {
		p, err := l.load(path)
		if err != nil {
			return nil, err
		}
		return p.tpkg, nil
	}
	return l.std.Import(path)
}

func (l *loader) load(path string) (*pkgInfo, error) {
	if p, ok := l.pkgs[path]; ok {
		if p.tpkg == nil {
			return nil, fmt.Errorf("import cycle through %s", path)
		}
		return p, nil
	}
	dir := filepath.Join(l.root, strings.TrimPrefix(path, modPath))
	bp, err := build.Default.ImportDir(dir, 0)
	if err != nil {
		return nil, err
	}
	p := &pkgInfo{path: path, dir: dir, fset: l.fset, imps: map[string]bool{}, stdimp: map[string]string{}}
	p.short = strings.ReplaceAll(strings.TrimPrefix(path, modPath+"internal/"), "/", "_")
	l.pkgs[path] = p
	names := append([]string(nil), bp.GoFiles...)
	sort.Strings(names)
	for _, n := range names {
		f, err := parser.ParseFile(l.fset, filepath.Join(dir, n), nil, parser.SkipObjectResolution)
		if err != nil {
			return nil, err
		}
		p.files = append(p.files, f)
		p.names = append(p.names, n)
		for _, im := range f.Imports {
			ip := strings.Trim(im.Path.Value, "\"")
			if strings.HasPrefix(ip, modPath) {
				p.imps[ip] = true
			} else {
				alias := ""
				if im.Name != nil {
					alias = im.Name.Name
				}
				if alias == "_" || alias == "." {
					return nil, fmt.Errorf("%s: unsupported import form %s", path, im.Path.Value)
				}
				p.stdimp[ip] = alias
			}
		}
	}
	p.info = &types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Selections: map[*ast.SelectorExpr]*types.Selection{}}
	conf := types.Config{Importer: l, Error: func(err error) { fmt.Fprintln(os.Stderr, "typecheck:", err) }}
	p.tpkg, err = conf.Check(path, l.fset, p.files, p.info)
	if err != nil {
		return nil, err
	}
	return p, nil
}

func main() {
	root, _ := os.Getwd()
	outDir := filepath.Join(root, "internal", "codegen", "rtvendor")
	if len(os.Args) > 1 {
		outDir = os.Args[1]
	}
	fset := token.NewFileSet()
	l := &loader{fset: fset, pkgs: map[string]*pkgInfo{}, std: importer.ForCompiler(fset, "source", nil), root: root}
	roots, err := discoverRoots(root)
	if err != nil {
		fatal(err)
	}
	var rootPkgs []string
	for k := range roots {
		rootPkgs = append(rootPkgs, k)
	}
	sort.Strings(rootPkgs)
	for _, k := range rootPkgs {
		if _, err := l.load(modPath + "internal/" + k); err != nil {
			fatal(err)
		}
	}
	// nodes
	objNode := map[types.Object]*node{}
	var all []*node
	byPkg := map[string][]*node{}
	for _, p := range sortedPkgs(l) {
		for fi, f := range p.files {
			for _, d := range f.Decls {
				switch dd := d.(type) {
				case *ast.FuncDecl:
					n := &node{pkg: p, file: f, decl: dd, order: len(all)}
					if obj := p.info.Defs[dd.Name]; obj != nil {
						n.objs = []types.Object{obj}
						objNode[obj] = n
					}
					all = append(all, n)
					byPkg[p.path] = append(byPkg[p.path], n)
				case *ast.GenDecl:
					if dd.Tok == token.IMPORT {
						continue
					}
					if dd.Tok == token.CONST {
						n := &node{pkg: p, file: f, decl: dd, whole: true, order: len(all)}
						for _, s := range dd.Specs {
							for _, nm := range s.(*ast.ValueSpec).Names {
								if obj := p.info.Defs[nm]; obj != nil {
									n.objs = append(n.objs, obj)
									objNode[obj] = n
								}
							}
						}
						all = append(all, n)
						byPkg[p.path] = append(byPkg[p.path], n)
						continue
					}
					for _, s := range dd.Specs {
						n := &node{pkg: p, file: f, decl: dd, spec: s, order: len(all)}
						switch ss := s.(type) {
						case *ast.TypeSpec:
							if obj := p.info.Defs[ss.Name]; obj != nil {
								n.objs = []types.Object{obj}
								objNode[obj] = n
							}
						case *ast.ValueSpec:
							for _, nm := range ss.Names {
								if obj := p.info.Defs[nm]; obj != nil {
									n.objs = append(n.objs, obj)
									objNode[obj] = n
								}
							}
						}
						all = append(all, n)
						byPkg[p.path] = append(byPkg[p.path], n)
					}
				}
			}
			_ = fi
		}
	}
	// methods hang off their receiver type's node
	typeMethods := map[*node][]*node{}
	for _, n := range all {
		fd, ok := n.decl.(*ast.FuncDecl)
		if !ok || fd.Recv == nil {
			continue
		}
		if tn := recvTypeNode(n.pkg, fd, objNode); tn != nil {
			typeMethods[tn] = append(typeMethods[tn], n)
		}
	}
	// edges
	for _, n := range all {
		seen := map[*node]bool{}
		var visit ast.Node
		switch {
		case n.spec != nil:
			visit = n.spec
		default:
			visit = n.decl
		}
		ast.Inspect(visit, func(x ast.Node) bool {
			id, ok := x.(*ast.Ident)
			if !ok {
				return true
			}
			obj := n.pkg.info.Uses[id]
			if obj == nil {
				return true
			}
			if t, ok := objNode[obj]; ok && t != n && !seen[t] {
				seen[t] = true
				n.deps = append(n.deps, t)
			}
			return true
		})
	}
	for t, ms := range typeMethods {
		for _, m := range ms {
			t.deps = append(t.deps, m)
		}
	}
	// roots
	var work []*node
	mark := func(n *node) {
		if !n.keep {
			n.keep = true
			work = append(work, n)
		}
	}
	for _, n := range all {
		if fd, ok := n.decl.(*ast.FuncDecl); ok && fd.Recv == nil && fd.Name.Name == "init" {
			mark(n)
		}
	}
	for k, syms := range roots {
		p := l.pkgs[modPath+"internal/"+k]
		for _, n := range byPkg[p.path] {
			for _, s := range syms {
				if s == "*" {
					if fd, ok := n.decl.(*ast.FuncDecl); ok && fd.Recv != nil {
						continue
					}
					mark(n)
				} else {
					for _, o := range n.objs {
						if o.Name() == s {
							mark(n)
						}
					}
				}
			}
		}
	}
	for len(work) > 0 {
		n := work[len(work)-1]
		work = work[:len(work)-1]
		for _, d := range n.deps {
			mark(d)
		}
	}
	// rename map: package-level objects of vendored packages
	rename := func(obj types.Object) (string, bool) {
		if obj == nil || obj.Pkg() == nil || obj.Parent() == nil || obj.Parent() != obj.Pkg().Scope() {
			return "", false
		}
		if !strings.HasPrefix(obj.Pkg().Path(), modPath) {
			return "", false
		}
		if obj.Name() == "init" || obj.Name() == "_" {
			return "", false
		}
		p := l.pkgs[obj.Pkg().Path()]
		if p == nil {
			return "", false
		}
		if _, isPkg := obj.(*types.PkgName); isPkg {
			return "", false
		}
		return "noeV" + p.short + "_" + obj.Name(), true
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		fatal(err)
	}
	index := map[string]string{}
	var pkgOrder []string
	for _, p := range sortedPkgs(l) {
		var kept []*node
		for _, n := range byPkg[p.path] {
			if n.keep {
				kept = append(kept, n)
			}
		}
		if len(kept) == 0 {
			continue
		}
		var buf bytes.Buffer
		usedStd := map[string]bool{}
		for _, n := range kept {
			rewriteNode(n, p, rename, &buf, fset, usedStd)
		}
		// imports actually used
		var hdr []string
		var stdPaths []string
		for ip := range usedStd {
			stdPaths = append(stdPaths, ip)
		}
		sort.Strings(stdPaths)
		for _, ip := range stdPaths {
			hdr = append(hdr, "//noe:import noestd_"+stdName(ip)+" "+ip)
		}
		var deps []string
		for ip := range p.imps {
			if q := l.pkgs[ip]; q != nil && hasKept(byPkg[ip]) {
				deps = append(deps, q.short)
			}
		}
		sort.Strings(deps)
		hdr = append(hdr, "//noe:deps "+strings.Join(deps, " "))
		out := strings.Join(hdr, "\n") + "\n" + buf.String()
		if err := os.WriteFile(filepath.Join(outDir, p.short+".txt"), []byte(out), 0o644); err != nil {
			fatal(err)
		}
		index[p.short] = fmt.Sprintf("%d decls, %d bytes", len(kept), len(out))
		pkgOrder = append(pkgOrder, p.short)
	}
	for _, k := range pkgOrder {
		fmt.Printf("%-12s %s\n", k, index[k])
	}
}

func hasKept(ns []*node) bool {
	for _, n := range ns {
		if n.keep {
			return true
		}
	}
	return false
}

func stdName(path string) string {
	i := strings.LastIndex(path, "/")
	return path[i+1:]
}

func sortedPkgs(l *loader) []*pkgInfo {
	var ps []*pkgInfo
	for _, p := range l.pkgs {
		ps = append(ps, p)
	}
	sort.Slice(ps, func(i, j int) bool { return ps[i].path < ps[j].path })
	return ps
}

func recvTypeNode(p *pkgInfo, fd *ast.FuncDecl, objNode map[types.Object]*node) *node {
	t := fd.Recv.List[0].Type
	for {
		switch x := t.(type) {
		case *ast.StarExpr:
			t = x.X
			continue
		case *ast.ParenExpr:
			t = x.X
			continue
		case *ast.IndexExpr:
			t = x.X
			continue
		case *ast.IndexListExpr:
			t = x.X
			continue
		case *ast.Ident:
			return objNode[p.info.Uses[x]]
		}
		return nil
	}
}

// rewriteNode renames identifiers of the node in place and prints it.
func rewriteNode(n *node, p *pkgInfo, rename func(types.Object) (string, bool), buf *bytes.Buffer, fset *token.FileSet, usedStd map[string]bool) {
	var root ast.Node
	if n.spec != nil {
		root = n.spec
	} else {
		root = n.decl
	}
	// 1. identifiers (defs and uses)
	ast.Inspect(root, func(x ast.Node) bool {
		switch v := x.(type) {
		case *ast.Ident:
			if obj := p.info.Defs[v]; obj != nil {
				if nn, ok := rename(obj); ok {
					v.Name = nn
				}
			} else if obj := p.info.Uses[v]; obj != nil {
				if pn, ok := obj.(*types.PkgName); ok {
					if !strings.HasPrefix(pn.Imported().Path(), modPath) {
						usedStd[pn.Imported().Path()] = true
						v.Name = "noestd_" + pn.Imported().Name()
					}
				} else if nn, ok := rename(obj); ok {
					v.Name = nn
				}
			}
		case *ast.StructType:
			// embedded fields whose type is renamed would change the field name
			for _, fld := range v.Fields.List {
				if len(fld.Names) != 0 {
					continue
				}
				t := fld.Type
				if se, ok := t.(*ast.StarExpr); ok {
					t = se.X
				}
				if id, ok := t.(*ast.Ident); ok {
					if obj := p.info.Uses[id]; obj != nil {
						if _, ok := rename(obj); ok {
							fatal(fmt.Errorf("%s: embedded field of vendored type %s is not supported", p.path, obj.Name()))
						}
					}
				}
			}
		}
		return true
	})
	// 2. pkg.Name selectors of vendored packages -> plain identifier (post-order, reflective)
	var fix func(v reflect.Value)
	fixExpr := func(e ast.Expr) ast.Expr {
		se, ok := e.(*ast.SelectorExpr)
		if !ok {
			return e
		}
		xid, ok := se.X.(*ast.Ident)
		if !ok {
			return e
		}
		pn, ok := p.info.Uses[xid].(*types.PkgName)
		if !ok || !strings.HasPrefix(pn.Imported().Path(), modPath) {
			return e
		}
		obj := p.info.Uses[se.Sel]
		nn, ok := rename(obj)
		if !ok {
			fatal(fmt.Errorf("%s: cannot resolve %s.%s", p.path, xid.Name, se.Sel.Name))
		}
		return &ast.Ident{Name: nn, NamePos: se.Pos()}
	}
	exprT := reflect.TypeOf((*ast.Expr)(nil)).Elem()
	fix = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Ptr:
			if v.IsNil() {
				return
			}
			fix(v.Elem())
		case reflect.Interface:
			if v.IsNil() {
				return
			}
			if v.Type() == exprT {
				e := v.Interface().(ast.Expr)
				ne := fixExpr(e)
				if ne != e {
					v.Set(reflect.ValueOf(ne))
					return
				}
			}
			fix(v.Elem())
		case reflect.Struct:
			if v.Type() == reflect.TypeOf(ast.Ident{}) || v.Type() == reflect.TypeOf(token.Pos(0)) {
				return
			}
			for i := 0; i < v.NumField(); i++ {
				f := v.Field(i)
				if v.Type().Field(i).Name == "Obj" || v.Type().Field(i).Name == "Scope" || !f.CanSet() {
					continue
				}
				fix(f)
			}
		case reflect.Slice:
			for i := 0; i < v.Len(); i++ {
				fix(v.Index(i))
			}
		}
	}
	fix(reflect.ValueOf(root))
	var b bytes.Buffer
	cfg := printer.Config{Mode: printer.UseSpaces | printer.TabIndent, Tabwidth: 8}
	switch {
	case n.spec != nil:
		gd := n.decl.(*ast.GenDecl)
		single := &ast.GenDecl{Tok: gd.Tok, Specs: []ast.Spec{n.spec}}
		if err := cfg.Fprint(&b, fset, single); err != nil {
			fatal(err)
		}
	default:
		if err := cfg.Fprint(&b, fset, n.decl); err != nil {
			fatal(err)
		}
	}
	src, err := format.Source(append([]byte("package x\n"), b.Bytes()...))
	if err != nil {
		fatal(fmt.Errorf("%s: format: %v\n%s", p.path, err, b.String()))
	}
	buf.Write(bytes.TrimPrefix(src, []byte("package x\n")))
	buf.WriteString("\n")
}

func fatal(err error) {
	fmt.Fprintln(os.Stderr, "vendorrt:", err)
	os.Exit(1)
}
