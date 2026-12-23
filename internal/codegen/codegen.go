// Package codegen is Noether's Level-6 .noe -> Go (-> native / WebAssembly) backend.
//
// It is an UNTRUSTED, stdlib-only compiler: it sits outside the minimal TCB and every
// artifact it produces carries the honest epistemic status CHECKED (never PROVED).
// Equivalence with the reference interpreter is only ever evidenced by bounded
// differential execution (see internal/transval).
//
// Supported .noe subset (anything else is rejected with a precise "unsupported" error):
//
//	top level : const, let (let mut), fn (multi-function, recursion, mutual recursion),
//	            type Name = { f: T, ... } records, statements, theorem/test/bench (kept as comments)
//	types     : Int (int64, overflow-checked), Float (float64), Bool, String, [T], records, ()
//	statements: let/const, x = e, field assignment, return, break, continue, while, for i in a..b / a..=b,
//	            for x in list, if / else if / else (statement and expression), match on literals/_/names/a|b
//	operators : + - * / % ^, == != < <= > >=, && || !, unary -
//	builtins  : println print assert assert_eq abs min max sqrt pow len str to_float floor ceil
//	            idiv floor_div gcd push range
//
// Not supported (reported as errors, never silently miscompiled): arbitrary-precision Int beyond int64,
// exact Rat/Dec literals, Int/Int that is not exact (Noether yields a Rat), maps, tuples, ADTs, lambdas,
// imports, units/dimensions, generics, solve/prove/simulate expressions.
package codegen

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/format"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/types"
)

// Result holds generated Go source and honest epistemic ranks.
type Result struct {
	GoSource      string        `json:"go_source"`
	SourceStatus  kernel.Status `json:"source_status"`
	CodegenStatus kernel.Status `json:"codegen_status"` // Always CHECKED: never PROVED.
	SourceSHA256  string        `json:"source_sha256"`
	GoSHA256      string        `json:"go_sha256"`
	Functions     []string      `json:"functions,omitempty"`
	Theorems      []string      `json:"theorems,omitempty"` // skipped: verified by the kernel, never by Go
}

func sha256Hex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

// EmitGo transpiles a .noe file into standalone, zero-dependency Go source that
// compiles to a native binary or to WebAssembly (GOOS=js GOARCH=wasm).
func EmitGo(file string) (Result, error) {
	src, err := os.ReadFile(file)
	if err != nil {
		return Result{}, fmt.Errorf("codegen: %w", err)
	}
	g, lbag := loader.Load(file)
	return emitGraph(filepath.Base(file), src, g, lbag)
}

// EmitGoSource is EmitGo for in-memory source text (name is only used in diagnostics).
func EmitGoSource(name, src string) (Result, error) {
	g, lbag := loader.LoadFromSource(name, src, loader.LoadOptions{DisableFSImport: true})
	return emitGraph(name, []byte(src), g, lbag)
}

func emitGraph(name string, src []byte, gr *loader.Graph, lbag *diag.Bag) (Result, error) {
	if lbag != nil && lbag.HasErrors() {
		return Result{}, fmt.Errorf("codegen: load errors in %s: %s", name, firstErrors(lbag))
	}
	if gr == nil {
		return Result{}, fmt.Errorf("codegen: no module graph for %s", name)
	}
	if _, tbag := types.CheckProgram(gr, types.Options{Strict: false}); tbag != nil && tbag.HasErrors() {
		return Result{}, fmt.Errorf("codegen: type errors in %s: %s", name, firstErrors(tbag))
	}
	if len(gr.Order) > 1 {
		return Result{}, fmt.Errorf("codegen: unsupported: %s imports other modules (multi-module programs are not supported)", name)
	}
	var f *ast.File
	if m := gr.Modules[gr.Entry]; m != nil && m.File != nil {
		f = m.File
	}
	for _, n := range gr.Order {
		if f == nil {
			if m := gr.Modules[n]; m != nil {
				f = m.File
			}
		}
	}
	if f == nil {
		return Result{}, fmt.Errorf("codegen: empty AST for %s", name)
	}
	res, err := generate(name, src, f)
	if err != nil {
		return Result{}, fmt.Errorf("codegen: unsupported or invalid construct in %s: %w", name, err)
	}
	return res, nil
}

func generate(name string, src []byte, f *ast.File) (res Result, err error) {
	defer func() {
		if r := recover(); r != nil {
			if ce, ok := r.(cgError); ok {
				err = fmt.Errorf("%s", ce.msg)
				return
			}
			panic(r)
		}
	}()
	g := &gen{
		buf:   &strings.Builder{},
		recs:  map[string]*recInfo{},
		alias: map[string]ty{},
		fns:   map[string]*fnSig{},
		pkg:   map[string]bool{},
	}
	g.used = g.pkg
	g.scopes = []map[string]*sym{{}}

	// Pass 1: register type names, then resolve them; collect function signatures.
	var fnDecls []*ast.FnDecl
	var typeDecls []*ast.TypeDecl
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.TypeDecl:
			if len(x.TypeParams) > 0 || len(x.Variants) > 0 {
				g.fail(x, "generic types and sum types (ADTs) are not supported (type %s)", x.Name)
			}
			typeDecls = append(typeDecls, x)
			if _, isRec := x.Alias.(*ast.RecordType); isRec {
				ri := &recInfo{name: x.Name, goName: mangle(x.Name), decl: x}
				g.pkg[ri.goName] = true
				g.recs[x.Name] = ri
				g.recList = append(g.recList, x.Name)
			}
		case *ast.FnDecl:
			if len(x.TypeParams) > 0 {
				g.fail(x, "generic function %s is not supported", x.Name)
			}
			fnDecls = append(fnDecls, x)
		}
	}
	for _, td := range typeDecls {
		switch a := td.Alias.(type) {
		case *ast.RecordType:
			ri := g.recs[td.Name]
			for _, fl := range a.Fields {
				ri.fields = append(ri.fields, recField{name: fl.Name, goName: mangle(fl.Name), t: g.tyOf(fl.Type)})
			}
		default:
			g.alias[td.Name] = g.tyOf(td.Alias)
		}
	}
	for _, fd := range fnDecls {
		if _, dup := g.fns[fd.Name]; dup {
			g.fail(fd, "function %s is declared twice", fd.Name)
		}
		sig := &fnSig{goName: mangle(fd.Name), ret: tUnit}
		for g.pkg[sig.goName] {
			sig.goName += "_"
		}
		g.pkg[sig.goName] = true
		for _, p := range fd.Params {
			if p.Type == nil {
				g.fail(fd, "parameter %s of %s needs a type annotation", p.Name, fd.Name)
			}
			sig.params = append(sig.params, g.tyOf(p.Type))
		}
		if fd.ReturnType != nil {
			sig.ret = g.tyOf(fd.ReturnType)
		}
		g.fns[fd.Name] = sig
		g.fnOrder = append(g.fnOrder, fd.Name)
	}

	// Pass 2: top-level statements -> noeMain (this also types the global bindings).
	var theorems []string
	mainBody := g.capture(func() {
		for _, item := range f.Items {
			switch x := item.(type) {
			case *ast.FnDecl, *ast.TypeDecl, *ast.ModuleDecl:
			case *ast.DimDecl, *ast.UnitDecl:
				g.w("// dimension/unit declaration: type-level only, no runtime representation")
			case *ast.SymDecl:
				g.fail(x, "sym declarations are not supported")
			case *ast.TheoremDecl:
				theorems = append(theorems, x.Name)
				g.stmt(x)
			default:
				g.stmt(item)
			}
		}
	})

	// Pass 3: functions.
	var fnCode strings.Builder
	byName := map[string]*ast.FnDecl{}
	for _, fd := range fnDecls {
		byName[fd.Name] = fd
	}
	for _, nm := range g.fnOrder {
		fd := byName[nm]
		code := g.capture(func() { g.emitFn(fd) })
		fnCode.WriteString(code)
		fnCode.WriteByte('\n')
	}

	var out strings.Builder
	srcSum := sha256Hex(src)
	fmt.Fprintf(&out, "// Code generated by Noether Level-6 Go/WASM transpiler. DO NOT EDIT.\n")
	fmt.Fprintf(&out, "// Source: %s (sha256 %s)\n", name, srcSum)
	out.WriteString("// Epistemic status: CHECKED. Equivalence to the Noether interpreter is only evidenced by\n")
	out.WriteString("// bounded differential execution (internal/transval); this program is never PROVED.\n")
	out.WriteString("// Theorems in the source are verified by the Noether kernel, not by this Go program.\n")
	out.WriteString("package main\n\n")
	out.WriteString(runtimeImports)
	out.WriteString("\n")
	for _, nm := range g.recList {
		out.WriteString(g.recordDecl(g.recs[nm]))
	}
	for _, v := range g.globals {
		out.WriteString(v + "\n")
	}
	out.WriteString("\n")
	out.WriteString(fnCode.String())
	out.WriteString("func noeMain() {\n")
	out.WriteString(mainBody)
	out.WriteString("}\n")
	out.WriteString(runtimeSource)

	formatted, ferr := format.Source([]byte(out.String()))
	if ferr != nil {
		return Result{}, fmt.Errorf("internal error: gofmt failed: %w\n%s", ferr, out.String())
	}
	sort.Strings(theorems)
	return Result{
		GoSource:      string(formatted),
		SourceStatus:  kernel.StatusChecked,
		CodegenStatus: kernel.StatusChecked,
		SourceSHA256:  srcSum,
		GoSHA256:      sha256Hex(formatted),
		Functions:     g.fnOrder,
		Theorems:      theorems,
	}, nil
}

func (g *gen) recordDecl(ri *recInfo) string {
	var b strings.Builder
	fmt.Fprintf(&b, "type %s struct {\n", ri.goName)
	for _, f := range ri.fields {
		fmt.Fprintf(&b, "\t%s %s\n", f.goName, f.t.goType(g))
	}
	b.WriteString("}\n\n")
	fmt.Fprintf(&b, "func (r %s) noeFmt() string {\n\treturn %q", ri.goName, ri.name+" { ")
	for i, f := range ri.fields {
		sep := ", "
		if i == 0 {
			sep = ""
		}
		fmt.Fprintf(&b, " + %q + noeRepr(r.%s)", sep+f.name+": ", f.goName)
	}
	b.WriteString(" + \" }\"\n}\n\n")
	return b.String()
}

func (g *gen) emitFn(fd *ast.FnDecl) {
	sig := g.fns[fd.Name]
	g.inFn = true
	g.fnRet = sig.ret
	g.used = map[string]bool{}
	for k := range g.pkg {
		g.used[k] = true
	}
	g.scopes = []map[string]*sym{g.scopes[0], {}}
	defer func() {
		g.inFn = false
		g.used = g.pkg
		g.scopes = g.scopes[:1]
	}()
	var params []string
	for i, p := range fd.Params {
		s := g.declare(p.Name, sig.params[i])
		params = append(params, s.goName+" "+sig.params[i].goType(g))
	}
	if len(fd.Clauses) > 0 {
		var kinds []string
		for _, c := range fd.Clauses {
			kinds = append(kinds, c.Kind)
		}
		g.w("// contracts (%s) are discharged by the Noether kernel; they are not enforced at runtime here.", strings.Join(kinds, ", "))
	}
	ret := ""
	if sig.ret.k != kUnit {
		ret = " " + sig.ret.goType(g)
	}
	g.w("func %s(%s)%s {", sig.goName, strings.Join(params, ", "), ret)
	g.block(fd.Body, &target{kind: tgRet})
	if sig.ret.k != kUnit {
		g.w("panic(\"noether: function %s ended without a value\")", fd.Name)
	}
	g.w("}")
}

func firstErrors(b *diag.Bag) string {
	var parts []string
	for _, d := range b.Items {
		if d.Severity == "error" {
			parts = append(parts, fmt.Sprintf("%s: %s (%s)", d.Code, d.Message, d.Span))
			if len(parts) == 3 {
				break
			}
		}
	}
	return strings.Join(parts, "; ")
}
