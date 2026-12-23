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
//	            type Name = { f: T, ... } records, statements, theorem/test/bench (kept as comments),
//	            dimension/unit declarations (replayed through the interpreter's own unit registry),
//	            local imports (see below)
//	types     : Int (int64, overflow-checked), Rat (exact, math/big), Float (float64), Bool, String, [T],
//	            records, (), Complex[Rat] (exact ComplexRat), Complex[Float] (ComplexFloat), Qty[D] / Qty[T, D]
//	statements: let/const, x = e, field assignment, return, break, continue, while, for i in a..b / a..=b,
//	            for x in list, if / else if / else (statement and expression), match on literals/_/names/a|b
//	operators : + - * / % ^, == != < <= > >=, && || !, unary -   (Int/Int is an exact Rat; Int widens to Rat)
//	literals  : Int, exact decimals (Rat: 0.1, 3.25, 1e-5), Float (1.5f), unit literals (500 [m]), 'x to [unit]'
//	builtins  : println print assert assert_eq abs min max sqrt pow len str to_float floor ceil
//	            idiv floor_div gcd push range int rat num den complex complex_f64 c_re c_im c_conj c_abs2
//	            c_abs c_arg c_exp c_sqrt
//
// Exact numbers: Rat is an immutable *big.Rat; Complex[Rat] is the interpreter's exact ComplexRat (pairs of
// *big.Rat); Complex[Float] reproduces ComplexFloat bit-for-bit (the product/sum formulas of internal/num;
// division, pow, exp and sqrt use Go's complex128 runtime exactly like the interpreter). Qty values carry
// the interpreter's display state (SI magnitude, unit label, 'to' display scale) at runtime while the
// dimension is tracked statically; dimensional consistency itself is established by the Noether type
// checker, which runs before codegen. Output formatting matches 'noether run'.
//
// Imports: every module of the loader's graph (relative "path" / dotted imports, dependencies first) is
// merged into ONE self-contained Go program. Because the reference interpreter evaluates all modules in one
// global namespace, a top-level name defined in two modules is rejected as unsupported rather than merged.
// Import aliases (import "m" as x) are not supported (the interpreter itself cannot resolve them).
//
// Not supported (reported as errors, never silently miscompiled): arbitrary-precision Int beyond int64,
// maps, tuples, ADTs, lambdas/closures, generics, sym, Interval results (sqrt of exact numbers, c_abs/c_exp
// of an exact Complex, units with a pi factor such as deg), Complex[Interval], Qty of Complex, solve/prove/
// simulate expressions, and any builtin outside the list above. Where the interpreter itself fails at runtime
// (e.g. negating a Complex) the compiled program fails with the same error class.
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
	"noether/internal/dim"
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
	// Modules lists the source files merged into the program, dependencies first, entry last
	// (names relative to the entry file's directory). A single-file program has exactly one entry.
	Modules []string `json:"modules,omitempty"`
	// SourceBundle is the exact byte string SourceSHA256 digests: the source itself for a single file,
	// otherwise every module's text in load order with "// ---- module <name> ----" separators.
	SourceBundle string `json:"-"`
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
	res, err := emitGraphInner(name, src, gr, lbag)
	return res, err
}

func emitGraphInner(name string, src []byte, gr *loader.Graph, lbag *diag.Bag) (Result, error) {
	if lbag != nil && lbag.HasErrors() {
		return Result{}, fmt.Errorf("codegen: load errors in %s: %s", name, firstErrors(lbag))
	}
	if gr == nil {
		return Result{}, fmt.Errorf("codegen: no module graph for %s", name)
	}
	if _, tbag := types.CheckProgram(gr, types.Options{Strict: false}); tbag != nil && tbag.HasErrors() {
		return Result{}, fmt.Errorf("codegen: type errors in %s: %s", name, firstErrors(tbag))
	}
	var f *ast.File
	bundle := src
	modules := []string{name}
	if len(gr.Order) > 1 {
		var err error
		f, bundle, modules, err = mergeModules(name, gr)
		if err != nil {
			return Result{}, fmt.Errorf("codegen: unsupported: %w", err)
		}
	} else {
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
	}
	if f == nil {
		return Result{}, fmt.Errorf("codegen: empty AST for %s", name)
	}
	res, err := generate(name, bundle, f)
	if err != nil {
		return Result{}, fmt.Errorf("codegen: unsupported or invalid construct in %s: %w", name, err)
	}
	res.Modules = modules
	res.SourceBundle = string(bundle)
	return res, nil
}

// topNames lists the global names a module's top level defines.
func topNames(f *ast.File) []string {
	var out []string
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.FnDecl:
			out = append(out, "fn "+x.Name)
		case *ast.TypeDecl:
			out = append(out, "type "+x.Name)
			for _, v := range x.Variants {
				out = append(out, "variant "+v.Name)
			}
		case *ast.LetDecl:
			out = append(out, "binding "+x.Name)
		case *ast.ConstDecl:
			out = append(out, "binding "+x.Name)
		case *ast.DimDecl:
			out = append(out, "dimension "+x.Name)
		case *ast.UnitDecl:
			out = append(out, "unit "+x.Name)
		}
	}
	return out
}

// SourceBundle returns the exact source bytes a program's digest covers: the file itself when it has
// no imports, otherwise every module of its import graph (dependencies first) with module separators.
// It is what Result.SourceBundle holds, exposed so callers (internal/transval) can digest and seal the
// full multi-file source without compiling.
func SourceBundle(file string) (bundle []byte, modules []string, err error) {
	src, err := os.ReadFile(file)
	if err != nil {
		return nil, nil, fmt.Errorf("codegen: %w", err)
	}
	g, lbag := loader.Load(file)
	if g == nil || (lbag != nil && lbag.HasErrors()) {
		return src, []string{filepath.Base(file)}, nil // unresolved imports: digest the entry file only
	}
	if len(g.Order) <= 1 {
		return src, []string{filepath.Base(file)}, nil
	}
	b, mods := bundleOf(g)
	return b, mods, nil
}

func bundleOf(gr *loader.Graph) ([]byte, []string) {
	entryDir := filepath.Dir(gr.Entry)
	var bundle strings.Builder
	var mods []string
	for _, p := range gr.Order {
		m := gr.Modules[p]
		if m == nil {
			continue
		}
		rel, err := filepath.Rel(entryDir, p)
		if err != nil {
			rel = filepath.Base(p)
		}
		rel = filepath.ToSlash(rel)
		fmt.Fprintf(&bundle, "// ---- module %s ----\n%s", rel, m.Source)
		if !strings.HasSuffix(m.Source, "\n") {
			bundle.WriteByte('\n')
		}
		mods = append(mods, rel)
	}
	return []byte(bundle.String()), mods
}

// mergeModules flattens the loader's module graph (dependencies first) into one AST. The reference
// interpreter runs every module into one global environment, so the flattening is semantics-preserving
// as long as no top-level name is defined twice; any clash is rejected.
func mergeModules(name string, gr *loader.Graph) (*ast.File, []byte, []string, error) {
	entryDir := filepath.Dir(gr.Entry)
	merged := &ast.File{Path: gr.Entry}
	owner := map[string]string{}
	bundle, mods := bundleOf(gr)
	for _, p := range gr.Order {
		m := gr.Modules[p]
		if m == nil || m.File == nil {
			continue
		}
		rel, err := filepath.Rel(entryDir, p)
		if err != nil {
			rel = filepath.Base(p)
		}
		rel = filepath.ToSlash(rel)
		for _, n := range topNames(m.File) {
			if prev, dup := owner[n]; dup && prev != rel {
				return nil, nil, nil, fmt.Errorf("%s is defined in both %s and %s (the interpreter evaluates modules in one global namespace; cross-module redefinition is not supported)", n, prev, rel)
			}
			owner[n] = rel
		}
		for _, imp := range m.File.Imports {
			if imp.Alias != "" {
				return nil, nil, nil, fmt.Errorf("import alias %q in %s (qualified module access is not supported by the interpreter or codegen)", imp.Alias, rel)
			}
			if len(imp.Names) > 0 {
				return nil, nil, nil, fmt.Errorf("selective import list in %s is not supported", rel)
			}
		}
		merged.Items = append(merged.Items, m.File.Items...)
		if p == gr.Entry {
			merged.Span = m.File.Span
		}
	}
	if len(merged.Items) == 0 && len(mods) == 0 {
		return nil, nil, nil, fmt.Errorf("no modules in graph of %s", name)
	}
	return merged, bundle, mods, nil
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
		buf:        &strings.Builder{},
		recs:       map[string]*recInfo{},
		adts:       map[string]*adtInfo{},
		variants:   map[string]*adtVariant{},
		tuples:     map[string]*tupleInfo{},
		untypedFns: map[string]*ast.FnDecl{},
		monos:      map[string]*monoSpec{},
		alias:      map[string]ty{},
		fns:        map[string]*fnSig{},
		pkg:        map[string]bool{},
	}
	g.used = g.pkg
	g.scopes = []map[string]*sym{{}}
	g.reg = dim.NewRegistry()
	g.dimVecs = map[string]dim.Vec{}

	// Pass 0: replay dimension/unit declarations (the interpreter hoists them before anything else).
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.DimDecl:
			if x.Dim == nil {
				if _, err := g.reg.DefineCustomBase(x.Name); err != nil {
					g.fail(x, "dimension %s: %v", x.Name, err)
				}
				continue
			}
			v, err := g.reg.EvalDimExpr(ast.PrintNode(x.Dim))
			if err == nil {
				err = g.reg.DefineDim(x.Name, v)
			}
			if err != nil {
				g.fail(x, "dimension %s: %v", x.Name, err)
			}
		case *ast.UnitDecl:
			if x.Def == nil {
				continue
			}
			u, err := g.reg.EvalUnitExpr(ast.PrintNode(x.Def))
			if err == nil {
				u.Name = x.Name
				err = g.reg.DefineUnit(x.Name, u)
			}
			if err != nil {
				g.fail(x, "unit %s: %v", x.Name, err)
			}
		}
	}

	// Pass 1: register type names, then resolve them; collect function signatures.
	var fnDecls []*ast.FnDecl
	var typeDecls []*ast.TypeDecl
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.TypeDecl:
			if len(x.TypeParams) > 0 {
				g.fail(x, "generic types are not supported (type %s)", x.Name)
			}
			typeDecls = append(typeDecls, x)
			if len(x.Variants) > 0 {
				ai := &adtInfo{name: x.Name, goName: mangle(x.Name), decl: x}
				g.pkg[ai.goName] = true
				g.adts[x.Name] = ai
				g.adtList = append(g.adtList, x.Name)
			} else if _, isRec := x.Alias.(*ast.RecordType); isRec {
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
		if len(td.Variants) > 0 {
			ai := g.adts[td.Name]
			for i, v := range td.Variants {
				av := &adtVariant{
					adtName:  td.Name,
					name:     v.Name,
					tag:      i,
					isTuple:  v.IsTuple,
					isRecord: v.IsRecord,
				}
				for _, tt := range v.TupleTypes {
					av.tupleTypes = append(av.tupleTypes, g.tyOf(tt))
				}
				for _, fl := range v.Fields {
					av.fields = append(av.fields, recField{name: fl.Name, goName: mangle(fl.Name), t: g.tyOf(fl.Type)})
				}
				ai.variants = append(ai.variants, av)
				g.variants[v.Name] = av
			}
			continue
		}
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
		hasUntyped := false
		for _, p := range fd.Params {
			if p.Type == nil {
				hasUntyped = true
				break
			}
		}
		if hasUntyped || (fd.ReturnType == nil && blockReturnsValue(fd.Body)) {
			g.untypedFns[fd.Name] = fd
			continue
		}
		for _, p := range fd.Params {
			sig.params = append(sig.params, g.tyOf(p.Type))
		}
		if fd.ReturnType != nil {
			sig.ret = g.tyOf(fd.ReturnType)
		}
		g.fns[fd.Name] = sig
		g.fnOrder = append(g.fnOrder, fd.Name)
	}
	{
		typed := map[string]bool{}
		for nm := range g.fns {
			typed[nm] = true
		}
		plan, perr := planSteps(string(src), fnDecls, typed)
		if perr != nil {
			g.fail(nil, "%s", perr.Error())
		}
		if plan != nil {
			g.steps = plan
			g.globals = append(g.globals, "var noeSteps int64")
		}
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
				for _, nm := range x.Names {
					s := g.declare(nm, tSym)
					g.globals = append(g.globals, fmt.Sprintf("var %s *noeSym", s.goName))
					g.w("%s = noeSymVar(%q)", s.goName, nm)
				}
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
	var body strings.Builder
	for _, nm := range g.recList {
		body.WriteString(g.recordDecl(g.recs[nm]))
	}
	for _, nm := range g.adtList {
		body.WriteString(g.adtDecl(g.adts[nm]))
	}
	for _, tk := range g.tupleOrder {
		body.WriteString(g.tupleDecl(g.tuples[tk]))
	}
	for _, v := range g.globals {
		body.WriteString(v + "\n")
	}
	body.WriteString("\n")
	body.WriteString(fnCode.String())
	body.WriteString(g.monoCode.String())
	body.WriteString("func noeMain() {\n")
	body.WriteString(mainBody)
	body.WriteString("}\n")
	// The extended runtime (Rat / Complex / Qty) is linked in only when the program uses it, so
	// programs outside those features keep byte-identical generated Go.
	bodyStr := body.String()
	for i := len(g.unks) - 1; i >= 0; i-- {
		u := g.unks[i]
		if u.res == nil {
			return Result{}, fmt.Errorf("codegen: cannot infer the element type of an empty list in %s; add a type annotation", name)
		}
		bodyStr = strings.ReplaceAll(bodyStr, fmt.Sprintf("noeUNK%d", u.id), u.res.goType(g))
	}
	gImports, gSrc := glueRuntime(bodyStr)
	scanStr := bodyStr + gSrc
	domRt := emitDomainRuntime(scanStr)
	useExt := usesExtendedRuntime(scanStr) || usesDomainExtendedBig(scanStr)
	vImports, vSrc := vendorRuntime(scanStr + domRt)
	if vSrc != "" || gSrc != "" {
		useExt = true
	}
	vImports = append(gImports, vImports...)
	out.WriteString("package main\n\n")
	if useExt {
		out.WriteString(mergeImports(runtimeFeatureImports, vImports))
	} else {
		out.WriteString(runtimeImports)
	}
	out.WriteString("\n")
	out.WriteString(bodyStr)
	out.WriteString(runtimeSource)
	if useExt {
		out.WriteString(runtimeFeatureSource)
	}
	if domRt != "" {
		out.WriteString(domRt)
	}
	if gSrc != "" {
		out.WriteString(gSrc)
	}
	if vSrc != "" {
		out.WriteString(vSrc)
	}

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

// usesExtendedRuntime reports whether generated code references the Rat/Complex/Qty runtime.
func usesExtendedRuntime(code string) bool {
	for _, m := range []string{"noebig.", "noeCx", "noeCf", "noeQ", "noeNArith", "noeNCmp", "noeNNeg", "noeNAbs",
		"noeRat", "noeRStr", "noeRAdd", "noeRSub", "noeRMul", "noeRDiv", "noeRNeg", "noeRAbs", "noeRPow", "noeRFloor", "noeRCeil",
		"noeRTrunc", "noeRNum", "noeRDen", "noeRToF", "noeRMin", "noeRMax", "noeEqX", "noeAssertEqX", "noeDispX", "noeReprX", "noeFailT"} {
		if strings.Contains(code, m) {
			return true
		}
	}
	return false
}

func (g *gen) recordDecl(ri *recInfo) string {
	var b strings.Builder
	fmt.Fprintf(&b, "type %s struct {\n", ri.goName)
	hasNew := false
	for _, f := range ri.fields {
		fmt.Fprintf(&b, "\t%s %s\n", f.goName, f.t.goType(g))
		if f.t.hasNew(g) {
			hasNew = true
		}
	}
	b.WriteString("}\n\n")
	repr := "noeRepr"
	if hasNew {
		repr = "noeReprX"
	}
	fmt.Fprintf(&b, "func (r %s) noeFmt() string {\n\treturn %q", ri.goName, ri.name+" { ")
	for i, f := range ri.fields {
		sep := ", "
		if i == 0 {
			sep = ""
		}
		fmt.Fprintf(&b, " + %q + %s(r.%s)", sep+f.name+": ", repr, f.goName)
	}
	b.WriteString(" + \" }\"\n}\n\n")
	if hasNew {
		fmt.Fprintf(&b, "func (r %s) noeEq(o any) bool {\n\ty, ok := o.(%s)\n\treturn ok", ri.goName, ri.goName)
		for _, f := range ri.fields {
			fmt.Fprintf(&b, " && noeEqX(r.%s, y.%s)", f.goName, f.goName)
		}
		b.WriteString("\n}\n\n")
	}
	return b.String()
}

func (g *gen) emitFn(fd *ast.FnDecl) {
	sig := g.fns[fd.Name]
	g.inFn = true
	g.fnRet = sig.ret
	g.stepOn = g.steps != nil && g.steps.inst[fd.Name]
	g.stepDebt = 0
	g.used = map[string]bool{}
	for k := range g.pkg {
		g.used[k] = true
	}
	g.scopes = []map[string]*sym{g.scopes[0], {}}
	defer func() {
		g.inFn = false
		g.stepOn = false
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
	g.stepAdd(1) // implicit RETURN epilogue (reached only when the body falls through)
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

func blockReturnsValue(b *ast.Block) bool {
	if b == nil {
		return false
	}
	if b.Tail != nil {
		return true
	}
	for _, st := range b.Stmts {
		switch s := st.(type) {
		case *ast.ReturnStmt:
			if s.Value != nil {
				return true
			}
		case *ast.ExprStmt:
			if exprReturnsValue(s.Expr) {
				return true
			}
		case *ast.WhileStmt:
			if blockReturnsValue(s.Body) {
				return true
			}
		case *ast.ForStmt:
			if blockReturnsValue(s.Body) {
				return true
			}
		}
	}
	return false
}

func exprReturnsValue(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.IfExpr:
		if blockReturnsValue(x.Then) {
			return true
		}
		if x.Else != nil {
			return exprReturnsValue(x.Else)
		}
	case *ast.Block:
		return blockReturnsValue(x)
	}
	return false
}
