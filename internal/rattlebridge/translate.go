// Package rattlebridge translates a supported core subset of Noether (.noe)
// into Rattle (.rt) source code so Rattle's external checker can inspect it.
//
// Rattle stays strictly outside the Noether Go module and outside the minimal TCB.
// If no Rattle executable is available, CheckerStatus is recorded honestly as
// UNKNOWN ("not checked"). A Rattle result is NEVER recorded as Noether PROVED
// or CERTIFIED.
package rattlebridge

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/types"
)

// Result holds the emitted Rattle source, optional Bazel scaffold, and honest checker status.
type Result struct {
	RattleSource    string        `json:"rattle_source"`
	BuildBazel      string        `json:"build_bazel"`
	SourceSHA256    string        `json:"source_sha256"`
	RattleSHA256    string        `json:"rattle_sha256"`
	CheckerStatus   kernel.Status `json:"checker_status"`
	CheckerPath     string        `json:"checker_path,omitempty"`
	CheckerNote     string        `json:"checker_note"`
	CheckerCommands []string      `json:"checker_commands,omitempty"`
	HasContracts    bool          `json:"has_contracts"`
}

type rbError struct{ msg string }

type emitter struct {
	buf          strings.Builder
	indent       int
	hasContracts bool
	enums        map[string]string // variant name -> enum type name
}

func (e *emitter) fail(n ast.Node, format string, a ...any) {
	loc := ""
	if n != nil {
		sp := n.GetSpan()
		loc = fmt.Sprintf("%d:%d: ", sp.Line, sp.Col)
	}
	panic(rbError{loc + fmt.Sprintf(format, a...)})
}

func (e *emitter) pad() {
	for i := 0; i < e.indent; i++ {
		e.buf.WriteString("    ")
	}
}

func (e *emitter) line(format string, a ...any) {
	e.pad()
	fmt.Fprintf(&e.buf, format, a...)
	e.buf.WriteByte('\n')
}

func shaHex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

// TranslateFile translates a .noe file into Rattle (.rt) source.
func TranslateFile(path string) (Result, error) {
	src, err := os.ReadFile(path)
	if err != nil {
		return Result{}, fmt.Errorf("rattlebridge: %w", err)
	}
	gr, lbag := loader.Load(path)
	return translateGraph(filepath.Base(path), src, gr, lbag)
}

// TranslateSource translates in-memory .noe source text into Rattle (.rt) source.
func TranslateSource(name, src string) (Result, error) {
	gr, lbag := loader.LoadFromSource(name, src, loader.LoadOptions{DisableFSImport: true})
	return translateGraph(name, []byte(src), gr, lbag)
}

func translateGraph(name string, src []byte, gr *loader.Graph, lbag *diag.Bag) (res Result, err error) {
	if lbag != nil && lbag.HasErrors() {
		return Result{}, fmt.Errorf("rattlebridge: load errors in %s", name)
	}
	if gr == nil {
		return Result{}, fmt.Errorf("rattlebridge: empty module graph for %s", name)
	}
	if _, tbag := types.CheckProgram(gr, types.Options{Strict: false}); tbag != nil && tbag.HasErrors() {
		return Result{}, fmt.Errorf("rattlebridge: type errors in %s: %v", name, tbag.Items)
	}
	var f *ast.File
	if m := gr.Modules[gr.Entry]; m != nil {
		f = m.File
	}
	if f == nil {
		return Result{}, fmt.Errorf("rattlebridge: empty AST for %s", name)
	}

	defer func() {
		if r := recover(); r != nil {
			if re, ok := r.(rbError); ok {
				err = fmt.Errorf("rattlebridge: unsupported construct in %s: %s", name, re.msg)
				return
			}
			panic(r)
		}
	}()

	em := &emitter{enums: map[string]string{}}
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.TypeDecl:
			for _, v := range x.Variants {
				em.enums[v.Name] = x.Name
			}
		case *ast.FnDecl:
			if len(x.Clauses) > 0 {
				em.hasContracts = true
			}
		}
	}

	em.line("// Translated from Noether (%s) to Rattle by internal/rattlebridge.", name)
	em.line("// Epistemic status: UNKNOWN until checked by an external Rattle binary (never Noether PROVED).")
	em.line("#![targets(\"x86_64-linux\")]")
	if !em.hasContracts {
		em.line("#![dialect(Rust)]")
	}
	em.buf.WriteByte('\n')

	var mainItems []ast.Node
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.TypeDecl:
			em.emitTypeDecl(x)
			em.buf.WriteByte('\n')
		case *ast.FnDecl:
			em.emitFnDecl(x)
			em.buf.WriteByte('\n')
		case *ast.TheoremDecl:
			em.line("// theorem %s: discharged in Noether, not re-proved in Rattle here", x.Name)
		case *ast.SymDecl:
			em.fail(x, "sym declarations are outside the Rattle core subset")
		case *ast.DimDecl, *ast.UnitDecl, *ast.ModuleDecl:
			em.line("// type-level declaration omitted in Rattle translation")
		default:
			mainItems = append(mainItems, item)
		}
	}

	if len(mainItems) > 0 {
		em.line("pub fn main() {")
		em.indent++
		for _, st := range mainItems {
			em.emitStmt(st)
		}
		em.indent--
		em.line("}")
	}

	rtSrc := em.buf.String()
	crateName := strings.TrimSuffix(filepath.Base(name), filepath.Ext(name))
	crateName = strings.ReplaceAll(crateName, "-", "_")
	if crateName == "" {
		crateName = "noether_translated"
	}
	buildBazel := fmt.Sprintf(
		"load(\"@rattle//bazel:rules.bzl\", \"rattle_binary\")\n\nrattle_binary(\n    name = %q,\n    deps = [\"@rattle//library/std\"],\n)\n",
		crateName,
	)

	return Result{
		RattleSource:  rtSrc,
		BuildBazel:    buildBazel,
		SourceSHA256:  shaHex(src),
		RattleSHA256:  shaHex([]byte(rtSrc)),
		CheckerStatus: kernel.StatusUnknown,
		CheckerNote:   "UNKNOWN / not checked (translation only)",
		HasContracts:  em.hasContracts,
	}, nil
}

func (e *emitter) rtType(te ast.TypeExpr) string {
	switch x := te.(type) {
	case *ast.NamedType:
		if len(x.Args) > 0 {
			if x.Name == "List" && len(x.Args) == 1 {
				if et, ok := x.Args[0].(ast.TypeExpr); ok {
					return "Vec<" + e.rtType(et) + ">"
				}
			}
			e.fail(te, "generic type %s is not supported in Rattle translation", x.Name)
		}
		switch x.Name {
		case "Int":
			return "i64"
		case "Float":
			return "f64"
		case "Bool":
			return "bool"
		case "String":
			return "String"
		case "Unit":
			return "()"
		case "Rat", "Complex", "Qty":
			e.fail(te, "exact/symbolic numeric type %s is outside the Rattle core subset", x.Name)
		default:
			return x.Name
		}
	case *ast.ListType:
		return "Vec<" + e.rtType(x.Elem) + ">"
	case *ast.TupleType:
		if len(x.Elems) == 0 {
			return "()"
		}
		parts := make([]string, len(x.Elems))
		for i, et := range x.Elems {
			parts[i] = e.rtType(et)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case *ast.RefineType:
		return e.rtType(x.Base)
	}
	e.fail(te, "unsupported type %T in Rattle translation", te)
	return ""
}

func (e *emitter) emitTypeDecl(td *ast.TypeDecl) {
	if len(td.TypeParams) > 0 {
		e.fail(td, "generic type %s is not supported in Rattle translation", td.Name)
	}
	if len(td.Variants) > 0 {
		e.line("pub enum %s {", td.Name)
		e.indent++
		for _, v := range td.Variants {
			switch {
			case v.IsTuple && len(v.TupleTypes) > 0:
				ts := make([]string, len(v.TupleTypes))
				for i, tt := range v.TupleTypes {
					ts[i] = e.rtType(tt)
				}
				e.line("%s(%s),", v.Name, strings.Join(ts, ", "))
			case v.IsRecord && len(v.Fields) > 0:
				fs := make([]string, len(v.Fields))
				for i, f := range v.Fields {
					fs[i] = f.Name + ": " + e.rtType(f.Type)
				}
				e.line("%s { %s },", v.Name, strings.Join(fs, ", "))
			default:
				e.line("%s,", v.Name)
			}
		}
		e.indent--
		e.line("}")
		return
	}
	if rt, ok := td.Alias.(*ast.RecordType); ok {
		e.line("pub struct %s {", td.Name)
		e.indent++
		for _, f := range rt.Fields {
			e.line("pub %s: %s,", f.Name, e.rtType(f.Type))
		}
		e.indent--
		e.line("}")
		return
	}
	e.line("pub type %s = %s;", td.Name, e.rtType(td.Alias))
}

func (e *emitter) emitFnDecl(fd *ast.FnDecl) {
	if len(fd.TypeParams) > 0 {
		e.fail(fd, "generic function %s is not supported in Rattle translation", fd.Name)
	}
	var params []string
	for _, p := range fd.Params {
		if p.Type == nil {
			e.fail(fd, "untyped parameter %s in %s is not supported in Rattle translation", p.Name, fd.Name)
		}
		params = append(params, p.Name+": "+e.rtType(p.Type))
	}
	ret := ""
	if fd.ReturnType != nil {
		rt := e.rtType(fd.ReturnType)
		if rt != "()" {
			ret = " -> " + rt
		}
	}
	e.line("pub fn %s(%s)%s", fd.Name, strings.Join(params, ", "), ret)
	for _, c := range fd.Clauses {
		switch c.Kind {
		case "requires":
			e.line("    requires { %s }", e.rtExpr(c.Expr))
		case "ensures":
			e.line("    ensures { %s }", e.rtExpr(c.Expr))
		default:
			e.line("    // %s: %s", c.Kind, e.rtExpr(c.Expr))
		}
	}
	e.line("{")
	e.indent++
	e.emitBlockBody(fd.Body)
	e.indent--
	e.line("}")
}

func (e *emitter) emitBlockBody(b *ast.Block) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		e.emitStmt(st)
	}
	if b.Tail != nil {
		e.line("%s", e.rtExpr(b.Tail))
	}
}

func (e *emitter) emitStmt(n ast.Node) {
	switch s := n.(type) {
	case *ast.LetDecl:
		mut := ""
		if s.Mutable {
			mut = "mut "
		}
		tyAnn := ""
		if s.Type != nil {
			tyAnn = ": " + e.rtType(s.Type)
		}
		e.line("let %s%s%s = %s;", mut, s.Name, tyAnn, e.rtExpr(s.Value))
	case *ast.ConstDecl:
		tyAnn := ""
		if s.Type != nil {
			tyAnn = ": " + e.rtType(s.Type)
		}
		e.line("let %s%s = %s;", s.Name, tyAnn, e.rtExpr(s.Value))
	case *ast.AssignStmt:
		e.line("%s = %s;", e.rtExpr(s.Target), e.rtExpr(s.Value))
	case *ast.ReturnStmt:
		if s.Value == nil {
			e.line("return;")
		} else {
			e.line("return %s;", e.rtExpr(s.Value))
		}
	case *ast.BreakStmt:
		e.line("break;")
	case *ast.ContinueStmt:
		e.line("continue;")
	case *ast.WhileStmt:
		for _, c := range s.Clauses {
			e.line("// loop %s: %s", c.Kind, e.rtExpr(c.Expr))
		}
		e.line("while %s {", e.rtExpr(s.Cond))
		e.indent++
		e.emitBlockBody(s.Body)
		e.indent--
		e.line("}")
	case *ast.ForStmt:
		e.line("for %s in %s {", s.Var, e.rtExpr(s.Iter))
		e.indent++
		e.emitBlockBody(s.Body)
		e.indent--
		e.line("}")
	case *ast.ExprStmt:
		if ie, ok := s.Expr.(*ast.IfExpr); ok {
			e.emitIfStmt(ie)
			return
		}
		e.line("%s;", e.rtExpr(s.Expr))
	case *ast.TheoremDecl:
		e.line("// theorem %s", s.Name)
	default:
		e.fail(n, "unsupported statement %T in Rattle translation", n)
	}
}

func (e *emitter) emitIfStmt(ie *ast.IfExpr) {
	e.line("if %s {", e.rtExpr(ie.Cond))
	e.indent++
	e.emitBlockBody(ie.Then)
	e.indent--
	for cur := ie.Else; cur != nil; {
		switch el := cur.(type) {
		case *ast.Block:
			e.line("} else {")
			e.indent++
			e.emitBlockBody(el)
			e.indent--
			cur = nil
		case *ast.IfExpr:
			e.line("} else if %s {", e.rtExpr(el.Cond))
			e.indent++
			e.emitBlockBody(el.Then)
			e.indent--
			cur = el.Else
		default:
			e.fail(cur, "unsupported else branch %T", cur)
		}
	}
	e.line("}")
}

func (e *emitter) rtPat(p ast.Pattern) string {
	switch x := p.(type) {
	case *ast.WildcardPat:
		return "_"
	case *ast.IdentPat:
		if en, ok := e.enums[x.Name]; ok {
			return en + "::" + x.Name
		}
		return x.Name
	case *ast.LitPat:
		return e.rtExpr(x.Value)
	case *ast.VariantPat:
		prefix := x.Name
		if en, ok := e.enums[x.Name]; ok {
			prefix = en + "::" + x.Name
		}
		args := make([]string, len(x.Args))
		for i, a := range x.Args {
			args[i] = e.rtPat(a)
		}
		return prefix + "(" + strings.Join(args, ", ") + ")"
	case *ast.TuplePat:
		es := make([]string, len(x.Elems))
		for i, a := range x.Elems {
			es[i] = e.rtPat(a)
		}
		return "(" + strings.Join(es, ", ") + ")"
	case *ast.OrPat:
		alts := make([]string, len(x.Alts))
		for i, a := range x.Alts {
			alts[i] = e.rtPat(a)
		}
		return strings.Join(alts, " | ")
	}
	e.fail(p, "unsupported pattern %T in Rattle translation", p)
	return ""
}

func (e *emitter) rtExpr(ex ast.Expr) string {
	switch x := ex.(type) {
	case *ast.IntLit:
		return strings.ReplaceAll(x.Raw, "_", "")
	case *ast.FloatLit:
		return strings.TrimRight(strings.ReplaceAll(x.Raw, "_", ""), "fF")
	case *ast.StringLit:
		return strconv.Quote(x.Value)
	case *ast.BoolLit:
		return strconv.FormatBool(x.Value)
	case *ast.IdentExpr:
		if en, ok := e.enums[x.Name]; ok {
			return en + "::" + x.Name
		}
		return x.Name
	case *ast.UnaryExpr:
		return "(" + x.Op + e.rtExpr(x.Operand) + ")"
	case *ast.BinaryExpr:
		if x.Op == ".." || x.Op == "..=" {
			return e.rtExpr(x.Left) + x.Op + e.rtExpr(x.Right)
		}
		return "(" + e.rtExpr(x.Left) + " " + x.Op + " " + e.rtExpr(x.Right) + ")"
	case *ast.IndexExpr:
		return e.rtExpr(x.Target) + "[" + e.rtExpr(x.Index) + " as usize]"
	case *ast.FieldExpr:
		return e.rtExpr(x.Target) + "." + x.Field
	case *ast.ListExpr:
		parts := make([]string, len(x.Elems))
		for i, el := range x.Elems {
			parts[i] = e.rtExpr(el)
		}
		return "vec![" + strings.Join(parts, ", ") + "]"
	case *ast.TupleExpr:
		if len(x.Elems) == 0 {
			return "()"
		}
		parts := make([]string, len(x.Elems))
		for i, el := range x.Elems {
			parts[i] = e.rtExpr(el)
		}
		return "(" + strings.Join(parts, ", ") + ")"
	case *ast.RecordExpr:
		if x.TypeName == "" {
			e.fail(x, "anonymous record literals are not supported in Rattle translation")
		}
		parts := make([]string, len(x.Fields))
		for i, f := range x.Fields {
			if f.Value == nil {
				parts[i] = f.Name
			} else {
				parts[i] = f.Name + ": " + e.rtExpr(f.Value)
			}
		}
		return x.TypeName + " { " + strings.Join(parts, ", ") + " }"
	case *ast.CallExpr:
		return e.rtCall(x)
	case *ast.IfExpr:
		thenStr := e.rtBlockExpr(x.Then)
		if x.Else == nil {
			return fmt.Sprintf("if %s { %s }", e.rtExpr(x.Cond), thenStr)
		}
		elseStr := ""
		if blk, ok := x.Else.(*ast.Block); ok {
			elseStr = "{ " + e.rtBlockExpr(blk) + " }"
		} else {
			elseStr = e.rtExpr(x.Else)
		}
		return fmt.Sprintf("if %s { %s } else %s", e.rtExpr(x.Cond), thenStr, elseStr)
	case *ast.MatchExpr:
		var arms []string
		for _, a := range x.Arms {
			body := e.rtExpr(a.Body)
			if blk, ok := a.Body.(*ast.Block); ok {
				body = "{ " + e.rtBlockExpr(blk) + " }"
			}
			arms = append(arms, e.rtPat(a.Pattern)+" => "+body)
		}
		return fmt.Sprintf("match %s { %s }", e.rtExpr(x.Target), strings.Join(arms, ", "))
	case *ast.Block:
		return "{ " + e.rtBlockExpr(x) + " }"
	}
	e.fail(ex, "unsupported expression %T in Rattle translation", ex)
	return ""
}

func (e *emitter) rtBlockExpr(b *ast.Block) string {
	if b == nil {
		return ""
	}
	var parts []string
	for _, st := range b.Stmts {
		sub := &emitter{enums: e.enums}
		sub.emitStmt(st)
		parts = append(parts, strings.TrimSpace(sub.buf.String()))
	}
	if b.Tail != nil {
		parts = append(parts, e.rtExpr(b.Tail))
	}
	return strings.Join(parts, " ")
}

func (e *emitter) rtCall(x *ast.CallExpr) string {
	id, ok := x.Callee.(*ast.IdentExpr)
	if !ok {
		e.fail(x, "indirect calls are not supported in Rattle translation")
	}
	args := make([]string, len(x.Args))
	for i, a := range x.Args {
		args[i] = e.rtExpr(a)
	}
	switch id.Name {
	case "println", "print":
		if len(args) == 0 {
			return id.Name + "!()"
		}
		ph := make([]string, len(args))
		for i := range args {
			ph[i] = "{}"
		}
		return fmt.Sprintf("%s!(%q, %s)", id.Name, strings.Join(ph, " "), strings.Join(args, ", "))
	case "assert":
		if len(args) == 1 {
			return "assert!(" + args[0] + ")"
		}
		return fmt.Sprintf("assert!(%s, \"{}\", %s)", args[0], args[1])
	case "assert_eq":
		if len(args) == 2 {
			return fmt.Sprintf("assert_eq!(%s, %s)", args[0], args[1])
		}
		return fmt.Sprintf("assert_eq!(%s, %s, \"{}\", %s)", args[0], args[1], args[2])
	case "len":
		if len(args) == 1 {
			return "(" + args[0] + ".len() as i64)"
		}
	case "idiv":
		if len(args) == 2 {
			return "(" + args[0] + " / " + args[1] + ")"
		}
	}
	if en, ok := e.enums[id.Name]; ok {
		return en + "::" + id.Name + "(" + strings.Join(args, ", ") + ")"
	}
	return id.Name + "(" + strings.Join(args, ", ") + ")"
}
