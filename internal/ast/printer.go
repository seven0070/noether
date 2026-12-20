package ast

import (
	"fmt"
	"strings"
)

// Print formats a parsed File into canonical readable Noether source text.
func Print(f File) string {
	var p printer
	if f.Module != "" {
		p.writeln("module " + f.Module + ";")
	}
	for i := range f.Imports {
		p.printImport(&f.Imports[i])
		p.nl()
	}
	for _, item := range f.Items {
		p.printNode(item)
		p.nl()
	}
	return p.sb.String()
}

// PrintNode formats any single AST node into readable text.
func PrintNode(n Node) string {
	if n == nil {
		return ""
	}
	var p printer
	p.printNode(n)
	return p.sb.String()
}

type printer struct {
	sb     strings.Builder
	indent int
}

func (p *printer) write(s string)   { p.sb.WriteString(s) }
func (p *printer) writeln(s string) { p.writeIndent(); p.sb.WriteString(s); p.sb.WriteByte('\n') }
func (p *printer) nl()              { p.sb.WriteByte('\n') }
func (p *printer) writeIndent() {
	for i := 0; i < p.indent; i++ {
		p.sb.WriteString("  ")
	}
}

func (p *printer) printNode(n Node) {
	if n == nil {
		return
	}
	switch v := n.(type) {
	case *File:
		p.write(Print(*v))
	case *ModuleDecl:
		p.writeIndent()
		p.write("module " + v.Path + ";")
	case *ImportDecl:
		p.printImport(v)
	case *ConstDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("const " + v.Name)
		if v.Type != nil {
			p.write(": ")
			p.printType(v.Type)
		}
		p.write(" = ")
		p.printExpr(v.Value)
		p.write(";")
	case *LetDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("let ")
		if v.Mutable {
			p.write("mut ")
		}
		p.write(v.Name)
		if v.Type != nil {
			p.write(": ")
			p.printType(v.Type)
		}
		p.write(" = ")
		p.printExpr(v.Value)
		p.write(";")
	case *SymDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("sym " + strings.Join(v.Names, ", "))
		if v.Type != nil {
			p.write(": ")
			p.printType(v.Type)
		}
		p.write(";")
	case *FnDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("fn " + v.Name)
		if len(v.TypeParams) > 0 {
			p.write("[")
			for i, tp := range v.TypeParams {
				if i > 0 {
					p.write(", ")
				}
				p.write(tp.Name)
				if tp.Bound != "" {
					p.write(": " + tp.Bound)
				}
			}
			p.write("]")
		}
		p.write("(")
		p.printParams(v.Params)
		p.write(")")
		if v.ReturnType != nil {
			p.write(" -> ")
			p.printType(v.ReturnType)
		}
		for _, c := range v.Clauses {
			p.write(" " + c.Kind + " ")
			p.printExpr(c.Expr)
		}
		p.write(" ")
		p.printBlock(v.Body)
	case *TypeDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("type " + v.Name)
		if len(v.TypeParams) > 0 {
			p.write("[")
			for i, tp := range v.TypeParams {
				if i > 0 {
					p.write(", ")
				}
				p.write(tp.Name)
				if tp.Bound != "" {
					p.write(": " + tp.Bound)
				}
			}
			p.write("]")
		}
		p.write(" = ")
		if len(v.Variants) > 0 {
			for i, vr := range v.Variants {
				if i > 0 {
					p.write(" | ")
				}
				p.write(vr.Name)
				if vr.IsTuple {
					p.write("(")
					for j, t := range vr.TupleTypes {
						if j > 0 {
							p.write(", ")
						}
						p.printType(t)
					}
					p.write(")")
				} else if vr.IsRecord {
					p.write(" { ")
					p.printFieldTypes(vr.Fields)
					p.write(" }")
				}
			}
		} else if v.Alias != nil {
			p.printType(v.Alias)
		}
		p.write(";")
	case *DimDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("dimension " + v.Name + " = ")
		p.printDim(v.Dim)
		p.write(";")
	case *UnitDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("unit " + v.Name + " = ")
		p.printUnit(v.Def)
		p.write(";")
	case *TheoremDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write("theorem " + v.Name)
		if len(v.Params) > 0 {
			p.write("(")
			p.printParams(v.Params)
			p.write(")")
		}
		if v.Requires != nil {
			p.write(" requires ")
			p.printExpr(v.Requires)
		}
		p.write(" { ")
		p.printExpr(v.Body)
		p.write(" }")
		if v.Strategy != "" {
			p.write(" by " + v.Strategy)
		}
		p.write(";")
	case *TestDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write(fmt.Sprintf("test %q ", v.Name))
		p.printBlock(v.Body)
	case *BenchDecl:
		p.writeIndent()
		if v.Pub {
			p.write("pub ")
		}
		p.write(fmt.Sprintf("bench %q ", v.Name))
		p.printBlock(v.Body)
	case *ReturnStmt:
		p.writeIndent()
		p.write("return")
		if v.Value != nil {
			p.write(" ")
			p.printExpr(v.Value)
		}
		p.write(";")
	case *BreakStmt:
		p.writeIndent()
		p.write("break;")
	case *ContinueStmt:
		p.writeIndent()
		p.write("continue;")
	case *WhileStmt:
		p.writeIndent()
		p.write("while ")
		p.printExpr(v.Cond)
		for _, c := range v.Clauses {
			p.write(" " + c.Kind + " ")
			p.printExpr(c.Expr)
		}
		p.write(" ")
		p.printBlock(v.Body)
	case *ForStmt:
		p.writeIndent()
		p.write("for " + v.Var + " in ")
		p.printExpr(v.Iter)
		p.write(" ")
		p.printBlock(v.Body)
	case *AssignStmt:
		p.writeIndent()
		p.printExpr(v.Target)
		p.write(" = ")
		p.printExpr(v.Value)
		p.write(";")
	case *ExprStmt:
		p.writeIndent()
		p.printExpr(v.Expr)
		p.write(";")
	case Expr:
		p.printExpr(v)
	case TypeExpr:
		p.printType(v)
	case Pattern:
		p.printPattern(v)
	case DimExpr:
		p.printDim(v)
	case UnitExpr:
		p.printUnit(v)
	default:
		panic(fmt.Sprintf("ast.Print: unhandled node type %T", n))
	}
}

func (p *printer) printImport(v *ImportDecl) {
	p.writeIndent()
	p.write("import ")
	if v.IsPath {
		p.write(fmt.Sprintf("%q", v.Path))
	} else {
		p.write(v.Path)
	}
	if v.Alias != "" {
		p.write(" as " + v.Alias)
	} else if len(v.Names) > 0 {
		p.write(" { " + strings.Join(v.Names, ", ") + " }")
	}
	p.write(";")
}

func (p *printer) printParams(params []Param) {
	for i, pr := range params {
		if i > 0 {
			p.write(", ")
		}
		p.write(pr.Name)
		if pr.Type != nil {
			p.write(": ")
			p.printType(pr.Type)
		}
	}
}

func (p *printer) printFieldTypes(fields []FieldType) {
	for i, f := range fields {
		if i > 0 {
			p.write(", ")
		}
		p.write(f.Name + ": ")
		p.printType(f.Type)
	}
}

func (p *printer) printBlock(b *Block) {
	if b == nil {
		p.write("{}")
		return
	}
	if len(b.Stmts) == 0 && b.Tail == nil {
		p.write("{}")
		return
	}
	p.write("{\n")
	p.indent++
	for _, s := range b.Stmts {
		p.printNode(s)
		p.nl()
	}
	if b.Tail != nil {
		p.writeIndent()
		p.printExpr(b.Tail)
		p.nl()
	}
	p.indent--
	p.writeIndent()
	p.write("}")
}

func (p *printer) printExpr(e Expr) {
	if e == nil {
		return
	}
	switch v := e.(type) {
	case *IntLit:
		p.write(v.Raw)
	case *DecLit:
		p.write(v.Raw)
	case *FloatLit:
		p.write(v.Raw)
	case *QtyLit:
		p.printExpr(v.Value)
		p.write(" [")
		p.printUnit(v.Unit)
		p.write("]")
	case *StringLit:
		if v.Raw != "" {
			p.write(v.Raw)
		} else {
			p.write(fmt.Sprintf("%q", v.Value))
		}
	case *BoolLit:
		if v.Value {
			p.write("true")
		} else {
			p.write("false")
		}
	case *StatusLit:
		p.write(v.Value)
	case *IdentExpr:
		p.write(v.Name)
	case *UnaryExpr:
		p.write("(" + v.Op)
		p.printExpr(v.Operand)
		p.write(")")
	case *BinaryExpr:
		p.write("(")
		p.printExpr(v.Left)
		p.write(" " + v.Op + " ")
		p.printExpr(v.Right)
		p.write(")")
	case *UnitConvExpr:
		p.write("(")
		p.printExpr(v.Expr)
		p.write(" to [")
		p.printUnit(v.Unit)
		p.write("])")
	case *CallExpr:
		p.printExpr(v.Callee)
		if len(v.TypeArgs) > 0 {
			p.write("::[")
			for i, ta := range v.TypeArgs {
				if i > 0 {
					p.write(", ")
				}
				p.printTypeArg(ta)
			}
			p.write("]")
		}
		p.write("(")
		for i, a := range v.Args {
			if i > 0 {
				p.write(", ")
			}
			p.printExpr(a)
		}
		p.write(")")
	case *IndexExpr:
		p.printExpr(v.Target)
		p.write("[")
		p.printExpr(v.Index)
		p.write("]")
	case *FieldExpr:
		p.printExpr(v.Target)
		p.write("." + v.Field)
	case *ListExpr:
		p.write("[")
		for i, el := range v.Elems {
			if i > 0 {
				p.write(", ")
			}
			p.printExpr(el)
		}
		p.write("]")
	case *MapExpr:
		if len(v.Entries) == 0 {
			p.write("#{}")
			return
		}
		p.write("#{ ")
		for i, en := range v.Entries {
			if i > 0 {
				p.write(", ")
			}
			if en.BareKey {
				if s, ok := en.Key.(*StringLit); ok {
					p.write(s.Value)
				} else {
					p.printExpr(en.Key)
				}
			} else {
				p.printExpr(en.Key)
			}
			p.write(": ")
			p.printExpr(en.Value)
		}
		p.write(" }")
	case *TupleExpr:
		p.write("(")
		for i, el := range v.Elems {
			if i > 0 {
				p.write(", ")
			}
			p.printExpr(el)
		}
		if len(v.Elems) == 1 {
			p.write(",")
		}
		p.write(")")
	case *RecordExpr:
		if v.TypeName != "" {
			p.write(v.TypeName + " ")
		}
		p.write("{ ")
		p.printFieldInits(v.Fields)
		p.write(" }")
	case *Block:
		p.printBlock(v)
	case *IfExpr:
		p.write("if ")
		p.printExpr(v.Cond)
		p.write(" ")
		p.printBlock(v.Then)
		if v.Else != nil {
			p.write(" else ")
			if b, ok := v.Else.(*Block); ok {
				p.printBlock(b)
			} else {
				p.printExpr(v.Else)
			}
		}
	case *MatchExpr:
		p.write("match ")
		p.printExpr(v.Target)
		p.write(" {\n")
		p.indent++
		for _, arm := range v.Arms {
			p.writeIndent()
			p.printPattern(arm.Pattern)
			if arm.Guard != nil {
				p.write(" if ")
				p.printExpr(arm.Guard)
			}
			p.write(" => ")
			p.printExpr(arm.Body)
			p.write(",\n")
		}
		p.indent--
		p.writeIndent()
		p.write("}")
	case *LambdaExpr:
		if len(v.Params) == 0 {
			p.write("||")
		} else {
			p.write("|")
			p.printParams(v.Params)
			p.write("|")
		}
		if v.ReturnType != nil {
			p.write(" -> ")
			p.printType(v.ReturnType)
		}
		p.write(" ")
		p.printExpr(v.Body)
	case *QuantExpr:
		sep := v.Sep
		if sep == "" {
			sep = ":"
		}
		p.write(v.Kind + " " + v.Var + " in ")
		p.printExpr(v.Domain)
		p.write(" " + sep + " ")
		p.printExpr(v.Body)
	case *MechExpr:
		p.write(v.Kind + "(")
		p.printExpr(v.Coords)
		if v.Momenta != nil {
			p.write(", ")
			p.printExpr(v.Momenta)
		}
		p.write(")")
		if v.Body != nil {
			p.write(" ")
			p.printBlock(v.Body)
		}
	case *ReasonExpr:
		p.write(v.Kind + " ")
		p.printExpr(v.Goal)
		if v.Strategy != "" {
			p.write(" by " + v.Strategy)
		}
		if v.ForVar != "" {
			p.write(" for " + v.ForVar + " in ")
			p.printExpr(v.ForRange)
		}
	case *SolveExpr:
		p.write("solve " + v.Kind + " {\n")
		p.indent++
		for _, st := range v.Stmts {
			p.writeIndent()
			if st.Kind == "vars" {
				p.write("vars " + strings.Join(st.Names, ", ") + ";\n")
			} else {
				p.write("var " + st.VarName + " in ")
				p.printExpr(st.Domain)
				p.write(";\n")
			}
		}
		if v.Formula != nil {
			p.writeIndent()
			p.printExpr(v.Formula)
			p.nl()
		}
		p.indent--
		p.writeIndent()
		p.write("}")
	case *SimulateExpr:
		p.write("simulate ")
		p.printExpr(v.System)
		p.write(" { ")
		p.printFieldInits(v.Fields)
		p.write(" }")
	default:
		panic(fmt.Sprintf("ast.Print: unhandled expr type %T", e))
	}
}

func (p *printer) printFieldInits(fields []FieldInit) {
	for i, f := range fields {
		if i > 0 {
			p.write(", ")
		}
		p.write(f.Name)
		if f.Value != nil {
			p.write(": ")
			p.printExpr(f.Value)
		}
	}
}

func (p *printer) printTypeArg(ta TypeArg) {
	switch v := ta.(type) {
	case TypeExpr:
		p.printType(v)
	case DimExpr:
		p.printDim(v)
	default:
		panic(fmt.Sprintf("ast.Print: unhandled type arg %T", ta))
	}
}

func (p *printer) printType(t TypeExpr) {
	if t == nil {
		return
	}
	switch v := t.(type) {
	case *NamedType:
		p.write(v.Name)
		if len(v.Args) > 0 {
			p.write("[")
			for i, a := range v.Args {
				if i > 0 {
					p.write(", ")
				}
				p.printTypeArg(a)
			}
			p.write("]")
		}
	case *TupleType:
		p.write("(")
		for i, el := range v.Elems {
			if i > 0 {
				p.write(", ")
			}
			p.printType(el)
		}
		p.write(")")
	case *ListType:
		p.write("[")
		p.printType(v.Elem)
		p.write("]")
	case *FnType:
		p.write("fn(")
		for i, pr := range v.Params {
			if i > 0 {
				p.write(", ")
			}
			p.printType(pr)
		}
		p.write(") -> ")
		p.printType(v.Return)
	case *RecordType:
		p.write("{ ")
		p.printFieldTypes(v.Fields)
		p.write(" }")
	case *RefineType:
		p.write("{ " + v.Var + ": ")
		p.printType(v.Base)
		p.write(" | ")
		p.printExpr(v.Pred)
		p.write(" }")
	default:
		panic(fmt.Sprintf("ast.Print: unhandled type expr %T", t))
	}
}

func (p *printer) printPattern(pat Pattern) {
	if pat == nil {
		return
	}
	switch v := pat.(type) {
	case *WildcardPat:
		p.write("_")
	case *IdentPat:
		p.write(v.Name)
	case *LitPat:
		p.printExpr(v.Value)
	case *VariantPat:
		p.write(v.Name + "(")
		for i, a := range v.Args {
			if i > 0 {
				p.write(", ")
			}
			p.printPattern(a)
		}
		p.write(")")
	case *RecordPat:
		p.write(v.Name + " { ")
		for i, f := range v.Fields {
			if i > 0 {
				p.write(", ")
			}
			p.write(f.Name)
			if f.Pattern != nil {
				p.write(": ")
				p.printPattern(f.Pattern)
			}
		}
		p.write(" }")
	case *ListPat:
		p.write("[")
		for i, el := range v.Elems {
			if i > 0 {
				p.write(", ")
			}
			p.printPattern(el)
		}
		if v.HasRest {
			if len(v.Elems) > 0 {
				p.write(", ")
			}
			p.write(".." + v.Rest)
		}
		p.write("]")
	case *TuplePat:
		p.write("(")
		for i, el := range v.Elems {
			if i > 0 {
				p.write(", ")
			}
			p.printPattern(el)
		}
		p.write(")")
	case *OrPat:
		for i, a := range v.Alts {
			if i > 0 {
				p.write(" | ")
			}
			p.printPattern(a)
		}
	default:
		panic(fmt.Sprintf("ast.Print: unhandled pattern %T", pat))
	}
}

func (p *printer) printSignedRat(r *SignedRat) {
	if r == nil {
		return
	}
	if r.Neg {
		p.write("-")
	}
	p.write(r.Num)
	if r.Den != "" {
		p.write("/" + r.Den)
	}
}

func (p *printer) printDim(d DimExpr) {
	if d == nil {
		return
	}
	switch v := d.(type) {
	case *DimAtom:
		p.write(v.Name)
		if v.Exp != nil {
			p.write("^")
			p.printSignedRat(v.Exp)
		}
	case *DimBinary:
		p.write("(")
		p.printDim(v.Left)
		p.write(v.Op)
		p.printDim(v.Right)
		p.write(")")
	default:
		panic(fmt.Sprintf("ast.Print: unhandled dim expr %T", d))
	}
}

func (p *printer) printUnit(u UnitExpr) {
	if u == nil {
		return
	}
	switch v := u.(type) {
	case *UnitAtom:
		p.write(v.Name)
		if v.Exp != nil {
			p.write("^")
			p.printSignedRat(v.Exp)
		}
	case *UnitBinary:
		p.write("(")
		p.printUnit(v.Left)
		p.write(v.Op)
		p.printUnit(v.Right)
		p.write(")")
	default:
		panic(fmt.Sprintf("ast.Print: unhandled unit expr %T", u))
	}
}
