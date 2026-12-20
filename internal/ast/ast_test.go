package ast

import (
	"strings"
	"testing"

	"noether/internal/diag"
)

func TestPrintCompleteAST(t *testing.T) {
	sp := diag.Span{File: "test.noe", Line: 1, Col: 1, EndCol: 2}
	f := File{
		Path:   "test.noe",
		Module: "sci.demo",
		Imports: []ImportDecl{
			{Path: "math.vec", Alias: "v", Span: sp},
			{Path: "./helper", IsPath: true, Names: []string{"sq"}, Span: sp},
		},
		Items: []Node{
			&ConstDecl{Pub: true, Name: "G", Value: &QtyLit{Value: &DecLit{Raw: "6.674e-11", Span: sp}, Unit: &UnitBinary{Op: "/", Left: &UnitAtom{Name: "m", Exp: &SignedRat{Num: "3", Span: sp}, Span: sp}, Right: &UnitBinary{Op: "*", Left: &UnitAtom{Name: "kg", Span: sp}, Right: &UnitAtom{Name: "s", Exp: &SignedRat{Num: "2", Span: sp}, Span: sp}, Span: sp}, Span: sp}, Span: sp}, Span: sp},
			&DimDecl{Name: "Vel", Dim: &DimBinary{Op: "/", Left: &DimAtom{Name: "L", Span: sp}, Right: &DimAtom{Name: "T", Span: sp}, Span: sp}, Span: sp},
			&UnitDecl{Name: "km", Def: &UnitBinary{Op: "*", Left: &UnitAtom{Name: "1000", IsNum: true, Span: sp}, Right: &UnitAtom{Name: "m", Span: sp}, Span: sp}, Span: sp},
			&SymDecl{Names: []string{"q", "p"}, Type: &NamedType{Name: "Sym", Span: sp}, Span: sp},
			&TypeDecl{
				Name:       "Option",
				TypeParams: []TypeParam{{Name: "T", Span: sp}},
				Variants: []Variant{
					{Name: "Some", IsTuple: true, TupleTypes: []TypeExpr{&NamedType{Name: "T", Span: sp}}, Span: sp},
					{Name: "None", Span: sp},
				},
				Span: sp,
			},
			&TypeDecl{
				Name:  "Pos",
				Alias: &RefineType{Var: "x", Base: &NamedType{Name: "Int", Span: sp}, Pred: &BinaryExpr{Op: ">", Left: &IdentExpr{Name: "x", Span: sp}, Right: &IntLit{Raw: "0", Span: sp}, Span: sp}, Span: sp},
				Span:  sp,
			},
			&FnDecl{
				Pub:        true,
				Name:       "id",
				TypeParams: []TypeParam{{Name: "T", Span: sp}, {Name: "D", Bound: "Dim", Span: sp}},
				Params:     []Param{{Name: "x", Type: &NamedType{Name: "Qty", Args: []TypeArg{&NamedType{Name: "T", Span: sp}, &DimAtom{Name: "D", Span: sp}}, Span: sp}, Span: sp}},
				ReturnType: &NamedType{Name: "Qty", Args: []TypeArg{&NamedType{Name: "T", Span: sp}, &DimAtom{Name: "D", Span: sp}}, Span: sp},
				Clauses:    []Clause{{Kind: "requires", Expr: &BoolLit{Value: true, Span: sp}, Span: sp}},
				Body:       &Block{Tail: &IdentExpr{Name: "x", Span: sp}, Span: sp},
				Span:       sp,
			},
			&TheoremDecl{
				Name:     "sq_nonneg",
				Params:   []Param{{Name: "x", Type: &NamedType{Name: "Rat", Span: sp}, Span: sp}},
				Body:     &BinaryExpr{Op: ">=", Left: &BinaryExpr{Op: "^", Left: &IdentExpr{Name: "x", Span: sp}, Right: &IntLit{Raw: "2", Span: sp}, Span: sp}, Right: &IntLit{Raw: "0", Span: sp}, Span: sp},
				Strategy: "poly",
				Span:     sp,
			},
			&ExprStmt{
				Expr: &MapExpr{
					Entries: []MapEntry{
						{Key: &StringLit{Value: "q", Span: sp}, BareKey: true, Value: &QtyLit{Value: &DecLit{Raw: "1.0", Span: sp}, Unit: &UnitAtom{Name: "m", Span: sp}, Span: sp}, Span: sp},
					},
					Span: sp,
				},
				Span: sp,
			},
			&ExprStmt{
				Expr: &SolveExpr{
					Kind:    "sat",
					Stmts:   []SolveStmt{{Kind: "vars", Names: []string{"a", "b"}, Span: sp}},
					Formula: &BinaryExpr{Op: "&&", Left: &IdentExpr{Name: "a", Span: sp}, Right: &IdentExpr{Name: "b", Span: sp}, Span: sp},
					Span:    sp,
				},
				Span: sp,
			},
			&ExprStmt{
				Expr: &SimulateExpr{
					System: &IdentExpr{Name: "H", Span: sp},
					Fields: []FieldInit{{Name: "method", Value: &IdentExpr{Name: "yoshida4", Span: sp}, Span: sp}},
					Span:   sp,
				},
				Span: sp,
			},
			&ExprStmt{
				Expr: &ReasonExpr{Kind: "prove", Goal: &StatusLit{Value: "PROVED", Span: sp}, Strategy: "auto", Span: sp},
				Span: sp,
			},
			&TestDecl{Name: "ok", Body: &Block{Stmts: []Stmt{&ReturnStmt{Span: sp}}, Span: sp}, Span: sp},
			&BenchDecl{Name: "fast", Body: &Block{Span: sp}, Span: sp},
		},
		Span: sp,
	}

	out := Print(f)
	for _, want := range []string{
		"module sci.demo;",
		"import math.vec as v;",
		`import "./helper" { sq };`,
		"dimension Vel = (L/T);",
		"unit km = (1000*m);",
		"sym q, p: Sym;",
		"type Option[T] = Some(T) | None;",
		"type Pos = { x: Int | (x > 0) };",
		"pub fn id[T, D: Dim](x: Qty[T, D]) -> Qty[T, D] requires true",
		"theorem sq_nonneg(x: Rat) { ((x ^ 2) >= 0) } by poly;",
		"#{ q: 1.0 [m] }",
		"solve sat {",
		"simulate H { method: yoshida4 }",
		"prove PROVED by auto",
		`test "ok"`,
		`bench "fast"`,
	} {
		if !strings.Contains(out, want) {
			t.Errorf("Print() missing %q\nGot:\n%s", want, out)
		}
	}
}

func TestSealedInterfaces(t *testing.T) {
	sp := diag.Span{}
	decls := []Decl{
		&ModuleDecl{Span: sp},
		&ImportDecl{Span: sp},
		&ConstDecl{Span: sp},
		&LetDecl{Span: sp},
		&SymDecl{Span: sp},
		&FnDecl{Span: sp},
		&TypeDecl{Span: sp},
		&DimDecl{Span: sp},
		&UnitDecl{Span: sp},
		&TheoremDecl{Span: sp},
		&TestDecl{Span: sp},
		&BenchDecl{Span: sp},
	}
	stmts := []Stmt{
		&ConstDecl{Span: sp},
		&LetDecl{Span: sp},
		&SymDecl{Span: sp},
		&FnDecl{Span: sp},
		&TypeDecl{Span: sp},
		&DimDecl{Span: sp},
		&UnitDecl{Span: sp},
		&ReturnStmt{Span: sp},
		&BreakStmt{Span: sp},
		&ContinueStmt{Span: sp},
		&WhileStmt{Span: sp},
		&ForStmt{Span: sp},
		&AssignStmt{Span: sp},
		&ExprStmt{Span: sp},
	}
	exprs := []Expr{
		&IntLit{Span: sp},
		&DecLit{Span: sp},
		&FloatLit{Span: sp},
		&QtyLit{Span: sp},
		&StringLit{Span: sp},
		&BoolLit{Span: sp},
		&StatusLit{Span: sp},
		&IdentExpr{Span: sp},
		&UnaryExpr{Span: sp},
		&BinaryExpr{Span: sp},
		&UnitConvExpr{Span: sp},
		&CallExpr{Span: sp},
		&IndexExpr{Span: sp},
		&FieldExpr{Span: sp},
		&ListExpr{Span: sp},
		&MapExpr{Span: sp},
		&TupleExpr{Span: sp},
		&RecordExpr{Span: sp},
		&Block{Span: sp},
		&IfExpr{Span: sp},
		&MatchExpr{Span: sp},
		&LambdaExpr{Span: sp},
		&QuantExpr{Span: sp},
		&MechExpr{Span: sp},
		&ReasonExpr{Span: sp},
		&SolveExpr{Span: sp},
		&SimulateExpr{Span: sp},
	}
	types := []TypeExpr{
		&NamedType{Span: sp},
		&TupleType{Span: sp},
		&ListType{Span: sp},
		&FnType{Span: sp},
		&RecordType{Span: sp},
		&RefineType{Span: sp},
	}
	pats := []Pattern{
		&WildcardPat{Span: sp},
		&IdentPat{Span: sp},
		&LitPat{Span: sp},
		&VariantPat{Span: sp},
		&RecordPat{Span: sp},
		&ListPat{Span: sp},
		&TuplePat{Span: sp},
		&OrPat{Span: sp},
	}
	for _, d := range decls {
		_ = d.GetSpan()
	}
	for _, s := range stmts {
		_ = s.GetSpan()
	}
	for _, e := range exprs {
		_ = e.GetSpan()
	}
	for _, ty := range types {
		_ = ty.GetSpan()
	}
	for _, pt := range pats {
		_ = pt.GetSpan()
	}
}
