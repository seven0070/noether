package codegen

import (
	"fmt"
	"strings"

	"noether/internal/ast"
)

func (g *gen) satResultType() ty {
	return g.ensureBuiltinRec("noeSatResultRec", []recField{
		{name: "sat", goName: "sat", t: tBool},
		{name: "status", goName: "status", t: tStatus},
		{name: "decisions", goName: "decisions", t: tInt},
		{name: "conflicts", goName: "conflicts", t: tInt},
		{name: "rup_clauses", goName: "rup_clauses", t: tInt},
		{name: "model", goName: "model", t: mapOf(tString, tBool)},
		{name: "cert", goName: "cert", t: tCert},
	})
}

func (g *gen) solveExpr(x *ast.SolveExpr) ev {
	if x.Kind != "sat" {
		g.fail(x, "solve %s is not supported in codegen", x.Kind)
	}
	var varNames []string
	varIdx := map[string]int{}
	for _, st := range x.Stmts {
		if st.Kind != "vars" {
			g.fail(x, "solve sat only supports vars declarations")
		}
		for _, nm := range st.Names {
			if _, exists := varIdx[nm]; !exists {
				varNames = append(varNames, nm)
				varIdx[nm] = len(varNames) // 1-indexed DIMACS var
			}
		}
	}
	nextVar := len(varNames)
	newVar := func() int {
		nextVar++
		return nextVar
	}
	var clauses [][]int
	emit := func(lits ...int) {
		clauses = append(clauses, lits)
	}
	var encode func(e ast.Expr) int
	encode = func(e ast.Expr) int {
		switch n := e.(type) {
		case *ast.IdentExpr:
			v, ok := varIdx[n.Name]
			if !ok {
				g.fail(n, "undeclared SAT variable %q", n.Name)
			}
			return v
		case *ast.BoolLit:
			v := newVar()
			if n.Value {
				emit(v)
			} else {
				emit(-v)
			}
			return v
		case *ast.UnaryExpr:
			if n.Op != "!" {
				g.fail(n, "unsupported unary operator %q in solve sat", n.Op)
			}
			return -encode(n.Operand)
		case *ast.BinaryExpr:
			a := encode(n.Left)
			b := encode(n.Right)
			switch n.Op {
			case "&&":
				v := newVar()
				emit(-v, a)
				emit(-v, b)
				emit(v, -a, -b)
				return v
			case "||":
				v := newVar()
				emit(-v, a, b)
				emit(v, -a)
				emit(v, -b)
				return v
			case "==":
				v := newVar()
				emit(-v, -a, b)
				emit(-v, a, -b)
				emit(v, a, b)
				emit(v, -a, -b)
				return v
			case "!=", "^":
				v := newVar()
				emit(-v, -a, -b)
				emit(-v, a, b)
				emit(v, -a, b)
				emit(v, a, -b)
				return v
			default:
				g.fail(n, "unsupported binary operator %q in solve sat", n.Op)
			}
		default:
			g.fail(e, "unsupported expression %T in solve sat", e)
		}
		return 0
	}
	root := encode(x.Formula)
	emit(root)

	var cb strings.Builder
	cb.WriteString("[][]int64{")
	for i, cl := range clauses {
		if i > 0 {
			cb.WriteString(", ")
		}
		cb.WriteString("{")
		for j, l := range cl {
			if j > 0 {
				cb.WriteString(", ")
			}
			fmt.Fprintf(&cb, "%d", l)
		}
		cb.WriteString("}")
	}
	cb.WriteString("}")

	var nb strings.Builder
	nb.WriteString("[]string{")
	for i, nm := range varNames {
		if i > 0 {
			nb.WriteString(", ")
		}
		fmt.Fprintf(&nb, "%q", nm)
	}
	nb.WriteString("}")

	rt := g.satResultType()
	return ev{s: fmt.Sprintf("noeSolveCNF(%d, %s, %s)", nextVar, cb.String(), nb.String()), t: rt}
}
