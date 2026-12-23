package codegen

import (
	"fmt"
	"strings"

	"noether/internal/ast"
)

// emit_v2.go lowers the engine builtins (smt_solve, bmc_check, synthesize, ...) whose runtime is the
// vendored reference engine plus the glue in rtglue/*.txt. Their spec arguments are lowered into
// untyped Go values (noeSpec maps / []any lists / typed scalars) that the glue decodes exactly like the
// interpreter decodes its value.Value spec maps.

// specAny lowers an expression into a Go expression of dynamic type any.
func (g *gen) specAny(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.MapExpr:
		var parts []string
		for _, en := range x.Entries {
			var key string
			switch k := en.Key.(type) {
			case *ast.IdentExpr:
				key = k.Name
			case *ast.StringLit:
				key = k.Value
			default:
				g.fail(en.Key, "spec map keys must be identifiers or string literals")
			}
			parts = append(parts, fmt.Sprintf("%q: %s", key, g.specAny(en.Value)))
		}
		return "noeSpec{" + strings.Join(parts, ", ") + "}"
	case *ast.ListExpr:
		parts := make([]string, len(x.Elems))
		for i, el := range x.Elems {
			parts[i] = g.specAny(el)
		}
		return "[]any{" + strings.Join(parts, ", ") + "}"
	}
	v := g.expr(e, tNone)
	switch v.t.k {
	case kInt:
		return "int64(" + v.s + ")"
	case kFloat:
		return "float64(" + v.s + ")"
	}
	return v.s
}

func (g *gen) callV2(x *ast.CallExpr, name string) (ev, bool) {
	switch name {
	case "smt_solve", "bmc_check", "synthesize":
		if len(x.Args) != 1 {
			g.fail(x, "%s() expects 1 argument, got %d", name, len(x.Args))
		}
		spec := g.specAny(x.Args[0])
		switch name {
		case "smt_solve":
			rt := g.ensureGenRec("noeSmtSolveRec", []recField{
				{name: "status", goName: "status", t: tStatus},
				{name: "sat", goName: "sat", t: tBool},
				{name: "model", goName: "model", t: mapOf(tString, tBool)},
				{name: "rat_env", goName: "rat_env", t: mapOf(tString, tRat)},
				{name: "lemmas", goName: "lemmas", t: tInt},
				{name: "rup_clauses", goName: "rup_clauses", t: tInt},
				{name: "cert", goName: "cert", t: tCert},
			})
			return ev{s: "noeSmtSolve(" + spec + ")", t: rt}, true
		case "bmc_check":
			rt := g.ensureGenRec("noeBmcRec", []recField{
				{name: "status", goName: "status", t: tStatus},
				{name: "mode", goName: "mode", t: tString},
				{name: "bound", goName: "bound", t: tInt},
				{name: "trace", goName: "trace", t: listOf(mapOf(tString, tBool))},
				{name: "failing_step", goName: "failing_step", t: tInt},
				{name: "cert", goName: "cert", t: tCert},
			})
			return ev{s: "noeBmcCheck(" + spec + ")", t: rt}, true
		default:
			rt := g.ensureGenRec("noeSynthRec", []recField{
				{name: "status", goName: "status", t: tStatus},
				{name: "candidate", goName: "candidate", t: tString},
				{name: "params", goName: "params", t: mapOf(tString, tInt)},
				{name: "iterations", goName: "iterations", t: tInt},
				{name: "counterexamples", goName: "counterexamples", t: tInt},
				{name: "cert", goName: "cert", t: tCert},
			})
			return ev{s: "noeSynthesize(" + spec + ")", t: rt}, true
		}
	}
	return ev{}, false
}

// ensureGenRec registers a builtin result record whose Go struct is generated into the program
// (with the usual noeFmt/noeEq methods), unlike ensureBuiltinRec whose struct lives in a fixed runtime.
func (g *gen) ensureGenRec(name string, fields []recField) ty {
	if _, ok := g.recs[name]; !ok {
		g.recs[name] = &recInfo{name: name, goName: name, fields: fields}
		g.recList = append(g.recList, name)
	}
	return ty{k: kRec, name: name}
}
