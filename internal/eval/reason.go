package eval

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/sat"
	"noether/internal/sat/rup"
	"noether/internal/sim"
	"noether/internal/sym"
	"noether/internal/types"
	"noether/internal/value"
)

func (e *Evaluator) evalTheorem(d *ast.TheoremDecl, env *value.Env) (value.Value, error) {
	goalStr := ast.PrintNode(d.Body)
	if d.Requires != nil {
		goalStr = fmt.Sprintf("(%s) => (%s)", ast.PrintNode(d.Requires), goalStr)
	}

	// Shadow theorem parameters so outer bindings never leak or capture them.
	thEnv := value.NewEnv(env)
	var assumptions []types.PropExpr
	for _, p := range d.Params {
		thEnv.DefineConst(p.Name, value.SymVal{Expr: sym.Var(p.Name)})
		if rt, ok := p.Type.(*ast.RefineType); ok && rt.Pred != nil {
			if pe := evalASTToProp(rt.Pred); pe != nil {
				assumptions = append(assumptions, evalSubstPropVar(pe, rt.Var, &types.ArithVar{Name: p.Name}))
			}
		}
	}
	if d.Requires != nil {
		if req := evalASTToProp(d.Requires); req != nil {
			assumptions = append(assumptions, req)
		} else {
			// Requires could not be lowered to PropExpr; refuse to drop it silently.
			obl := kernel.Obligation{
				ID:     d.Name,
				Span:   d.Span,
				Status: kernel.StatusUnknown,
				Rule:   kernel.RuleRuntimeCheck,
				Goal:   goalStr,
			}
			e.recordObligation(obl)
			return nil, &diag.RuntimeError{Diag: diag.Diagnostic{
				Code:        "E_VC_UNPROVED",
				Severity:    "error",
				Span:        d.Span,
				Message:     fmt.Sprintf("theorem %s requires clause could not be lowered for discharge", d.Name),
				ProofStatus: string(kernel.StatusUnknown),
			}}
		}
	}

	if len(assumptions) > 0 {
		vc := types.VC{
			ID:          d.Name,
			Span:        d.Span,
			Kind:        types.VCTheorem,
			Assumptions: assumptions,
			Goal:        evalASTToProp(d.Body),
			GoalText:    goalStr,
			Strategy:    d.Strategy,
			Strict:      true,
		}
		dr := types.DischargeVC(vc)
		obl := dr.Obligation
		if dr.Discharged {
			if verr := kernel.VerifyObligation(&obl); verr != nil {
				dr.Discharged = false
				dr.Unknown = true
				obl = kernel.Obligation{
					ID:     d.Name,
					Span:   d.Span,
					Status: kernel.StatusUnknown,
					Rule:   kernel.RuleRuntimeCheck,
					Goal:   goalStr,
				}
			}
		}
		e.recordObligation(obl)
		if dr.Discharged {
			return formatRecordStatus(obl.Status, obl.Rule, obl.Goal, &obl, ""), nil
		}
		if dr.Refuted {
			return nil, &diag.RuntimeError{Diag: diag.Diagnostic{
				Code:           "E_VC_REFUTED",
				Severity:       "error",
				Span:           d.Span,
				Message:        fmt.Sprintf("theorem %s refuted", d.Name),
				Counterexample: dr.Counterexample,
				ProofStatus:    string(kernel.StatusRefuted),
			}}
		}
		return nil, &diag.RuntimeError{Diag: diag.Diagnostic{
			Code:        "E_VC_UNPROVED",
			Severity:    "error",
			Span:        d.Span,
			Message:     fmt.Sprintf("theorem %s could not be proved (strategy=%q)", d.Name, d.Strategy),
			ProofStatus: string(kernel.StatusUnknown),
		}}
	}

	res, err := e.proveGoal(d.Body, d.Strategy, thEnv, d.Span, d.Name, goalStr, true)
	if err != nil {
		return nil, err
	}
	return res, nil
}

func evalASTToProp(expr ast.Expr) types.PropExpr {
	if expr == nil {
		return nil
	}
	switch x := expr.(type) {
	case *ast.BoolLit:
		return &types.PropBool{Val: x.Value}
	case *ast.IdentExpr:
		return &types.PropVar{Name: x.Name}
	case *ast.UnaryExpr:
		if x.Op == "!" {
			if inner := evalASTToProp(x.Operand); inner != nil {
				return &types.PropNot{X: inner}
			}
		}
		return &types.PropOpaque{Text: ast.PrintNode(x)}
	case *ast.BinaryExpr:
		switch x.Op {
		case "&&":
			return &types.PropAnd{A: evalASTToProp(x.Left), B: evalASTToProp(x.Right)}
		case "||":
			return &types.PropOr{A: evalASTToProp(x.Left), B: evalASTToProp(x.Right)}
		case "=>":
			return &types.PropImplies{A: evalASTToProp(x.Left), B: evalASTToProp(x.Right)}
		case "<=>":
			return &types.PropIff{A: evalASTToProp(x.Left), B: evalASTToProp(x.Right)}
		case "==", "!=", "<", "<=", ">", ">=":
			l := evalASTToArith(x.Left)
			r := evalASTToArith(x.Right)
			if l != nil && r != nil {
				return &types.PropCmp{Op: x.Op, LHS: l, RHS: r}
			}
		}
		return &types.PropOpaque{Text: ast.PrintNode(x)}
	default:
		return &types.PropOpaque{Text: ast.PrintNode(expr)}
	}
}

func evalASTToArith(expr ast.Expr) types.ArithExpr {
	if expr == nil {
		return nil
	}
	switch x := expr.(type) {
	case *ast.IntLit:
		n, err := parseIntLit(x.Raw)
		if err != nil {
			return nil
		}
		return &types.ArithConst{Val: n.Rat().ToBigRat()}
	case *ast.DecLit:
		r, err := parseDecLit(x.Raw)
		if err != nil {
			return nil
		}
		return &types.ArithConst{Val: r.ToBigRat()}
	case *ast.IdentExpr:
		return &types.ArithVar{Name: x.Name}
	case *ast.UnaryExpr:
		if x.Op == "-" {
			if op := evalASTToArith(x.Operand); op != nil {
				return &types.ArithNeg{X: op}
			}
		}
		return nil
	case *ast.BinaryExpr:
		switch x.Op {
		case "+", "-", "*", "/", "^":
			l := evalASTToArith(x.Left)
			r := evalASTToArith(x.Right)
			if l != nil && r != nil {
				return &types.ArithBin{Op: x.Op, LHS: l, RHS: r}
			}
		}
		return nil
	default:
		return nil
	}
}

func evalSubstPropVar(p types.PropExpr, name string, repl types.ArithExpr) types.PropExpr {
	switch x := p.(type) {
	case *types.PropNot:
		return &types.PropNot{X: evalSubstPropVar(x.X, name, repl)}
	case *types.PropAnd:
		return &types.PropAnd{A: evalSubstPropVar(x.A, name, repl), B: evalSubstPropVar(x.B, name, repl)}
	case *types.PropOr:
		return &types.PropOr{A: evalSubstPropVar(x.A, name, repl), B: evalSubstPropVar(x.B, name, repl)}
	case *types.PropImplies:
		return &types.PropImplies{A: evalSubstPropVar(x.A, name, repl), B: evalSubstPropVar(x.B, name, repl)}
	case *types.PropIff:
		return &types.PropIff{A: evalSubstPropVar(x.A, name, repl), B: evalSubstPropVar(x.B, name, repl)}
	case *types.PropCmp:
		return &types.PropCmp{
			Op:  x.Op,
			LHS: evalSubstArithVar(x.LHS, name, repl),
			RHS: evalSubstArithVar(x.RHS, name, repl),
		}
	default:
		return p
	}
}

func evalSubstArithVar(a types.ArithExpr, name string, repl types.ArithExpr) types.ArithExpr {
	switch x := a.(type) {
	case *types.ArithVar:
		if x.Name == name {
			return repl
		}
		return x
	case *types.ArithNeg:
		return &types.ArithNeg{X: evalSubstArithVar(x.X, name, repl)}
	case *types.ArithBin:
		return &types.ArithBin{Op: x.Op, LHS: evalSubstArithVar(x.LHS, name, repl), RHS: evalSubstArithVar(x.RHS, name, repl)}
	default:
		return a
	}
}

func (e *Evaluator) evalReason(x *ast.ReasonExpr, env *value.Env) (value.Value, error) {
	goalStr := ast.PrintNode(x.Goal)
	if x.Kind == "check" && x.ForVar != "" && x.ForRange != nil {
		return e.evalCheckFor(x, env, goalStr)
	}
	if x.Kind == "check" {
		// Runtime check returning CHECKED or REFUTED
		ok, err := e.evalBoolStrict(x.Goal, env)
		if err != nil {
			// Fall back to prover for symbolic/interval goals
			return e.proveGoal(x.Goal, "", env, x.Span, e.nextID("chk"), goalStr, false)
		}
		status := kernel.StatusChecked
		if !ok {
			status = kernel.StatusRefuted
		}
		obl, err := kernel.NewObligation(e.nextID("chk"), x.Span, status, kernel.RuleRuntimeCheck, goalStr, kernel.RuntimeCheckEvidence{
			Contract: goalStr,
			Passed:   ok,
		})
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", x.Span, err.Error())
		}
		e.recordObligation(obl)
		return formatRecordStatus(status, kernel.RuleRuntimeCheck, goalStr, &obl, ""), nil
	}
	return e.proveGoal(x.Goal, x.Strategy, env, x.Span, e.nextID(x.Kind), goalStr, false)
}

func (e *Evaluator) evalCheckFor(x *ast.ReasonExpr, env *value.Env, goalStr string) (value.Value, error) {
	rngVal, err := e.evalExpr(x.ForRange, env, false)
	if err != nil {
		return nil, err
	}
	items, err := toIterable(rngVal, x.ForRange.GetSpan())
	if err != nil {
		return nil, err
	}
	var loInt, hiInt *big.Int
	var ce string
	allOK := true
	for _, it := range items {
		if err := e.Meter.Step(x.Span); err != nil {
			return nil, err
		}
		if iv, ok := it.(value.IntVal); ok {
			bv := iv.V.ToBigInt()
			if loInt == nil || bv.Cmp(loInt) < 0 {
				loInt = bv
			}
			if hiInt == nil || bv.Cmp(hiInt) > 0 {
				hiInt = bv
			}
		}
		subEnv := value.NewEnv(env)
		subEnv.DefineLet(x.ForVar, it, false)
		ok, err := e.evalBoolStrict(x.Goal, subEnv)
		if err != nil {
			return nil, err
		}
		if !ok {
			allOK = false
			ce = it.String()
			break
		}
	}
	status := kernel.StatusBounded
	if !allOK {
		status = kernel.StatusRefuted
	}
	if loInt == nil {
		loInt = big.NewInt(0)
		hiInt = big.NewInt(-1)
	}
	limit := int64(len(items) + 1)
	ev := kernel.BoundedForallEvidence{
		Var:            x.ForVar,
		Lo:             loInt.String(),
		Hi:             hiInt.String(),
		Expr:           goalStr,
		Limit:          limit,
		Counterexample: ce,
	}
	obl, err := kernel.NewObligation(e.nextID("bounded"), x.Span, status, kernel.RuleBoundedForall,
		fmt.Sprintf("forall %s in %s: %s", x.ForVar, ast.PrintNode(x.ForRange), goalStr), ev)
	if err != nil {
		return nil, runtimeErr("E_CERT_INVALID", x.Span, err.Error())
	}
	e.recordObligation(obl)
	return formatRecordStatus(status, kernel.RuleBoundedForall, obl.Goal, &obl, ce), nil
}

func (e *Evaluator) proveGoal(goal ast.Expr, strategy string, env *value.Env, span diag.Span, id, goalStr string, isTheorem bool) (value.Value, error) {
	// 1. Handle equality goals via exact PolyEq / Frac / Sym equality
	if bin, ok := goal.(*ast.BinaryExpr); ok && bin.Op == "==" && (strategy == "" || strategy == "auto" || strategy == "poly" || strategy == "eq") {
		lhs, lerr := e.exprToSymOrEval(bin.Left, env)
		rhs, rerr := e.exprToSymOrEval(bin.Right, env)
		if lerr == nil && rerr == nil {
			proved, residual, witness, err := sym.PolyEq(lhs, rhs)
			if err == nil {
				ev := kernel.PolyEqEvidence{
					LHS: lhs.String(),
					RHS: rhs.String(),
				}
				var status kernel.Status
				var witStr string
				if proved {
					status = kernel.StatusProved
				} else {
					status = kernel.StatusRefuted
					ev.Witness = ratMapToStringMap(witness)
					witStr = formatRatWitness(witness)
				}
				polyGoal := fmt.Sprintf("%s == %s", ev.LHS, ev.RHS)
				obl, oerr := kernel.NewObligation(id, span, status, kernel.RulePolyEq, polyGoal, ev)
				if oerr != nil {
					return nil, runtimeErr("E_CERT_INVALID", span, oerr.Error())
				}
				e.recordObligation(obl)
				if isTheorem && status == kernel.StatusRefuted {
					return nil, &diag.RuntimeError{Diag: diag.Diagnostic{
						Code:           "E_VC_REFUTED",
						Severity:       "error",
						Span:           span,
						Message:        fmt.Sprintf("theorem %s refuted", id),
						Counterexample: ev.Witness,
						ProofStatus:    string(status),
					}}
				}
				if err == nil {
					_ = residual
					return formatRecordStatus(status, kernel.RulePolyEq, polyGoal, &obl, witStr), nil
				}
			}
		}
	}

	// 2. Propositional validity via CDCL SAT + independent RUP verification
	if strategy == "sat" || strategy == "rup" || strategy == "auto" || strategy == "" {
		if bexpr, ok := astToBoolExpr(goal); ok {
			// Validity of P <=> UNSAT of !P
			neg := sat.BNot{X: bexpr}
			cnf, varMap := sat.EncodeTseitin(neg)
			res := sat.Solve(cnf, true)
			switch res.Status {
			case "UNSAT":
				if err := rup.VerifyUNSAT(cnf.NumVars, cnf.Clauses, res.RUPTrace); err == nil {
					obl, oerr := kernel.NewObligation(id, span, kernel.StatusProved, kernel.RuleSatUnsatRup, goalStr, kernel.SatUnsatRupEvidence{
						NumVars: cnf.NumVars,
						Clauses: cnf.Clauses,
						Trace:   res.RUPTrace,
					})
					if oerr == nil {
						e.recordObligation(obl)
						return formatRecordStatus(kernel.StatusProved, kernel.RuleSatUnsatRup, goalStr, &obl, ""), nil
					}
				}
			case "SAT":
				if err := rup.VerifyModel(cnf.NumVars, cnf.Clauses, res.Model); err == nil {
					named := extractNamedModel(varMap, res.Model)
					obl, oerr := kernel.NewObligation(id, span, kernel.StatusRefuted, kernel.RuleSatModel, goalStr, kernel.SatModelEvidence{
						NumVars: cnf.NumVars,
						Clauses: cnf.Clauses,
						Model:   res.Model,
					})
					if oerr == nil {
						e.recordObligation(obl)
						witStr := formatBoolMap(named)
						if isTheorem {
							ce := make(map[string]string, len(named))
							for k, v := range named {
								ce[k] = fmt.Sprintf("%v", v)
							}
							return nil, &diag.RuntimeError{Diag: diag.Diagnostic{
								Code:           "E_VC_REFUTED",
								Severity:       "error",
								Span:           span,
								Message:        fmt.Sprintf("theorem %s refuted by SAT counterexample", id),
								Counterexample: ce,
								ProofStatus:    string(kernel.StatusRefuted),
							}}
						}
						return formatRecordStatus(kernel.StatusRefuted, kernel.RuleSatModel, goalStr, &obl, witStr), nil
					}
				}
			}
		}
	}

	// 3. Direct boolean evaluation fallback (for closed ground expressions only!)
	if !isTheorem {
		if b, err := e.evalBoolStrict(goal, env); err == nil {
			status := kernel.StatusChecked
			if !b {
				status = kernel.StatusRefuted
			}
			obl, oerr := kernel.NewObligation(id, span, status, kernel.RuleRuntimeCheck, goalStr, kernel.RuntimeCheckEvidence{
				Contract: goalStr,
				Passed:   b,
			})
			if oerr == nil {
				e.recordObligation(obl)
				return formatRecordStatus(status, kernel.RuleRuntimeCheck, goalStr, &obl, ""), nil
			}
		}
	}

	// 4. Honest UNKNOWN — NEVER silently pass!
	obl := kernel.Obligation{
		ID:     id,
		Span:   span,
		Status: kernel.StatusUnknown,
		Rule:   kernel.RuleRuntimeCheck,
		Goal:   goalStr,
	}
	e.recordObligation(obl)
	if isTheorem {
		return nil, &diag.RuntimeError{Diag: diag.Diagnostic{
			Code:        "E_VC_UNPROVED",
			Severity:    "error",
			Span:        span,
			Message:     fmt.Sprintf("theorem %s could not be proved (strategy=%q)", id, strategy),
			ProofStatus: string(kernel.StatusUnknown),
		}}
	}
	return formatRecordStatus(kernel.StatusUnknown, kernel.RuleRuntimeCheck, goalStr, &obl, ""), nil
}

func (e *Evaluator) exprToSymOrEval(expr ast.Expr, env *value.Env) (sym.Expr, error) {
	// For theorem/symbolic contexts, convert AST directly when possible so unbound params stay symbolic.
	if s, err := astToSymExpr(expr, env); err == nil {
		return s, nil
	}
	v, err := e.evalExpr(expr, env, false)
	if err != nil {
		return nil, err
	}
	if s, ok := toSymExpr(v); ok {
		return s, nil
	}
	return nil, fmt.Errorf("cannot convert %s to symbolic expression", v.Kind())
}

func astToSymExpr(expr ast.Expr, env *value.Env) (sym.Expr, error) {
	switch x := expr.(type) {
	case *ast.IntLit:
		n, err := parseIntLit(x.Raw)
		if err != nil {
			return nil, err
		}
		return sym.ConstBigInt(n.ToBigInt()), nil
	case *ast.DecLit:
		r, err := parseDecLit(x.Raw)
		if err != nil {
			return nil, err
		}
		return sym.ConstRat(r.ToBigRat()), nil
	case *ast.IdentExpr:
		if env != nil {
			if v, ok := env.Lookup(x.Name); ok {
				if s, ok := toSymExpr(v); ok {
					return s, nil
				}
			}
		}
		return sym.Var(x.Name), nil
	case *ast.UnaryExpr:
		if x.Op == "-" {
			op, err := astToSymExpr(x.Operand, env)
			if err != nil {
				return nil, err
			}
			return sym.Neg(op), nil
		}
		return nil, fmt.Errorf("unsupported symbolic unary %q", x.Op)
	case *ast.BinaryExpr:
		l, err := astToSymExpr(x.Left, env)
		if err != nil {
			return nil, err
		}
		r, err := astToSymExpr(x.Right, env)
		if err != nil {
			return nil, err
		}
		switch x.Op {
		case "+":
			return sym.Add(l, r), nil
		case "-":
			return sym.Sub(l, r), nil
		case "*":
			return sym.Mul(l, r), nil
		case "/":
			return sym.Div(l, r), nil
		case "^":
			return sym.Pow(l, r), nil
		default:
			return nil, fmt.Errorf("unsupported symbolic binary %q", x.Op)
		}
	case *ast.CallExpr:
		if id, ok := x.Callee.(*ast.IdentExpr); ok {
			if id.Name == "rat" && len(x.Args) == 2 {
				n1, err1 := astToSymExpr(x.Args[0], env)
				n2, err2 := astToSymExpr(x.Args[1], env)
				if err1 == nil && err2 == nil {
					return sym.Div(n1, n2), nil
				}
			}
			args := make([]sym.Expr, len(x.Args))
			for i, a := range x.Args {
				sa, err := astToSymExpr(a, env)
				if err != nil {
					return nil, err
				}
				args[i] = sa
			}
			return sym.Call(id.Name, args...), nil
		}
		return nil, fmt.Errorf("unsupported symbolic call")
	default:
		return nil, fmt.Errorf("unsupported symbolic node %T", expr)
	}
}

func astToBoolExpr(expr ast.Expr) (sat.BoolExpr, bool) {
	switch x := expr.(type) {
	case *ast.BoolLit:
		return sat.BConst{Val: x.Value}, true
	case *ast.IdentExpr:
		return sat.BVar{Name: x.Name}, true
	case *ast.UnaryExpr:
		if x.Op == "!" {
			inner, ok := astToBoolExpr(x.Operand)
			if !ok {
				return nil, false
			}
			return sat.BNot{X: inner}, true
		}
		return nil, false
	case *ast.BinaryExpr:
		l, ok1 := astToBoolExpr(x.Left)
		r, ok2 := astToBoolExpr(x.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch x.Op {
		case "&&":
			return sat.BAnd{L: l, R: r}, true
		case "||":
			return sat.BOr{L: l, R: r}, true
		case "=>":
			return sat.BImp{L: l, R: r}, true
		case "<=>":
			return sat.BIff{L: l, R: r}, true
		default:
			return nil, false
		}
	default:
		return nil, false
	}
}

func (e *Evaluator) evalQuant(x *ast.QuantExpr, env *value.Env) (value.Value, error) {
	domVal, err := e.evalExpr(x.Domain, env, false)
	if err != nil {
		return nil, err
	}
	items, err := toIterable(domVal, x.Domain.GetSpan())
	if err != nil {
		return nil, err
	}
	for _, it := range items {
		if err := e.Meter.Step(x.Span); err != nil {
			return nil, err
		}
		subEnv := value.NewEnv(env)
		subEnv.DefineLet(x.Var, it, false)
		ok, err := e.evalBoolStrict(x.Body, subEnv)
		if err != nil {
			return nil, err
		}
		if x.Kind == "forall" && !ok {
			return value.Bool(false), nil
		}
		if x.Kind == "exists" && ok {
			return value.Bool(true), nil
		}
	}
	return value.Bool(x.Kind == "forall"), nil
}

func (e *Evaluator) evalMech(x *ast.MechExpr, env *value.Env) (value.Value, error) {
	// 1-arg Legendre transform: hamiltonian(L)
	if x.Kind == "hamiltonian" && x.Body == nil {
		lv, err := e.evalExpr(x.Coords, env, false)
		if err != nil {
			return nil, err
		}
		lsym, ok := lv.(value.SymVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", x.Span, "hamiltonian(L) expects a Sym Lagrangian")
		}
		vars := sym.Vars(lsym.Expr)
		var qs, qds, ps []string
		for _, v := range vars {
			if strings.HasSuffix(v, "_dot") {
				base := strings.TrimSuffix(v, "_dot")
				qs = append(qs, base)
				qds = append(qds, v)
				ps = append(ps, "p_"+base)
			} else if len(v) >= 2 && strings.HasSuffix(v, "d") && v != "d" {
				base := strings.TrimSuffix(v, "d")
				if containsStr(vars, base) {
					qs = append(qs, base)
					qds = append(qds, v)
					ps = append(ps, "p_"+base)
				}
			}
		}
		if len(qs) == 0 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, "could not infer generalized velocities for Legendre transform; use legendre(L, qs, qds, ps)")
		}
		H, err := sym.Legendre(lsym.Expr, qs, qds, ps)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, err.Error())
		}
		return value.SymVal{Expr: H, DimEnv: lsym.DimEnv}, nil
	}

	// Block form: lagrangian(q, qd) { expr } / hamiltonian(q, p) { expr }
	subEnv := value.NewEnv(env)
	bindSymVars := func(ex ast.Expr) {
		if ex == nil {
			return
		}
		if id, ok := ex.(*ast.IdentExpr); ok {
			if _, exists := subEnv.Lookup(id.Name); !exists {
				subEnv.DefineConst(id.Name, value.SymVal{Expr: sym.Var(id.Name)})
			}
		} else if list, ok := ex.(*ast.ListExpr); ok {
			for _, el := range list.Elems {
				if id, ok := el.(*ast.IdentExpr); ok {
					subEnv.DefineConst(id.Name, value.SymVal{Expr: sym.Var(id.Name)})
				}
			}
		}
	}
	bindSymVars(x.Coords)
	bindSymVars(x.Momenta)
	fl, err := e.evalBlock(x.Body, subEnv, false)
	if err != nil {
		return nil, err
	}
	return fl.val, nil
}

func (e *Evaluator) evalSolve(x *ast.SolveExpr, env *value.Env) (value.Value, error) {
	if x.Kind == "sat" {
		bexpr, ok := astToBoolExpr(x.Formula)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", x.Formula.GetSpan(), "solve sat formula must be a propositional boolean expression")
		}
		cnf, varMap := sat.EncodeTseitin(bexpr)
		return e.runSATWithResult(cnf, varMap, x.Span, "solve sat")
	}
	// solve csp { var x in lo..hi; ...; constraint }
	return e.evalSolveCSP(x, env)
}

func (e *Evaluator) evalSolveCSP(x *ast.SolveExpr, env *value.Env) (value.Value, error) {
	type cspVar struct {
		name string
		vals []value.Value
	}
	var vars []cspVar
	for _, st := range x.Stmts {
		if st.Kind != "var" {
			return nil, runtimeErr("E_TYPE_MISMATCH", st.Span, "solve csp expects `var x in domain;`")
		}
		dv, err := e.evalExpr(st.Domain, env, false)
		if err != nil {
			return nil, err
		}
		items, err := toIterable(dv, st.Span)
		if err != nil {
			return nil, err
		}
		vars = append(vars, cspVar{name: st.VarName, vals: items})
	}
	var decisions int64
	var found bool
	model := value.NewMapVal()
	var search func(idx int, curEnv *value.Env) error
	search = func(idx int, curEnv *value.Env) error {
		if found {
			return nil
		}
		if err := e.Meter.Step(x.Span); err != nil {
			return err
		}
		if idx == len(vars) {
			ok, err := e.evalBoolStrict(x.Formula, curEnv)
			if err != nil {
				return err
			}
			if ok {
				found = true
				for _, v := range vars {
					val, _ := curEnv.Lookup(v.name)
					model.SetString(v.name, val)
				}
			}
			return nil
		}
		cv := vars[idx]
		for _, val := range cv.vals {
			decisions++
			nextEnv := value.NewEnv(curEnv)
			nextEnv.DefineLet(cv.name, val, false)
			if err := search(idx+1, nextEnv); err != nil {
				return err
			}
			if found {
				return nil
			}
		}
		return nil
	}
	if err := search(0, env); err != nil {
		return nil, err
	}
	status := kernel.StatusRefuted
	contract := "finite CSP search exhausted domain without satisfying assignment"
	if found {
		status = kernel.StatusChecked
		contract = "solve csp"
	}
	obl, err := kernel.NewObligation(e.nextID("csp"), x.Span, status, kernel.RuleRuntimeCheck, "solve csp", kernel.RuntimeCheckEvidence{
		Contract: contract,
		Passed:   found,
	})
	if err != nil {
		return nil, runtimeErr("E_CERT_INVALID", x.Span, err.Error())
	}
	e.recordObligation(obl)
	return value.NewRecordVal("", map[string]value.Value{
		"status":      value.Status(status),
		"sat":         value.Bool(found),
		"model":       model,
		"cert":        value.CertObl(&obl),
		"decisions":   value.Int64(decisions),
		"conflicts":   value.Int64(0),
		"rup_clauses": value.Int64(0),
	}, []string{"status", "sat", "model", "cert", "decisions", "conflicts", "rup_clauses"}), nil
}

func (e *Evaluator) runSATWithResult(cnf sat.CNF, varMap map[string]int, span diag.Span, goal string) (value.Value, error) {
	res := sat.Solve(cnf, true)
	modelMap := value.NewMapVal()
	var obl kernel.Obligation
	var status kernel.Status
	var isSat bool
	var rupCount int64

	switch res.Status {
	case "SAT":
		if err := rup.VerifyModel(cnf.NumVars, cnf.Clauses, res.Model); err != nil {
			return nil, runtimeErr("E_CERT_INVALID", span, fmt.Sprintf("SAT model failed independent verification: %v", err))
		}
		isSat = true
		status = kernel.StatusProved
		if varMap != nil {
			// Insert in sorted name order: ranging over the Go map would make the printed model order
			// nondeterministic from run to run.
			named := extractNamedModel(varMap, res.Model)
			names := make([]string, 0, len(named))
			for k := range named {
				names = append(names, k)
			}
			sort.Strings(names)
			for _, k := range names {
				modelMap.SetString(k, value.Bool(named[k]))
			}
		} else {
			for i, b := range res.Model {
				modelMap.SetString(fmt.Sprintf("v%d", i+1), value.Bool(b))
			}
		}
		var err error
		obl, err = kernel.NewObligation(e.nextID("sat"), span, status, kernel.RuleSatModel, goal, kernel.SatModelEvidence{
			NumVars: cnf.NumVars,
			Clauses: cnf.Clauses,
			Model:   res.Model,
		})
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", span, err.Error())
		}
	case "UNSAT":
		if err := rup.VerifyUNSAT(cnf.NumVars, cnf.Clauses, res.RUPTrace); err != nil {
			return nil, runtimeErr("E_CERT_INVALID", span, fmt.Sprintf("UNSAT RUP trace failed independent verification: %v", err))
		}
		isSat = false
		status = kernel.StatusRefuted
		rupCount = int64(len(res.RUPTrace))
		var err error
		obl, err = kernel.NewObligation(e.nextID("unsat"), span, status, kernel.RuleSatUnsatRup, goal, kernel.SatUnsatRupEvidence{
			NumVars: cnf.NumVars,
			Clauses: cnf.Clauses,
			Trace:   res.RUPTrace,
		})
		if err != nil {
			return nil, runtimeErr("E_CERT_INVALID", span, err.Error())
		}
	default:
		status = kernel.StatusUnknown
		obl = kernel.Obligation{
			ID:     e.nextID("sat_unk"),
			Span:   span,
			Status: status,
			Rule:   kernel.RuleSatUnsatRup,
			Goal:   goal,
		}
	}
	e.recordObligation(obl)
	return value.NewRecordVal("", map[string]value.Value{
		"status":      value.Status(status),
		"sat":         value.Bool(isSat),
		"model":       modelMap,
		"cert":        value.CertObl(&obl),
		"decisions":   value.Int64(res.Decisions),
		"conflicts":   value.Int64(res.Conflicts),
		"rup_clauses": value.Int64(rupCount),
	}, []string{"status", "sat", "model", "cert", "decisions", "conflicts", "rup_clauses"}), nil
}

func (e *Evaluator) evalSimulate(x *ast.SimulateExpr, env *value.Env) (value.Value, error) {
	hv, err := e.evalExpr(x.System, env, false)
	if err != nil {
		return nil, err
	}
	hSym, ok := hv.(value.SymVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", x.System.GetSpan(), fmt.Sprintf("simulate requires a symbolic Hamiltonian H, got %s", hv.Kind()))
	}

	// Parse config fields
	opts := make(map[string]value.Value, len(x.Fields))
	for _, fi := range x.Fields {
		if fi.Name == "method" {
			if id, ok := fi.Value.(*ast.IdentExpr); ok {
				opts["method"] = value.String(id.Name)
				continue
			}
		}
		var v value.Value
		if fi.Value == nil {
			var found bool
			v, found = env.Lookup(fi.Name)
			if !found {
				return nil, runtimeErr("E_UNDEFINED", fi.Span, fmt.Sprintf("undefined simulate option %q", fi.Name))
			}
		} else {
			v, err = e.evalExpr(fi.Value, env, false)
			if err != nil {
				return nil, err
			}
		}
		opts[fi.Name] = v
	}

	method := sim.Yoshida4
	if mv, ok := opts["method"]; ok {
		if sv, ok := mv.(value.StringVal); ok {
			method = sim.Method(strings.ToLower(sv.V))
		}
	}
	dt := 0.01
	if dtv, ok := opts["dt"]; ok {
		dt, err = toSimFloat(dtv, x.Span)
		if err != nil {
			return nil, err
		}
	}
	steps := 100
	if sv, ok := opts["steps"]; ok {
		iv, ok := sv.(value.IntVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", x.Span, "simulate steps must be Int")
		}
		n, err := iv.V.ToInt64()
		if err != nil || n <= 0 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, "simulate steps must be positive Int")
		}
		steps = int(n)
	}
	tol := 1e-3
	if tv, ok := opts["tol"]; ok {
		tol, err = toSimFloat(tv, x.Span)
		if err != nil {
			return nil, err
		}
	}

	params := make(map[string]float64)
	if pv, ok := opts["params"]; ok {
		if pm, ok := pv.(*value.MapVal); ok {
			for _, ck := range pm.Order {
				kv, _ := pm.Keys[ck].(value.StringVal)
				fv, err := toSimFloat(pm.Entries[ck], x.Span)
				if err != nil {
					return nil, err
				}
				params[kv.V] = fv
			}
		}
	}

	stateMap, ok := opts["state"].(*value.MapVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", x.Span, "simulate requires state: #{ ... } map")
	}

	// Infer canonical (q, p) pairs from state map
	var qNames, pNames []string
	var initQ, initP []float64
	if qv, hasQ := stateMap.GetString("q"); hasQ {
		pv, hasP := stateMap.GetString("p")
		if !hasP {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, "simulate state with `q` must also specify `p`")
		}
		if ql, isList := qv.(value.ListVal); isList {
			pl, isList2 := pv.(value.ListVal)
			if !isList2 || len(ql.Items) != len(pl.Items) {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, "simulate state `q` and `p` lists must have equal length")
			}
			for i := range ql.Items {
				qf, err := toSimFloat(ql.Items[i], x.Span)
				if err != nil {
					return nil, err
				}
				pf, err := toSimFloat(pl.Items[i], x.Span)
				if err != nil {
					return nil, err
				}
				qNames = append(qNames, fmt.Sprintf("q%d", i))
				pNames = append(pNames, fmt.Sprintf("p%d", i))
				initQ = append(initQ, qf)
				initP = append(initP, pf)
			}
		} else {
			qf, err := toSimFloat(qv, x.Span)
			if err != nil {
				return nil, err
			}
			pf, err := toSimFloat(pv, x.Span)
			if err != nil {
				return nil, err
			}
			qNames = []string{"q"}
			pNames = []string{"p"}
			initQ = []float64{qf}
			initP = []float64{pf}
		}
	} else {
		// Pair coordinate keys like x/px, y/py, z/pz, r/p_r, phi/p_phi
		keyOrder := make([]string, 0, len(stateMap.Order))
		keySet := make(map[string]value.Value)
		for _, ck := range stateMap.Order {
			if ks, ok := stateMap.Keys[ck].(value.StringVal); ok {
				keyOrder = append(keyOrder, ks.V)
				keySet[ks.V] = stateMap.Entries[ck]
			}
		}
		for _, k := range keyOrder {
			pKey := "p" + k
			if _, ok := keySet[pKey]; !ok {
				pKey = "p_" + k
			}
			if pv, ok := keySet[pKey]; ok {
				qf, err := toSimFloat(keySet[k], x.Span)
				if err != nil {
					return nil, err
				}
				pf, err := toSimFloat(pv, x.Span)
				if err != nil {
					return nil, err
				}
				qNames = append(qNames, k)
				pNames = append(pNames, pKey)
				initQ = append(initQ, qf)
				initP = append(initP, pf)
			}
		}
	}
	if len(qNames) == 0 {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, "could not infer canonical (q, p) coordinates from simulate state")
	}

	// Substitute numeric params into H and differentiate symbolically!
	subMap := make(map[string]sym.Expr, len(params))
	for k, v := range params {
		r, err := num.FromFloat64Exact(v)
		if err == nil {
			subMap[k] = sym.ConstRat(r.ToBigRat())
		}
	}
	hSub := sym.Subst(hSym.Expr, subMap)
	dof := len(qNames)
	dHdQ := make([]sym.Expr, dof)
	dHdP := make([]sym.Expr, dof)
	for i := 0; i < dof; i++ {
		dHdQ[i] = sym.Diff(hSub, qNames[i])
		dHdP[i] = sym.Diff(hSub, pNames[i])
	}

	// Fast-path check for 2D Kepler Hamiltonian (huge speedup for 62,832 steps)
	var sys sim.System
	if isKepler2D(dof, qNames, pNames, hSub, params) {
		mu := params["mu"]
		m := params["m"]
		if mu == 0 {
			mu = 1
		}
		if m == 0 {
			m = 1
		}
		sys = sim.KeplerSystem(mu, m)
		sys.Names = qNames
	} else {
		evalEnv := make(map[string]float64, 2*dof+len(params))
		fillEnv := func(q, p []float64) {
			for k, v := range params {
				evalEnv[k] = v
			}
			for i := 0; i < dof; i++ {
				evalEnv[qNames[i]] = q[i]
				evalEnv[pNames[i]] = p[i]
			}
		}
		sys = sim.System{
			Names: qNames,
			H: func(q, p []float64) float64 {
				fillEnv(q, p)
				val, _ := sym.EvalFloat(hSub, evalEnv)
				return val
			},
			Vel: func(p []float64) []float64 {
				fillEnv(initQ, p)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					v, _ := sym.EvalFloat(dHdP[i], evalEnv)
					out[i] = v
				}
				return out
			},
			Force: func(q []float64) []float64 {
				fillEnv(q, initP)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					v, _ := sym.EvalFloat(dHdQ[i], evalEnv)
					out[i] = -v
				}
				return out
			},
			GradQ: func(q, p []float64) []float64 {
				fillEnv(q, p)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					v, _ := sym.EvalFloat(dHdQ[i], evalEnv)
					out[i] = v
				}
				return out
			},
			GradP: func(q, p []float64) []float64 {
				fillEnv(q, p)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					v, _ := sym.EvalFloat(dHdP[i], evalEnv)
					out[i] = v
				}
				return out
			},
		}
	}

	res, err := sim.Integrate(sys, sim.State{Q: initQ, P: initP}, sim.Config{
		Method: method,
		DT:     dt,
		Steps:  steps,
		Tol:    tol,
	})
	if err != nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", x.Span, err.Error())
	}

	status := kernel.StatusChecked
	if res.Monitor.Violation {
		status = kernel.StatusUnknown
	}
	obl, err := kernel.NewObligation(e.nextID("sim"), x.Span, status, kernel.RuleCheckedSim,
		fmt.Sprintf("simulate(%s, %d steps, dt=%g)", method, steps, dt),
		kernel.CheckedSimEvidence{
			Method: string(method),
			Steps:  res.Steps,
			MaxDH:  res.Monitor.MaxDH,
			Tol:    tol,
		})
	if err != nil {
		return nil, runtimeErr("E_CERT_INVALID", x.Span, err.Error())
	}
	e.recordObligation(obl)

	finalMap := value.NewMapVal()
	for i := 0; i < dof; i++ {
		finalMap.SetString(qNames[i], value.Float(res.Final.Q[i]))
		finalMap.SetString(pNames[i], value.Float(res.Final.P[i]))
	}
	return value.NewRecordVal("", map[string]value.Value{
		"status":          value.Status(status),
		"method":          value.String(string(res.Method)),
		"steps":           value.Int64(int64(res.Steps)),
		"h0":              value.Float(res.Monitor.H0),
		"h_end":           value.Float(res.Monitor.HEnd),
		"max_dh":          value.Float(res.Monitor.MaxDH),
		"end_dh":          value.Float(res.Monitor.EndDH),
		"rel_drift":       value.Float(res.Monitor.RelDrift),
		"drift_slope":     value.Float(res.Monitor.DriftSlope),
		"max_dp":          value.Float(res.Monitor.MaxDP),
		"max_dl":          value.Float(res.Monitor.MaxDL),
		"liouville_err":   value.Float(res.Monitor.LiouvilleErr),
		"symplectic_err":  value.Float(res.Monitor.SymplecticErr),
		"drift_violation": value.Bool(res.Monitor.Violation),
		"final_state":     finalMap,
		"cert":            value.CertObl(&obl),
	}, []string{
		"status", "method", "steps", "h0", "h_end", "max_dh", "end_dh",
		"rel_drift", "drift_slope", "max_dp", "max_dl", "liouville_err",
		"symplectic_err", "drift_violation", "final_state", "cert",
	}), nil
}

// isKepler2D checks via exact float sampling at 4 generic points whether hSub matches
// the 2D Kepler Hamiltonian (px^2 + py^2)/(2*m) - mu*m/sqrt(x^2 + y^2).
func isKepler2D(dof int, qNames, pNames []string, h sym.Expr, params map[string]float64) bool {
	if dof != 2 || qNames[0] != "x" || qNames[1] != "y" || pNames[0] != "px" || pNames[1] != "py" {
		return false
	}
	mu, hasMu := params["mu"]
	m, hasM := params["m"]
	if !hasMu || !hasM || mu == 0 || m == 0 {
		return false
	}
	pts := [][4]float64{
		{0.4, 0.0, 0.0, 2.0},
		{1.0, 0.5, -0.3, 0.7},
		{-0.8, 1.2, 0.4, -0.5},
		{2.1, -0.9, 0.2, 0.6},
	}
	for _, pt := range pts {
		env := map[string]float64{
			"x": pt[0], "y": pt[1], "px": pt[2], "py": pt[3],
			"mu": mu, "m": m,
		}
		got, err := sym.EvalFloat(h, env)
		if err != nil {
			return false
		}
		r := math.Hypot(pt[0], pt[1])
		want := (pt[2]*pt[2]+pt[3]*pt[3])/(2*m) - mu*m/r
		if math.Abs(got-want) > 1e-12*(1+math.Abs(want)) {
			return false
		}
	}
	return true
}

func toSimFloat(v value.Value, span diag.Span) (float64, error) {
	switch x := v.(type) {
	case value.FloatVal:
		return x.V, nil
	case value.IntVal:
		f, _ := x.V.Rat().Float64()
		return f, nil
	case value.RatVal:
		f, _ := x.V.Float64()
		return f, nil
	case value.QtyVal:
		return toSimFloat(x.Mag, span)
	default:
		return 0, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("expected numeric value for simulate config, got %s", v.Kind()))
	}
}

func extractNamedModel(varMap map[string]int, model []bool) map[string]bool {
	out := make(map[string]bool, len(varMap))
	for name, idx := range varMap {
		if idx >= 0 && idx < len(model) {
			out[name] = model[idx]
		}
	}
	return out
}

func ratMapToStringMap(m map[string]*big.Rat) map[string]string {
	out := make(map[string]string, len(m))
	for k, v := range m {
		if v != nil {
			out[k] = v.RatString()
		}
	}
	return out
}

func formatRatWitness(m map[string]*big.Rat) string {
	if len(m) == 0 {
		return ""
	}
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = fmt.Sprintf("%s=%s", k, m[k].RatString())
	}
	return strings.Join(parts, ", ")
}

func formatBoolMap(m map[string]bool) string {
	if len(m) == 0 {
		return ""
	}
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	parts := make([]string, len(keys))
	for i, k := range keys {
		parts[i] = fmt.Sprintf("%s=%v", k, m[k])
	}
	return strings.Join(parts, ", ")
}

func containsStr(ss []string, target string) bool {
	for _, s := range ss {
		if s == target {
			return true
		}
	}
	return false
}
