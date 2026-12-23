package eval

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"noether/internal/bmc"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/linalg"
	"noether/internal/num"
	"noether/internal/ode"
	"noether/internal/sat"
	"noether/internal/sat/rup"
	"noether/internal/smt"
	"noether/internal/sym"
	"noether/internal/value"
)

// ============================================================================
// 5. Gröbner Basis, Nullstellensatz & Exact/Certified LinAlg
// ============================================================================

func parseMonomialOrder(s string, span diag.Span) (sym.MonomialOrder, string, error) {
	switch strings.ToLower(strings.TrimSpace(s)) {
	case "", "grevlex":
		return sym.OrderGrevlex, "grevlex", nil
	case "grlex":
		return sym.OrderGrlex, "grlex", nil
	case "lex":
		return sym.OrderLex, "lex", nil
	default:
		return sym.OrderGrevlex, "", runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("unknown monomial order %q (expected \"grevlex\", \"grlex\", or \"lex\")", s))
	}
}

func (e *Evaluator) installGrobnerLinAlgBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("grobner", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "grobner() expects 2 or 3 arguments: (gens, vars[, order])")
		}
		gens, err := asSymList(args[0], ctx.Span, "grobner")
		if err != nil {
			return nil, err
		}
		vars, err := asVarList(args[1], ctx.Span, "grobner")
		if err != nil {
			return nil, err
		}
		orderStr := "grevlex"
		if len(args) == 3 {
			sv, ok := args[2].(value.StringVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "grobner() order must be String")
			}
			orderStr = sv.V
		}
		ord, ordName, err := parseMonomialOrder(orderStr, ctx.Span)
		if err != nil {
			return nil, err
		}
		gb, err := sym.ComputeGrobner(gens, vars, sym.GrobnerOptions{Order: ord})
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		bVals := make([]value.Value, len(gb.Basis))
		for i, g := range gb.Basis {
			bVals[i] = value.SymVal{Expr: g}
		}
		vVals := make([]value.Value, len(gb.Vars))
		for i, v := range gb.Vars {
			vVals[i] = value.String(v)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"order": value.String(ordName),
			"vars":  value.List(vVals),
			"basis": value.List(bVals),
			"count": value.Int64(int64(len(gb.Basis))),
		}, []string{"order", "vars", "basis", "count"}), nil
	})

	reg("ideal_mem", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 3 || len(args) > 4 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "ideal_mem() expects 3 or 4 arguments: (gens, vars, target[, order])")
		}
		gens, err := asSymList(args[0], ctx.Span, "ideal_mem")
		if err != nil {
			return nil, err
		}
		vars, err := asVarList(args[1], ctx.Span, "ideal_mem")
		if err != nil {
			return nil, err
		}
		target, ok := toSymExpr(args[2])
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "ideal_mem() target must be Sym or exact numeric")
		}
		orderStr := "grevlex"
		if len(args) == 4 {
			sv, ok := args[3].(value.StringVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "ideal_mem() order must be String")
			}
			orderStr = sv.V
		}
		ord, _, err := parseMonomialOrder(orderStr, ctx.Span)
		if err != nil {
			return nil, err
		}
		gb, err := sym.ComputeGrobner(gens, vars, sym.GrobnerOptions{Order: ord})
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		member, cofs, rem, err := sym.IdealMember(gb, target)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		canonPolyStr := func(ex sym.Expr) string {
			if p, perr := sym.FromExpr(ex); perr == nil {
				return p.ToExpr().String()
			}
			return ex.String()
		}
		cofVals := make([]value.Value, len(cofs))
		cofStrs := make([]string, len(cofs))
		for i, c := range cofs {
			cofVals[i] = value.SymVal{Expr: c}
			cofStrs[i] = canonPolyStr(c)
		}
		genStrs := make([]string, len(gens))
		for i, g := range gens {
			genStrs[i] = canonPolyStr(g)
		}
		targetStr := canonPolyStr(target)
		var status kernel.Status
		var certVal value.Value
		if member {
			status = kernel.StatusProved
			ev := kernel.GrobnerIdealEvidence{
				Target:    targetStr,
				Gens:      genStrs,
				Cofactors: cofStrs,
				Vars:      gb.Vars,
			}
			obl, oerr := kernel.NewObligation(e.nextID("grobner"), ctx.Span, status, kernel.RuleGrobnerIdeal, fmt.Sprintf("%s ∈ ⟨%s⟩", targetStr, strings.Join(genStrs, ", ")), ev)
			if oerr != nil {
				return nil, runtimeErr("E_CERT_INVALID", ctx.Span, oerr.Error())
			}
			if verr := kernel.VerifyObligation(&obl); verr != nil {
				status = kernel.StatusUnknown
				obl.Status = kernel.StatusUnknown
				obl.Rule = kernel.RuleRuntimeCheck
				certVal = value.CertObl(&obl)
			} else {
				e.recordObligation(obl)
				_, certVal = makeV2CertVal(obl)
			}
		} else {
			status = kernel.StatusRefuted
			obl, _ := kernel.NewObligation(e.nextID("grobner"), ctx.Span, status, kernel.RuleRuntimeCheck, fmt.Sprintf("%s ∉ ⟨%s⟩ (rem=%s)", targetStr, strings.Join(genStrs, ", "), rem.String()), nil)
			certVal = value.CertObl(&obl)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"member":    value.Bool(member),
			"cofactors": value.List(cofVals),
			"remainder": value.SymVal{Expr: rem},
			"status":    value.Status(status),
			"cert":      certVal,
		}, []string{"member", "cofactors", "remainder", "status", "cert"}), nil
	})

	reg("nullstellensatz", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "nullstellensatz() expects 2 or 3 arguments: (gens, vars[, order])")
		}
		gens, err := asSymList(args[0], ctx.Span, "nullstellensatz")
		if err != nil {
			return nil, err
		}
		vars, err := asVarList(args[1], ctx.Span, "nullstellensatz")
		if err != nil {
			return nil, err
		}
		orderStr := "grevlex"
		if len(args) == 3 {
			sv, ok := args[2].(value.StringVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "nullstellensatz() order must be String")
			}
			orderStr = sv.V
		}
		ord, _, err := parseMonomialOrder(orderStr, ctx.Span)
		if err != nil {
			return nil, err
		}
		inconsistent, cofs, err := sym.Nullstellensatz(gens, vars, sym.GrobnerOptions{Order: ord})
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		canonPolyStr := func(ex sym.Expr) string {
			if p, perr := sym.FromExpr(ex); perr == nil {
				return p.ToExpr().String()
			}
			return ex.String()
		}
		cofVals := make([]value.Value, len(cofs))
		cofStrs := make([]string, len(cofs))
		for i, c := range cofs {
			cofVals[i] = value.SymVal{Expr: c}
			cofStrs[i] = canonPolyStr(c)
		}
		genStrs := make([]string, len(gens))
		for i, g := range gens {
			genStrs[i] = canonPolyStr(g)
		}
		var status kernel.Status
		var certVal value.Value
		if inconsistent {
			status = kernel.StatusProved
			ev := kernel.NullstellensatzEvidence{
				Gens:      genStrs,
				Cofactors: cofStrs,
				Vars:      vars,
			}
			obl, oerr := kernel.NewObligation(e.nextID("nullstellensatz"), ctx.Span, status, kernel.RuleNullstellensatz, fmt.Sprintf("1 ∈ ⟨%s⟩", strings.Join(genStrs, ", ")), ev)
			if oerr != nil {
				return nil, runtimeErr("E_CERT_INVALID", ctx.Span, oerr.Error())
			}
			if verr := kernel.VerifyObligation(&obl); verr != nil {
				status = kernel.StatusUnknown
				obl.Status = kernel.StatusUnknown
				obl.Rule = kernel.RuleRuntimeCheck
				certVal = value.CertObl(&obl)
			} else {
				e.recordObligation(obl)
				_, certVal = makeV2CertVal(obl)
			}
		} else {
			status = kernel.StatusUnknown
			obl, _ := kernel.NewObligation(e.nextID("nullstellensatz"), ctx.Span, status, kernel.RuleRuntimeCheck, "1 ∉ ⟨gens⟩", nil)
			certVal = value.CertObl(&obl)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"inconsistent": value.Bool(inconsistent),
			"cofactors":    value.List(cofVals),
			"status":       value.Status(status),
			"cert":         certVal,
		}, []string{"inconsistent", "cofactors", "status", "cert"}), nil
	})

	// Exact Q Linear Algebra
	reg("mat_det", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mat_det", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		A, err := asRatMatrix(args[0], ctx.Span, "mat_det")
		if err != nil {
			return nil, err
		}
		P, L, U, sign, err := A.LU()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		det := num.NewRat(int64(sign), 1)
		for i := 0; i < A.Rows; i++ {
			u, _ := U.At(i, i)
			det = det.Mul(u)
		}
		perm, err := permMatrixToSlice(P)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ev := kernel.MatCertEvidence{
			Op:  "det",
			A:   ratMatToStrings(A),
			Det: ratStr(det),
			LU: &kernel.MatLUWitness{
				P: perm,
				L: ratMatToStrings(L),
				U: ratMatToStrings(U),
			},
		}
		status, certVal := e.emitMatCert(ctx.Span, "det", fmt.Sprintf("det(A) == %s", ratStr(det)), ev)
		return value.NewRecordVal("", map[string]value.Value{
			"det":    value.Rat(det),
			"status": value.Status(status),
			"cert":   certVal,
		}, []string{"det", "status", "cert"}), nil
	})

	reg("mat_rref", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mat_rref", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		A, err := asRatMatrix(args[0], ctx.Span, "mat_rref")
		if err != nil {
			return nil, err
		}
		R, E, EInv, pivots, err := A.RREF()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ev := kernel.MatCertEvidence{
			Op:     "rref",
			A:      ratMatToStrings(A),
			E:      ratMatToStrings(E),
			EInv:   ratMatToStrings(EInv),
			R:      ratMatToStrings(R),
			Pivots: pivots,
		}
		status, certVal := e.emitMatCert(ctx.Span, "rref", fmt.Sprintf("rref(A) rank=%d", len(pivots)), ev)
		pVals := make([]value.Value, len(pivots))
		for i, p := range pivots {
			pVals[i] = value.Int64(int64(p))
		}
		return value.NewRecordVal("", map[string]value.Value{
			"rref":   ratMatToValue(R),
			"rank":   value.Int64(int64(len(pivots))),
			"pivots": value.List(pVals),
			"status": value.Status(status),
			"cert":   certVal,
		}, []string{"rref", "rank", "pivots", "status", "cert"}), nil
	})

	reg("mat_inv", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mat_inv", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		A, err := asRatMatrix(args[0], ctx.Span, "mat_inv")
		if err != nil {
			return nil, err
		}
		B, err := A.Inv()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ev := kernel.MatCertEvidence{
			Op: "inv",
			A:  ratMatToStrings(A),
			B:  ratMatToStrings(B),
		}
		status, certVal := e.emitMatCert(ctx.Span, "inv", "A * B == I", ev)
		return value.NewRecordVal("", map[string]value.Value{
			"inv":    ratMatToValue(B),
			"status": value.Status(status),
			"cert":   certVal,
		}, []string{"inv", "status", "cert"}), nil
	})

	reg("mat_nullspace", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mat_nullspace", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		A, err := asRatMatrix(args[0], ctx.Span, "mat_nullspace")
		if err != nil {
			return nil, err
		}
		N, err := A.Nullspace()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		_, _, _, pivots, err := A.RREF()
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ev := kernel.MatCertEvidence{
			Op:     "nullspace",
			A:      ratMatToStrings(A),
			N:      ratMatToStrings(N),
			Pivots: pivots,
		}
		status, certVal := e.emitMatCert(ctx.Span, "nullspace", fmt.Sprintf("A * N == 0 (nullity=%d)", N.Cols), ev)
		return value.NewRecordVal("", map[string]value.Value{
			"basis":   ratMatToValue(N),
			"nullity": value.Int64(int64(N.Cols)),
			"status":  value.Status(status),
			"cert":    certVal,
		}, []string{"basis", "nullity", "status", "cert"}), nil
	})

	reg("mat_solve", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mat_solve", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		A, err := asRatMatrix(args[0], ctx.Span, "mat_solve")
		if err != nil {
			return nil, err
		}
		b, err := asRatVec(args[1], ctx.Span, "mat_solve")
		if err != nil {
			return nil, err
		}
		x, err := A.Solve(b)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		ev := kernel.MatCertEvidence{
			Op:  "solve",
			A:   ratMatToStrings(A),
			RHS: ratVecToStrings(b),
			X:   ratVecToStrings(x),
		}
		status, certVal := e.emitMatCert(ctx.Span, "solve", "A * x == b", ev)
		return value.NewRecordVal("", map[string]value.Value{
			"x":      ratVecToValue(x),
			"status": value.Status(status),
			"cert":   certVal,
		}, []string{"x", "status", "cert"}), nil
	})

	reg("mat_charpoly", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("mat_charpoly", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		A, err := asRatMatrix(args[0], ctx.Span, "mat_charpoly")
		if err != nil {
			return nil, err
		}
		w, err := A.CharPolyWitness(nil)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		evals := make([]kernel.CharPolyEvalWitness, len(w.Points))
		for i, pt := range w.Points {
			perm, err := permMatrixToSlice(pt.P)
			if err != nil {
				return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
			}
			evals[i] = kernel.CharPolyEvalWitness{
				Lambda: pt.Lambda.String(),
				Value:  ratStr(pt.Value),
				LU: kernel.MatLUWitness{
					P: perm,
					L: ratMatToStrings(pt.L),
					U: ratMatToStrings(pt.U),
				},
			}
		}
		ev := kernel.MatCertEvidence{
			Op:        "charpoly",
			A:         ratMatToStrings(A),
			Coeffs:    ratVecToStrings(w.Coeffs),
			CharEvals: evals,
		}
		status, certVal := e.emitMatCert(ctx.Span, "charpoly", "charpoly(A)", ev)
		return value.NewRecordVal("", map[string]value.Value{
			"coeffs": ratVecToValue(w.Coeffs),
			"status": value.Status(status),
			"cert":   certVal,
		}, []string{"coeffs", "status", "cert"}), nil
	})

	reg("krawczyk_solve", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if len(args) < 2 || len(args) > 3 {
			return nil, runtimeErr("E_ARITY", ctx.Span, "krawczyk_solve() expects 2 or 3 arguments: (a_iv, b_iv[, prec])")
		}
		prec := linalg.DefaultKrawczykPrec
		if len(args) == 3 {
			p, err := asInt64(args[2], ctx.Span, "krawczyk_solve")
			if err != nil {
				return nil, err
			}
			if p > 0 {
				prec = uint(p)
			}
		}
		A, err := asIVMatrix(args[0], prec, ctx.Span, "krawczyk_solve")
		if err != nil {
			return nil, err
		}
		b, err := asIVVec(args[1], prec, ctx.Span, "krawczyk_solve")
		if err != nil {
			return nil, err
		}
		res, err := linalg.KrawczykSolve(A, b, prec)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		boxVals := make([]value.Value, len(res.Box))
		for i, iv := range res.Box {
			boxVals[i] = value.Interval(iv)
		}
		var status kernel.Status
		var certVal value.Value
		if res.Unique {
			status = kernel.StatusCertified
			aPairs := make([][][2]string, A.Rows)
			for i := 0; i < A.Rows; i++ {
				aPairs[i] = make([][2]string, A.Cols)
				for j := 0; j < A.Cols; j++ {
					iv, _ := A.At(i, j)
					aPairs[i][j] = ivToRatPair(iv)
				}
			}
			bPairs := make([][2]string, len(b))
			for i, iv := range b {
				bPairs[i] = ivToRatPair(iv)
			}
			xPairs := make([][2]string, len(res.Box))
			for i, iv := range res.Box {
				xPairs[i] = ivToRatPair(iv)
			}
			var rStr [][]string
			if res.R != nil {
				rStr = make([][]string, res.R.Rows)
				for i := 0; i < res.R.Rows; i++ {
					rStr[i] = make([]string, res.R.Cols)
					for j := 0; j < res.R.Cols; j++ {
						riv, _ := res.R.At(i, j)
						mid := riv.Midpoint()
						mr, _ := mid.Rat(nil)
						if mr == nil {
							mr = big.NewRat(0, 1)
						}
						rStr[i][j] = mr.RatString()
					}
				}
			}
			ev := kernel.MatCertEvidence{
				Op:      "krawczyk",
				AIv:     aPairs,
				BIv:     bPairs,
				XBox:    xPairs,
				RApprox: rStr,
				Prec:    res.Prec,
			}
			obl, oerr := kernel.NewObligation(e.nextID("krawczyk"), ctx.Span, status, kernel.RuleMatCert, "K(X) ⊆_strict X", ev)
			if oerr != nil {
				return nil, runtimeErr("E_CERT_INVALID", ctx.Span, oerr.Error())
			}
			if verr := kernel.VerifyObligation(&obl); verr != nil {
				status = kernel.StatusUnknown
				obl.Status = kernel.StatusUnknown
				obl.Rule = kernel.RuleRuntimeCheck
				certVal = value.CertObl(&obl)
			} else {
				e.recordObligation(obl)
				_, certVal = makeV2CertVal(obl)
			}
		} else {
			status = kernel.StatusUnknown
			obl, _ := kernel.NewObligation(e.nextID("krawczyk"), ctx.Span, status, kernel.RuleRuntimeCheck, "Krawczyk enclosure not certified", nil)
			certVal = value.CertObl(&obl)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"box":    value.List(boxVals),
			"unique": value.Bool(res.Unique),
			"iters":  value.Int64(int64(res.Iters)),
			"status": value.Status(status),
			"cert":   certVal,
		}, []string{"box", "unique", "iters", "status", "cert"}), nil
	})
}

func (e *Evaluator) emitMatCert(span diag.Span, op, goal string, ev kernel.MatCertEvidence) (kernel.Status, value.Value) {
	obl, err := kernel.NewObligation(e.nextID("mat_"+op), span, kernel.StatusProved, kernel.RuleMatCert, goal, ev)
	if err != nil {
		return kernel.StatusUnknown, value.CertObl(&kernel.Obligation{ID: "err", Status: kernel.StatusUnknown, Rule: kernel.RuleRuntimeCheck, Goal: goal})
	}
	if verr := kernel.VerifyObligation(&obl); verr != nil {
		obl.Status = kernel.StatusUnknown
		obl.Rule = kernel.RuleRuntimeCheck
		return kernel.StatusUnknown, value.CertObl(&obl)
	}
	e.recordObligation(obl)
	_, cv := makeV2CertVal(obl)
	return kernel.StatusProved, cv
}

// ============================================================================
// 6. Combinatorics, SMT, Certified ODE Enclosure & BMC / CEGIS
// ============================================================================

func (e *Evaluator) installSmtOdeBmcBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("schur_cnf", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("schur_cnf", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		n, err := asInt64(args[0], ctx.Span, "schur_cnf")
		if err != nil {
			return nil, err
		}
		colors, err := asInt64(args[1], ctx.Span, "schur_cnf")
		if err != nil {
			return nil, err
		}
		if n < 0 || colors <= 0 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "schur_cnf() requires n >= 0 and colors >= 1")
		}
		cnf, _ := smt.SchurCNF(int(n), int(colors))
		clauses := make([]value.Value, len(cnf.Clauses))
		for i, cl := range cnf.Clauses {
			lits := make([]value.Value, len(cl))
			for j, lit := range cl {
				v := int64(rup.LitVar(lit) + 1)
				if rup.LitNeg(lit) {
					v = -v
				}
				lits[j] = value.Int64(v)
			}
			clauses[i] = value.List(lits)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"vars":        value.Int64(int64(cnf.NumVars)),
			"num_vars":    value.Int64(int64(cnf.NumVars)),
			"num_clauses": value.Int64(int64(len(cnf.Clauses))),
			"clauses":     value.List(clauses),
		}, []string{"vars", "num_vars", "num_clauses", "clauses"}), nil
	})

	reg("smt_solve", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("smt_solve", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "smt_solve")
		if err != nil {
			return nil, err
		}
		s := smt.NewSolver()
		var numVars int
		var clauses []rup.Clause
		var atoms []kernel.SmtAtom
		seenAtomVar := make(map[int]bool)
		if v, ok := spec["num_vars"]; ok {
			nv, err := asInt64(v, ctx.Span, "smt_solve")
			if err != nil {
				return nil, err
			}
			numVars = int(nv)
			for i := 0; i < numVars; i++ {
				s.BoolVar(fmt.Sprintf("b%d", i+1))
			}
		}
		if v, ok := spec["clauses"]; ok {
			clList, ok := v.(value.ListVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "smt_solve() clauses must be List[List[Int]]")
			}
			clauses = make([]rup.Clause, len(clList.Items))
			for i, item := range clList.Items {
				ll, ok := item.(value.ListVal)
				if !ok {
					return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "smt_solve() clause must be List[Int]")
				}
				cl := make(rup.Clause, len(ll.Items))
				for j, lv := range ll.Items {
					d, err := asInt64(lv, ctx.Span, "smt_solve")
					if err != nil {
						return nil, err
					}
					if d == 0 {
						return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "smt_solve() DIMACS literal cannot be 0")
					}
					if d > 0 {
						cl[j] = rup.Lit(int(d-1), false)
					} else {
						cl[j] = rup.Lit(int(-d-1), true)
					}
				}
				clauses[i] = cl
				s.AddClause(cl...)
			}
		}
		var intVars []string
		intVarSet := make(map[string]bool)
		if v, ok := spec["int_vars"]; ok {
			iv, err := asVarList(v, ctx.Span, "smt_solve")
			if err != nil {
				return nil, err
			}
			intVars = iv
			for _, name := range iv {
				intVarSet[name] = true
				s.DeclareInt(name)
			}
		}
		if v, ok := spec["equalities"]; ok {
			pairs, ok := v.(value.ListVal)
			if ok {
				for _, p := range pairs.Items {
					pl, ok := p.(value.ListVal)
					if ok && len(pl.Items) == 2 {
						aStr := value.FormatDisplay(pl.Items[0])
						bStr := value.FormatDisplay(pl.Items[1])
						a := s.Term(aStr)
						b := s.Term(bStr)
						lit := s.Eq(a, b)
						s.AddClause(lit)
						vID := rup.LitVar(lit)
						if !seenAtomVar[vID] {
							seenAtomVar[vID] = true
							atoms = append(atoms, kernel.SmtAtom{
								Var:  vID,
								Kind: "eq",
								Expr: fmt.Sprintf("%s == %s", aStr, bStr),
							})
						}
					}
				}
			}
		}
		if v, ok := spec["disequalities"]; ok {
			pairs, ok := v.(value.ListVal)
			if ok {
				for _, p := range pairs.Items {
					pl, ok := p.(value.ListVal)
					if ok && len(pl.Items) == 2 {
						aStr := value.FormatDisplay(pl.Items[0])
						bStr := value.FormatDisplay(pl.Items[1])
						a := s.Term(aStr)
						b := s.Term(bStr)
						lit := s.Neq(a, b)
						s.AddClause(lit)
						vID := rup.LitVar(lit)
						if !seenAtomVar[vID] {
							seenAtomVar[vID] = true
							atoms = append(atoms, kernel.SmtAtom{
								Var:  vID,
								Kind: "eq",
								Expr: fmt.Sprintf("%s == %s", aStr, bStr),
							})
						}
					}
				}
			}
		}
		if v, ok := spec["constraints"]; ok {
			clList, ok := v.(value.ListVal)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "smt_solve() constraints must be List[Map]")
			}
			for _, item := range clList.Items {
				cm, err := asSpecMap(item, ctx.Span, "smt_solve")
				if err != nil {
					return nil, err
				}
				coeffs := make(map[string]*big.Rat)
				if lv, ok := cm["lhs"]; ok {
					lm, err := asSpecMap(lv, ctx.Span, "smt_solve")
					if err != nil {
						return nil, err
					}
					for k, cv := range lm {
						cr, ok := toExactRat(cv)
						if !ok {
							return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "smt_solve() constraint lhs coeff must be Int or Rat")
						}
						coeffs[k] = cr.ToBigRat()
					}
				}
				opStr := "<="
				if ov, ok := cm["op"]; ok {
					opStr = value.FormatDisplay(ov)
				}
				rhsRat := big.NewRat(0, 1)
				if rv, ok := cm["rhs"]; ok {
					rr, ok := toExactRat(rv)
					if !ok {
						return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "smt_solve() constraint rhs must be Int or Rat")
					}
					rhsRat = rr.ToBigRat()
				}
				var op smt.CmpOp
				switch strings.TrimSpace(opStr) {
				case "<=":
					op = smt.OpLE
				case "<":
					op = smt.OpLT
				case ">=":
					op = smt.OpGE
				case ">":
					op = smt.OpGT
				case "==", "=":
					op = smt.OpEQ
				default:
					return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("smt_solve() unknown constraint op %q", opStr))
				}
				addAtom := func(lc smt.LinearConstraint) {
					lit := s.Arith(lc)
					s.AddClause(lit)
					vID := rup.LitVar(lit)
					if seenAtomVar[vID] {
						return
					}
					seenAtomVar[vID] = true
					atomKind := "lra"
					for vname := range lc.Coeffs {
						if intVarSet[vname] {
							atomKind = "lia"
							break
						}
					}
					if !rup.LitNeg(lit) {
						atoms = append(atoms, kernel.SmtAtom{
							Var:  vID,
							Kind: atomKind,
							Expr: formatSmtConstraint(lc),
						})
					} else {
						atoms = append(atoms, kernel.SmtAtom{
							Var:  vID,
							Kind: atomKind,
							Expr: formatSmtConstraint(smt.LinearConstraint{Coeffs: lc.Coeffs, Op: lc.Op.Negate(), RHS: lc.RHS}),
						})
					}
				}
				if op == smt.OpEQ {
					addAtom(smt.LinearConstraint{Coeffs: coeffs, Op: smt.OpLE, RHS: rhsRat})
					addAtom(smt.LinearConstraint{Coeffs: coeffs, Op: smt.OpGE, RHS: rhsRat})
				} else {
					addAtom(smt.LinearConstraint{Coeffs: coeffs, Op: op, RHS: rhsRat})
				}
			}
		}

		res := s.Solve(true)
		boolModel := value.NewMapVal()
		for i, b := range res.BoolModel {
			boolModel.SetString(fmt.Sprintf("b%d", i+1), value.Bool(b))
		}
		ratEnvMap := value.NewMapVal()
		ratEnvStr := make(map[string]string, len(res.RatEnv))
		// Insert in sorted name order: ranging over the Go map would make the printed rat_env order
		// nondeterministic from run to run.
		envKeys := make([]string, 0, len(res.RatEnv))
		for k := range res.RatEnv {
			envKeys = append(envKeys, k)
		}
		sort.Strings(envKeys)
		for _, k := range envKeys {
			r := res.RatEnv[k]
			ratEnvMap.SetString(k, value.RatBig(r))
			ratEnvStr[k] = r.RatString()
		}

		var status kernel.Status
		var satFlag bool
		var certVal value.Value
		switch res.Status {
		case smt.SAT:
			satFlag = true
			status = kernel.StatusProved
			ev := kernel.SmtModelEvidence{
				NumVars:    res.NumVars,
				Clauses:    res.OrigCNF,
				Atoms:      atoms,
				Model:      res.BoolModel,
				RatEnv:     ratEnvStr,
				IntVars:    intVars,
				EufClasses: res.EUFClasses,
			}
			if len(ev.Clauses) == 0 {
				ev.Clauses = clauses
			}
			obl, _ := kernel.NewObligation(e.nextID("smt_sat"), ctx.Span, status, kernel.RuleSmtModel, "SMT SAT model", ev)
			if verr := kernel.VerifyObligation(&obl); verr != nil {
				// Pure theory SAT with internal atoms may emit checked witness when kernel atom map is empty.
				status = kernel.StatusChecked
				obl.Status = kernel.StatusChecked
				obl.Rule = kernel.RuleRuntimeCheck
				certVal = value.CertObl(&obl)
			} else {
				e.recordObligation(obl)
				_, certVal = makeV2CertVal(obl)
			}
		case smt.UNSAT:
			satFlag = false
			status = kernel.StatusRefuted
			if len(res.Lemmas) == 0 && len(res.RUPTrace) > 0 && len(clauses) > 0 {
				// Pure Boolean SAT UNSAT: emit verified SatUnsatRup cert (works in both v1 and v2!).
				ev := kernel.SatUnsatRupEvidence{
					NumVars: res.NumVars,
					Clauses: clauses,
					Trace:   res.RUPTrace,
				}
				obl, _ := kernel.NewObligation(e.nextID("smt_unsat"), ctx.Span, kernel.StatusRefuted, kernel.RuleSatUnsatRup, "SMT/SAT UNSAT", ev)
				if verr := kernel.VerifyObligation(&obl); verr == nil {
					e.recordObligation(obl)
					certVal = value.CertObl(&obl)
				} else {
					obl.Status = kernel.StatusUnknown
					obl.Rule = kernel.RuleRuntimeCheck
					status = kernel.StatusUnknown
					certVal = value.CertObl(&obl)
				}
			} else if kLemmas, kAtoms, kNumVars, ok := convertSmtLemmasToKernel(res.Lemmas, atoms, res.NumVars, intVars); ok && len(res.RUPTrace) > 0 {
				ev := kernel.SmtUnsatEvidence{
					NumVars: kNumVars,
					Clauses: res.OrigCNF,
					Atoms:   kAtoms,
					IntVars: intVars,
					Lemmas:  kLemmas,
					Trace:   res.RUPTrace,
				}
				obl, _ := kernel.NewObligation(e.nextID("smt_unsat"), ctx.Span, kernel.StatusRefuted, kernel.RuleSmtUnsat, "SMT UNSAT", ev)
				if verr := kernel.VerifyObligation(&obl); verr == nil {
					e.recordObligation(obl)
					_, certVal = makeV2CertVal(obl)
				} else {
					obl.Status = kernel.StatusRefuted
					obl.Rule = kernel.RuleRuntimeCheck
					certVal = value.CertObl(&obl)
				}
			} else {
				obl, _ := kernel.NewObligation(e.nextID("smt_unsat"), ctx.Span, status, kernel.RuleRuntimeCheck, "SMT UNSAT", nil)
				certVal = value.CertObl(&obl)
			}
		default:
			status = kernel.StatusUnknown
			obl, _ := kernel.NewObligation(e.nextID("smt"), ctx.Span, status, kernel.RuleRuntimeCheck, "SMT UNKNOWN", nil)
			certVal = value.CertObl(&obl)
		}

		return value.NewRecordVal("", map[string]value.Value{
			"status":      value.Status(status),
			"sat":         value.Bool(satFlag),
			"model":       boolModel,
			"rat_env":     ratEnvMap,
			"lemmas":      value.Int64(int64(len(res.Lemmas))),
			"rup_clauses": value.Int64(int64(len(res.RUPTrace))),
			"cert":        certVal,
		}, []string{"status", "sat", "model", "rat_env", "lemmas", "rup_clauses", "cert"}), nil
	})

	reg("ode_enclose", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("ode_enclose", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "ode_enclose")
		if err != nil {
			return nil, err
		}
		rhsVal, ok := spec["rhs"]
		if !ok {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "ode_enclose() requires rhs: List[Sym]")
		}
		rhs, err := asSymList(rhsVal, ctx.Span, "ode_enclose")
		if err != nil {
			return nil, err
		}
		varsVal, ok := spec["vars"]
		if !ok {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "ode_enclose() requires vars: List[Sym|String]")
		}
		vars, err := asVarList(varsVal, ctx.Span, "ode_enclose")
		if err != nil {
			return nil, err
		}
		tVar := "t"
		if tv, ok := spec["t_var"]; ok {
			tVar = value.FormatDisplay(tv)
		}
		prec := uint(128)
		if pv, ok := spec["prec"]; ok {
			p64, err := asInt64(pv, ctx.Span, "ode_enclose")
			if err != nil {
				return nil, err
			}
			if p64 >= 53 {
				prec = uint(p64)
			}
		}
		t0 := num.NewIntervalFromInt(num.NewInt(0), prec)
		if t0v, ok := spec["t0"]; ok {
			t0, err = toIntervalExact(t0v, prec)
			if err != nil {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("ode_enclose() t0: %v", err))
			}
		}
		y0List, ok := spec["y0"].(value.ListVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "ode_enclose() requires y0: List[Interval|Rat|Int]")
		}
		y0 := make([]*num.Interval, len(y0List.Items))
		for i, it := range y0List.Items {
			iv, err := toIntervalExact(it, prec)
			if err != nil {
				return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, fmt.Sprintf("ode_enclose() y0[%d]: %v", i, err))
			}
			y0[i] = iv
		}
		dtVal, ok := spec["dt"]
		if !ok {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, "ode_enclose() requires dt: Rat|Int")
		}
		dt, ok := toExactRat(dtVal)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "ode_enclose() dt must be exact Rat or Int")
		}
		steps := int64(1)
		if sv, ok := spec["steps"]; ok {
			steps, err = asInt64(sv, ctx.Span, "ode_enclose")
			if err != nil {
				return nil, err
			}
		}
		order := 6
		if ov, ok := spec["order"]; ok {
			o64, err := asInt64(ov, ctx.Span, "ode_enclose")
			if err != nil {
				return nil, err
			}
			order = int(o64)
		}
		cfg := ode.Config{
			RHS:      rhs,
			Vars:     vars,
			TimeVar:  tVar,
			T0:       t0,
			Y0:       y0,
			StepSize: dt,
			Steps:    int(steps),
			Order:    order,
			Prec:     prec,
		}
		res, err := ode.Enclose(cfg)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		last := res.Steps[len(res.Steps)-1]
		yEndVals := make([]value.Value, len(last.YOut))
		widths := make([]value.Value, len(last.YOut))
		for i, iv := range last.YOut {
			yEndVals[i] = value.Interval(iv)
			widths[i] = value.Float(iv.Width())
		}
		rhsStrs := make([]string, len(rhs))
		for i, ex := range rhs {
			rhsStrs[i] = ex.String()
		}
		evSteps := make([]kernel.OdeStepEvidence, len(res.Steps))
		for i, st := range res.Steps {
			yin := make([][2]string, len(st.YIn))
			yhull := make([][2]string, len(st.YHull))
			yout := make([][2]string, len(st.YOut))
			for j := range st.YIn {
				yin[j] = ivToRatPair(st.YIn[j])
				yhull[j] = ivToRatPair(st.YHull[j])
				yout[j] = ivToRatPair(st.YOut[j])
			}
			evSteps[i] = kernel.OdeStepEvidence{
				T0:    ivToRatPair(st.T0),
				T1:    ivToRatPair(st.T1),
				YIn:   yin,
				YHull: yhull,
				YOut:  yout,
				Order: st.Order,
			}
		}
		status := kernel.StatusCertified
		ev := kernel.OdeEnclosureEvidence{
			TVar:  tVar,
			Vars:  vars,
			RHS:   rhsStrs,
			Steps: evSteps,
			Prec:  prec,
		}
		obl, _ := kernel.NewObligation(e.nextID("ode"), ctx.Span, status, kernel.RuleOdeEnclosure, "certified ODE interval enclosure", ev)
		var certVal value.Value
		if verr := kernel.VerifyObligation(&obl); verr != nil {
			status = kernel.StatusUnknown
			obl.Status = kernel.StatusUnknown
			obl.Rule = kernel.RuleRuntimeCheck
			certVal = value.CertObl(&obl)
		} else {
			e.recordObligation(obl)
			_, certVal = makeV2CertVal(obl)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"status":   value.Status(status),
			"verified": value.Bool(res.Verified && status == kernel.StatusCertified),
			"steps":    value.Int64(int64(len(res.Steps))),
			"t_end":    value.Interval(last.T1),
			"y_end":    value.List(yEndVals),
			"widths":   value.List(widths),
			"cert":     certVal,
		}, []string{"status", "verified", "steps", "t_end", "y_end", "widths", "cert"}), nil
	})

	reg("bmc_check", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("bmc_check", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "bmc_check")
		if err != nil {
			return nil, err
		}
		model := "mutex_fixed"
		if mv, ok := spec["model"]; ok {
			model = value.FormatDisplay(mv)
		}
		mode := "bmc"
		if mv, ok := spec["mode"]; ok {
			mode = value.FormatDisplay(mv)
		}
		k := 3
		if kv, ok := spec["k"]; ok {
			k64, err := asInt64(kv, ctx.Span, "bmc_check")
			if err != nil {
				return nil, err
			}
			k = int(k64)
		}
		var sys bmc.System
		switch model {
		case "mutex_buggy":
			sys = bmc.MutexBuggy()
		case "mutex_fixed":
			sys = bmc.MutexFixed()
		default:
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("bmc_check() unknown model %q (expected \"mutex_buggy\" or \"mutex_fixed\")", model))
		}
		var res *bmc.CheckResult
		switch mode {
		case "bmc":
			res, err = bmc.Check(sys, k)
		case "k_induction":
			res, err = bmc.CheckKInduction(sys, k)
		default:
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("bmc_check() unknown mode %q (expected \"bmc\" or \"k_induction\")", mode))
		}
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		traceVals := make([]value.Value, len(res.Trace))
		for i, st := range res.Trace {
			m := value.NewMapVal()
			for name, bv := range st {
				m.SetString(name, value.Bool(bv))
			}
			traceVals[i] = m
		}
		initExpr, transExpr, safeExpr := "cs0 == 0 && cs1 == 0", "(cs0_next == 0 || cs0 == 1 || cs1 == 0) && (cs1_next == 0 || cs1 == 1 || cs0 == 0)", "cs0 + cs1 <= 1"
		if model == "mutex_fixed" {
			initExpr = "cs0 == 0 && cs1 == 0 && turn == 0"
			transExpr = "(cs0_next == 0 || turn == 0) && (cs1_next == 0 || turn == 1) && (turn_next == 1 - turn)"
			safeExpr = "cs0 + cs1 <= 1"
		}
		status := kernel.Status(res.Status)
		obl, _ := kernel.NewObligation(e.nextID("bmc"), ctx.Span, status, kernel.RuleRuntimeCheck, fmt.Sprintf("bmc_check(%s, %s, k=%d)", model, mode, k), nil)
		switch res.Status {
		case "REFUTED":
			if len(res.Trace) > 0 {
				end := len(res.Trace)
				if res.FailingStep >= 0 && res.FailingStep+1 < end {
					end = res.FailingStep + 1
				}
				steps := make([]kernel.BmcStep, end)
				for i := 0; i < end; i++ {
					st := res.Trace[i]
					sm := make(map[string]string, len(st))
					for name, bv := range st {
						if bv {
							sm[name] = "1"
						} else {
							sm[name] = "0"
						}
					}
					steps[i] = kernel.BmcStep{Step: i, State: sm}
				}
				bmcEv := kernel.BmcCertEvidence{
					Mode:  "refuted",
					K:     k,
					Init:  initExpr,
					Trans: transExpr,
					Safe:  safeExpr,
					Trace: steps,
				}
				o2, _ := kernel.NewObligation(e.nextID("bmc"), ctx.Span, kernel.StatusRefuted, kernel.RuleBmcCert, fmt.Sprintf("BMC refuted(%d) %s", k, model), bmcEv)
				if kernel.VerifyObligation(&o2) == nil {
					obl = o2
				}
			}
		case "BOUNDED":
			if res.BaseProof != nil && res.BaseProof.Verified && len(res.BaseProof.RUPTrace) > 0 {
				ev := kernel.SatUnsatRupEvidence{
					NumVars: res.BaseProof.CNF.NumVars,
					Clauses: res.BaseProof.CNF.Clauses,
					Trace:   res.BaseProof.RUPTrace,
				}
				sp, _ := kernel.NewObligation(e.nextID("bmc_base"), ctx.Span, kernel.StatusRefuted, kernel.RuleSatUnsatRup, "BMC k-unrolling UNSAT", ev)
				if kernel.VerifyObligation(&sp) == nil {
					bmcEv := kernel.BmcCertEvidence{
						Mode:  "bounded",
						K:     k,
						Init:  initExpr,
						Trans: transExpr,
						Safe:  safeExpr,
					}
					o2, _ := kernel.NewObligation(e.nextID("bmc"), ctx.Span, kernel.StatusBounded, kernel.RuleBmcCert, fmt.Sprintf("BMC bounded(%d) %s", k, model), bmcEv, sp)
					if kernel.VerifyObligation(&o2) == nil {
						obl = o2
					}
				}
			}
		case "PROVED":
			if res.BaseProof != nil && res.BaseProof.Verified && len(res.BaseProof.RUPTrace) > 0 &&
				res.StepProof != nil && res.StepProof.Verified && len(res.StepProof.RUPTrace) > 0 {
				baseEv := kernel.SatUnsatRupEvidence{
					NumVars: res.BaseProof.CNF.NumVars,
					Clauses: res.BaseProof.CNF.Clauses,
					Trace:   res.BaseProof.RUPTrace,
				}
				stepEv := kernel.SatUnsatRupEvidence{
					NumVars: res.StepProof.CNF.NumVars,
					Clauses: res.StepProof.CNF.Clauses,
					Trace:   res.StepProof.RUPTrace,
				}
				spBase, _ := kernel.NewObligation(e.nextID("bmc_base"), ctx.Span, kernel.StatusProved, kernel.RuleSatUnsatRup, "NOT(base_unsafe)", baseEv)
				spStep, _ := kernel.NewObligation(e.nextID("bmc_step"), ctx.Span, kernel.StatusProved, kernel.RuleSatUnsatRup, "NOT(ind_step_unsafe)", stepEv)
				spSafe, _ := kernel.NewObligation(e.nextID("bmc_safe"), ctx.Span, kernel.StatusProved, kernel.RuleSatUnsatRup, "NOT(safety_violated_inductive)", stepEv)
				bmcEv := kernel.BmcCertEvidence{
					Mode:  "k_induction",
					K:     k,
					Init:  initExpr,
					Trans: transExpr,
					Safe:  safeExpr,
				}
				o2, _ := kernel.NewObligation(e.nextID("bmc"), ctx.Span, kernel.StatusProved, kernel.RuleBmcCert, fmt.Sprintf("BMC k-induction(%d) %s", k, model), bmcEv, spBase, spStep, spSafe)
				if kernel.VerifyObligation(&o2) == nil {
					obl = o2
				}
			}
		}
		var certVal value.Value
		if kernel.IsV2Rule(obl.Rule) {
			e.recordObligation(obl)
			_, certVal = makeV2CertVal(obl)
		} else {
			certVal = value.CertObl(&obl)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"status":       value.Status(status),
			"mode":         value.String(res.Mode),
			"bound":        value.Int64(int64(res.Bound)),
			"trace":        value.List(traceVals),
			"failing_step": value.Int64(int64(res.FailingStep)),
			"cert":         certVal,
		}, []string{"status", "mode", "bound", "trace", "failing_step", "cert"}), nil
	})

	reg("synthesize", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("synthesize", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "synthesize")
		if err != nil {
			return nil, err
		}
		mode := "linear"
		if mv, ok := spec["mode"]; ok {
			mode = value.FormatDisplay(mv)
		}
		var sSpec bmc.SynthSpec
		if nm, ok := spec["name"]; ok {
			sSpec.Name = value.FormatDisplay(nm)
		} else {
			sSpec.Name = "synth"
		}
		if mode == "linear" {
			var inputVars []string
			if iv, ok := spec["input_vars"]; ok {
				inputVars, err = asVarList(iv, ctx.Span, "synthesize")
				if err != nil {
					return nil, err
				}
			} else {
				inputVars = []string{"x"}
			}
			pMin, pMax := int64(-4), int64(4)
			if v, ok := spec["param_min"]; ok {
				pMin, _ = asInt64(v, ctx.Span, "synthesize")
			}
			if v, ok := spec["param_max"]; ok {
				pMax, _ = asInt64(v, ctx.Span, "synthesize")
			}
			inMin, inMax := int64(-3), int64(3)
			if v, ok := spec["input_min"]; ok {
				inMin, _ = asInt64(v, ctx.Span, "synthesize")
			}
			if v, ok := spec["input_max"]; ok {
				inMax, _ = asInt64(v, ctx.Span, "synthesize")
			}
			exactDom := false
			if v, ok := spec["exact_domain"]; ok {
				if bv, ok := v.(value.BoolVal); ok {
					exactDom = bv.V
				}
			}
			var targetParams []int64
			if v, ok := spec["target_params"]; ok {
				tp, err := asIntSlice(v, ctx.Span, "synthesize")
				if err != nil {
					return nil, err
				}
				targetParams = make([]int64, len(tp))
				for i, x := range tp {
					targetParams[i] = int64(x)
				}
			}
			var exInputs [][]int64
			var exOutputs []*big.Int
			if v, ok := spec["examples"]; ok {
				el, ok := v.(value.ListVal)
				if !ok {
					return nil, runtimeErr("E_TYPE_MISMATCH", ctx.Span, "synthesize() examples must be List[Map]")
				}
				for _, it := range el.Items {
					em, err := asSpecMap(it, ctx.Span, "synthesize")
					if err != nil {
						return nil, err
					}
					ins, err := asIntSlice(em["inputs"], ctx.Span, "synthesize")
					if err != nil {
						return nil, err
					}
					ins64 := make([]int64, len(ins))
					for i, x := range ins {
						ins64[i] = int64(x)
					}
					outI, err := asInt(em["output"], ctx.Span, "synthesize")
					if err != nil {
						return nil, err
					}
					exInputs = append(exInputs, ins64)
					exOutputs = append(exOutputs, outI.ToBigInt())
				}
			}
			ls := &bmc.LinearSpec{
				InputVars:     inputVars,
				ParamMin:      pMin,
				ParamMax:      pMax,
				InputMin:      inMin,
				InputMax:      inMax,
				DomainIsExact: exactDom,
			}
			if len(targetParams) > 0 {
				ls.Check = func(params, inputs []int64) bool {
					got, err := bmc.LinearEval(params, inputs)
					want, err2 := bmc.LinearEval(targetParams, inputs)
					return err == nil && err2 == nil && got.Cmp(want) == 0
				}
			} else if len(exInputs) > 0 {
				ls.Check = func(params, inputs []int64) bool {
					for i, ex := range exInputs {
						if len(ex) != len(inputs) {
							continue
						}
						eq := true
						for j := range ex {
							if ex[j] != inputs[j] {
								eq = false
								break
							}
						}
						if eq {
							got, err := bmc.LinearEval(params, inputs)
							return err == nil && got.Cmp(exOutputs[i]) == 0
						}
					}
					return true
				}
			}
			sSpec.Linear = ls
		} else {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, fmt.Sprintf("synthesize() unsupported mode %q", mode))
		}
		res, err := bmc.Synthesize(sSpec)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", ctx.Span, err.Error())
		}
		pm := value.NewMapVal()
		for k, v := range res.ParamMap {
			pm.SetString(k, value.Bool(v))
		}
		for i, p := range res.Params {
			pm.SetString(fmt.Sprintf("p%d", i), value.Int64(p))
		}
		status := kernel.Status(res.Status)
		obl, _ := kernel.NewObligation(e.nextID("synth"), ctx.Span, status, kernel.RuleRuntimeCheck, res.Candidate, nil)
		if res.Status == "BOUNDED" && mode == "linear" && res.Candidate != "" && sSpec.Linear != nil && len(sSpec.Linear.InputVars) > 0 {
			if elVal, ok := spec["examples"]; ok {
				if el, ok := elVal.(value.ListVal); ok && len(el.Items) > 0 {
					var clauses []string
					var inputs []map[string]string
					for _, it := range el.Items {
						em, merr := asSpecMap(it, ctx.Span, "synthesize")
						if merr != nil {
							continue
						}
						ins, ierr := asIntSlice(em["inputs"], ctx.Span, "synthesize")
						outI, oerr := asInt(em["output"], ctx.Span, "synthesize")
						if ierr != nil || oerr != nil || len(ins) != len(sSpec.Linear.InputVars) {
							continue
						}
						inp := make(map[string]string, len(ins))
						var conds []string
						for j, vn := range sSpec.Linear.InputVars {
							vs := fmt.Sprintf("%d", ins[j])
							inp[vn] = vs
							conds = append(conds, fmt.Sprintf("%s != %s", vn, vs))
						}
						inputs = append(inputs, inp)
						clauses = append(clauses, fmt.Sprintf("(%s || res == %s)", strings.Join(conds, " || "), outI.String()))
					}
					if len(inputs) > 0 && len(clauses) > 0 {
						sEv := kernel.SynthCertEvidence{
							Spec:      strings.Join(clauses, " && "),
							Candidate: res.Candidate,
							Mode:      "bounded",
							ResultVar: "res",
							Inputs:    inputs,
						}
						o2, _ := kernel.NewObligation(e.nextID("synth"), ctx.Span, kernel.StatusBounded, kernel.RuleSynthCert, fmt.Sprintf("synth bounded: %s", res.Candidate), sEv)
						if kernel.VerifyObligation(&o2) == nil {
							obl = o2
						}
					}
				}
			}
		}
		var certVal value.Value
		if kernel.IsV2Rule(obl.Rule) {
			e.recordObligation(obl)
			_, certVal = makeV2CertVal(obl)
		} else {
			certVal = value.CertObl(&obl)
		}
		return value.NewRecordVal("", map[string]value.Value{
			"status":          value.Status(status),
			"candidate":       value.String(res.Candidate),
			"params":          pm,
			"iterations":      value.Int64(int64(res.Iterations)),
			"counterexamples": value.Int64(int64(len(res.Counterexamples))),
			"cert":            certVal,
		}, []string{"status", "candidate", "params", "iterations", "counterexamples", "cert"}), nil
	})
}

// ============================================================================
// Matrix / Vector Helpers for LinAlg
// ============================================================================

func ratStr(r *num.Rat) string {
	if r == nil || r.V == nil {
		return "0"
	}
	return r.ToBigRat().RatString()
}

func asRatVec(v value.Value, span diag.Span, fn string) ([]*num.Rat, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Int|Rat], got %s", fn, v.Kind()))
	}
	out := make([]*num.Rat, len(lv.Items))
	for i, it := range lv.Items {
		r, ok := toExactRat(it)
		if !ok {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() element %d must be Int or Rat", fn, i))
		}
		out[i] = r
	}
	return out, nil
}

func asRatMatrix(v value.Value, span diag.Span, fn string) (*linalg.RatMatrix, error) {
	rowsVal, ok := v.(value.ListVal)
	if !ok || len(rowsVal.Items) == 0 {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects non-empty List[List[Int|Rat]]", fn))
	}
	rows := len(rowsVal.Items)
	firstRow, ok := rowsVal.Items[0].(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() rows must be lists", fn))
	}
	cols := len(firstRow.Items)
	data := make([]*num.Rat, rows*cols)
	for i, rv := range rowsVal.Items {
		rl, ok := rv.(value.ListVal)
		if !ok || len(rl.Items) != cols {
			return nil, runtimeErr("E_SHAPE_MISMATCH", span, fmt.Sprintf("%s() ragged matrix at row %d", fn, i))
		}
		for j, cv := range rl.Items {
			r, ok := toExactRat(cv)
			if !ok {
				return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() entry [%d][%d] must be Int or Rat", fn, i, j))
			}
			data[i*cols+j] = r
		}
	}
	m, err := linalg.NewRatMatrix(rows, cols, data)
	if err != nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
	}
	return m, nil
}

func ratMatToStrings(m *linalg.RatMatrix) [][]string {
	out := make([][]string, m.Rows)
	for i := 0; i < m.Rows; i++ {
		out[i] = make([]string, m.Cols)
		for j := 0; j < m.Cols; j++ {
			r, _ := m.At(i, j)
			out[i][j] = ratStr(r)
		}
	}
	return out
}

func ratVecToStrings(v []*num.Rat) []string {
	out := make([]string, len(v))
	for i, r := range v {
		out[i] = ratStr(r)
	}
	return out
}

func ratMatToValue(m *linalg.RatMatrix) value.Value {
	rows := make([]value.Value, m.Rows)
	for i := 0; i < m.Rows; i++ {
		row := make([]value.Value, m.Cols)
		for j := 0; j < m.Cols; j++ {
			r, _ := m.At(i, j)
			row[j] = value.Rat(r)
		}
		rows[i] = value.List(row)
	}
	return value.List(rows)
}

func ratVecToValue(v []*num.Rat) value.Value {
	out := make([]value.Value, len(v))
	for i, r := range v {
		out[i] = value.Rat(r)
	}
	return value.List(out)
}

func permMatrixToSlice(P *linalg.RatMatrix) ([]int, error) {
	if P == nil || P.Rows != P.Cols {
		return nil, fmt.Errorf("invalid permutation matrix")
	}
	perm := make([]int, P.Rows)
	one := num.NewRat(1, 1)
	for i := 0; i < P.Rows; i++ {
		found := -1
		for j := 0; j < P.Cols; j++ {
			v, _ := P.At(i, j)
			if v.Equal(one) {
				found = j
				break
			}
		}
		if found < 0 {
			return nil, fmt.Errorf("row %d of P has no 1 entry", i)
		}
		perm[i] = found
	}
	return perm, nil
}

func asIVVec(v value.Value, prec uint, span diag.Span, fn string) ([]*num.Interval, error) {
	lv, ok := v.(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects List[Interval|Rat|Int]", fn))
	}
	out := make([]*num.Interval, len(lv.Items))
	for i, it := range lv.Items {
		iv, err := toIntervalExact(it, prec)
		if err != nil {
			return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() elem %d: %v", fn, i, err))
		}
		out[i] = iv
	}
	return out, nil
}

func asIVMatrix(v value.Value, prec uint, span diag.Span, fn string) (*linalg.IVMatrix, error) {
	rowsVal, ok := v.(value.ListVal)
	if !ok || len(rowsVal.Items) == 0 {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() expects non-empty List[List[Interval|Rat|Int]]", fn))
	}
	rows := len(rowsVal.Items)
	firstRow, ok := rowsVal.Items[0].(value.ListVal)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() rows must be lists", fn))
	}
	cols := len(firstRow.Items)
	data := make([]*num.Interval, rows*cols)
	for i, rv := range rowsVal.Items {
		rl, ok := rv.(value.ListVal)
		if !ok || len(rl.Items) != cols {
			return nil, runtimeErr("E_SHAPE_MISMATCH", span, fmt.Sprintf("%s() ragged interval matrix at row %d", fn, i))
		}
		for j, cv := range rl.Items {
			iv, err := toIntervalExact(cv, prec)
			if err != nil {
				return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() entry [%d][%d]: %v", fn, i, j, err))
			}
			data[i*cols+j] = iv
		}
	}
	m, err := linalg.NewIVMatrix(rows, cols, data, prec)
	if err != nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
	}
	return m, nil
}

// Keep unused sat import guard out if needed.
var _ = sat.CNF{}

func formatSmtConstraint(lc smt.LinearConstraint) string {
	var names []string
	for k, v := range lc.Coeffs {
		if v != nil && v.Sign() != 0 {
			names = append(names, k)
		}
	}
	sort.Strings(names)
	var terms []string
	for _, k := range names {
		c := lc.Coeffs[k]
		terms = append(terms, fmt.Sprintf("(%s)*%s", c.RatString(), k))
	}
	lhs := "0"
	if len(terms) > 0 {
		lhs = strings.Join(terms, " + ")
	}
	rhs := "0"
	if lc.RHS != nil {
		rhs = lc.RHS.RatString()
	}
	return fmt.Sprintf("%s %s %s", lhs, lc.Op.String(), rhs)
}

func collectVarsFromFarkas(fc *smt.FarkasCert, set map[string]bool) {
	if fc == nil {
		return
	}
	for _, row := range fc.Rows {
		for k := range row.Coeffs {
			set[k] = true
		}
	}
}

func collectVarsFromBB(node *smt.BBProofNode, set map[string]bool) {
	if node == nil {
		return
	}
	if node.Var != "" {
		set[node.Var] = true
	}
	collectVarsFromFarkas(node.Farkas, set)
	if node.Cut != nil {
		for _, row := range node.Cut.Rows {
			for k := range row.Coeffs {
				set[k] = true
			}
		}
		for k := range node.Cut.Coeffs {
			set[k] = true
		}
	}
	collectVarsFromBB(node.Left, set)
	collectVarsFromBB(node.Right, set)
}

func alignRowLit(lit int32, clauseSet map[int32]bool) int32 {
	if clauseSet[lit] {
		return lit
	}
	if clauseSet[lit^1] {
		return lit ^ 1
	}
	return lit
}

func convertFarkasToKernel(fc *smt.FarkasCert, vars []string, clauseSet map[int32]bool) (*kernel.LinArithEvidence, []int32, bool) {
	if fc == nil || len(fc.Rows) == 0 || len(vars) == 0 {
		return nil, nil, false
	}
	A := make([][]string, len(fc.Rows))
	B := make([]string, len(fc.Rows))
	strict := make([]bool, len(fc.Rows))
	Y := make([]string, len(fc.Rows))
	rowLits := make([]int32, len(fc.Rows))
	for i, row := range fc.Rows {
		ar := make([]string, len(vars))
		for j, v := range vars {
			if cs, ok := row.Coeffs[v]; ok && cs != "" {
				ar[j] = cs
			} else {
				ar[j] = "0"
			}
		}
		A[i] = ar
		B[i] = row.RHS
		strict[i] = row.Strict
		Y[i] = row.Weight
		rowLits[i] = alignRowLit(row.Lit, clauseSet)
	}
	return &kernel.LinArithEvidence{
		A:       A,
		B:       B,
		Strict:  strict,
		FarkasY: Y,
	}, rowLits, true
}

func matchSyntheticRowLits(fc *smt.FarkasCert, lits []int32, fClauseSet map[int32]bool, outAtoms []kernel.SmtAtom) {
	if fc == nil {
		return
	}
	for i, row := range fc.Rows {
		if i >= len(lits) || fClauseSet[lits[i]] {
			continue
		}
		// Match synthetic CG-cut row by exact coefficient+RHS expression against outAtoms.
		rc := make(map[string]*big.Rat, len(row.Coeffs))
		for k, cs := range row.Coeffs {
			if r, rok := new(big.Rat).SetString(cs); rok {
				rc[k] = r
			}
		}
		rr, _ := new(big.Rat).SetString(row.RHS)
		op := smt.OpLE
		if row.Strict {
			op = smt.OpLT
		}
		wantExpr := formatSmtConstraint(smt.LinearConstraint{Coeffs: rc, Op: op, RHS: rr})
		for _, a := range outAtoms {
			negLit := rup.Lit(a.Var, true)
			if a.Expr == wantExpr && fClauseSet[negLit] {
				lits[i] = negLit
				break
			}
		}
	}
}

func convertBBNodeToKernel(node *smt.BBProofNode, vars []string, clauseSet map[int32]bool) (*kernel.BBSplitNode, bool) {
	return convertBBNodeToKernelWithAtoms(node, vars, clauseSet, nil)
}

func convertBBNodeToKernelWithAtoms(node *smt.BBProofNode, vars []string, clauseSet map[int32]bool, outAtoms []kernel.SmtAtom) (*kernel.BBSplitNode, bool) {
	if node == nil {
		return nil, false
	}
	switch node.Kind {
	case "farkas":
		fk, lits, ok := convertFarkasToKernel(node.Farkas, vars, clauseSet)
		if !ok {
			return nil, false
		}
		if len(outAtoms) > 0 {
			matchSyntheticRowLits(node.Farkas, lits, clauseSet, outAtoms)
		}
		return &kernel.BBSplitNode{Farkas: fk, RowLits: lits}, true
	case "split":
		l, lok := convertBBNodeToKernelWithAtoms(node.Left, vars, clauseSet, outAtoms)
		r, rok := convertBBNodeToKernelWithAtoms(node.Right, vars, clauseSet, outAtoms)
		if !lok || !rok {
			return nil, false
		}
		return &kernel.BBSplitNode{
			Var:   node.Var,
			Floor: node.Floor,
			Left:  l,
			Right: r,
		}, true
	default:
		return nil, false
	}
}

func convertCGCutToKernel(cg *smt.CGCutCert, vars, intVars []string, clauseSet map[int32]bool) (*kernel.CGCutProof, bool) {
	if cg == nil || len(cg.Rows) == 0 || len(vars) == 0 {
		return nil, false
	}
	A := make([][]string, len(cg.Rows))
	B := make([]string, len(cg.Rows))
	strict := make([]bool, len(cg.Rows))
	Y := make([]string, len(cg.Rows))
	rowLits := make([]int32, len(cg.Rows))
	for i, row := range cg.Rows {
		ar := make([]string, len(vars))
		for j, v := range vars {
			if cs, ok := row.Coeffs[v]; ok && cs != "" {
				ar[j] = cs
			} else {
				ar[j] = "0"
			}
		}
		A[i] = ar
		B[i] = row.RHS
		strict[i] = row.Strict
		Y[i] = row.Weight
		rowLits[i] = alignRowLit(row.Lit, clauseSet)
	}
	cutCoeffs := make([]string, len(vars))
	for j, v := range vars {
		if cs, ok := cg.Coeffs[v]; ok && cs != "" {
			cutCoeffs[j] = cs
		} else {
			cutCoeffs[j] = "0"
		}
	}
	return &kernel.CGCutProof{
		A:         A,
		B:         B,
		Strict:    strict,
		Y:         Y,
		Vars:      vars,
		IntVars:   intVars,
		CutCoeffs: cutCoeffs,
		CutRHS:    cg.RHS,
		RowLits:   rowLits,
	}, true
}

func parseEufFuncName(term string) string {
	idx := strings.IndexByte(term, '(')
	if idx <= 0 {
		return ""
	}
	return strings.TrimSpace(term[:idx])
}

func convertEufCertToKernel(cert *smt.EUFCert, clause rup.Clause) (*kernel.EufProof, bool) {
	if cert == nil || len(clause) == 0 {
		return nil, false
	}
	seenPrem := make(map[int32]bool, len(clause))
	premises := make([]int32, 0, len(clause))
	for _, lit := range clause {
		p := rup.Neg(lit)
		if !seenPrem[p] {
			seenPrem[p] = true
			premises = append(premises, p)
		}
	}
	for _, p := range cert.Premises {
		if !seenPrem[p] {
			seenPrem[p] = true
			premises = append(premises, p)
		}
	}

	type adjEdge struct {
		to   string
		step int
	}
	adj := make(map[string][]adjEdge)
	var steps []kernel.EufStep
	addStep := func(st kernel.EufStep) int {
		idx := len(steps)
		steps = append(steps, st)
		if st.LHS != st.RHS {
			adj[st.LHS] = append(adj[st.LHS], adjEdge{to: st.RHS, step: idx})
			adj[st.RHS] = append(adj[st.RHS], adjEdge{to: st.LHS, step: idx})
		}
		return idx
	}
	findPath := func(src, dst string) ([]int, bool) {
		if src == dst {
			return nil, true
		}
		type prevInfo struct {
			node string
			step int
		}
		prev := map[string]prevInfo{src: {}}
		q := []string{src}
		for len(q) > 0 {
			cur := q[0]
			q = q[1:]
			for _, ed := range adj[cur] {
				if _, seen := prev[ed.to]; seen {
					continue
				}
				prev[ed.to] = prevInfo{node: cur, step: ed.step}
				if ed.to == dst {
					var path []int
					for n := dst; n != src; {
						pi := prev[n]
						path = append(path, pi.step)
						n = pi.node
					}
					for i, j := 0, len(path)-1; i < j; i, j = i+1, j-1 {
						path[i], path[j] = path[j], path[i]
					}
					return path, true
				}
				q = append(q, ed.to)
			}
		}
		return nil, false
	}

	// 1. Emit premise steps for every asserted equality link.
	var pendingCong []smt.EUFStep
	for _, st := range cert.Steps {
		if st.Kind == "assert" {
			addStep(kernel.EufStep{
				Kind: "premise",
				LHS:  st.From,
				RHS:  st.To,
			})
		} else if st.Kind == "congruence" {
			pendingCong = append(pendingCong, st)
		}
	}

	// 2. Emit congruence steps once all argument equalities are connected in adj.
	for len(pendingCong) > 0 {
		progressed := false
		var next []smt.EUFStep
		for _, st := range pendingCong {
			fn := parseEufFuncName(st.From)
			if fn == "" || fn != parseEufFuncName(st.To) {
				return nil, false
			}
			paths := make([][]int, len(st.Pairs))
			ready := true
			for i, pr := range st.Pairs {
				p, ok := findPath(pr[0], pr[1])
				if !ok {
					ready = false
					break
				}
				paths[i] = p
			}
			if !ready {
				next = append(next, st)
				continue
			}
			for i, pr := range st.Pairs {
				if len(paths[i]) >= 2 {
					addStep(kernel.EufStep{
						Kind: "trans",
						LHS:  pr[0],
						RHS:  pr[1],
						From: paths[i],
					})
				}
			}
			addStep(kernel.EufStep{
				Kind: "cong",
				LHS:  st.From,
				RHS:  st.To,
				Func: fn,
			})
			progressed = true
		}
		if !progressed {
			return nil, false
		}
		pendingCong = next
	}

	// 3. Emit final transitivity step connecting cert.LHS == cert.RHS if multi-hop.
	if cert.LHS != "" && cert.RHS != "" && cert.LHS != cert.RHS {
		if path, ok := findPath(cert.LHS, cert.RHS); ok && len(path) >= 2 {
			addStep(kernel.EufStep{
				Kind: "trans",
				LHS:  cert.LHS,
				RHS:  cert.RHS,
				From: path,
			})
		}
	}

	return &kernel.EufProof{
		Premises: premises,
		Steps:    steps,
		ConclLit: -1,
	}, true
}

func convertSmtLemmasToKernel(lemmas []smt.TLemma, atoms []kernel.SmtAtom, numVars int, intVars []string) ([]kernel.TLemma, []kernel.SmtAtom, int, bool) {
	if len(lemmas) == 0 {
		return nil, atoms, numVars, true
	}
	outAtoms := append([]kernel.SmtAtom(nil), atoms...)
	curVars := numVars
	out := make([]kernel.TLemma, 0, len(lemmas))
	for _, lem := range lemmas {
		clauseSet := make(map[int32]bool, len(lem.Clause))
		for _, lit := range lem.Clause {
			clauseSet[lit] = true
		}
		vset := map[string]bool{}
		switch lem.Kind {
		case "farkas":
			collectVarsFromFarkas(lem.Farkas, vset)
			vars := sortedStrings(vset)
			fk, lits, ok := convertFarkasToKernel(lem.Farkas, vars, clauseSet)
			if !ok {
				return nil, nil, 0, false
			}
			out = append(out, kernel.TLemma{
				Theory:  "farkas",
				Clause:  lem.Clause,
				Vars:    vars,
				RowLits: lits,
				Farkas:  fk,
			})
		case "euf":
			ep, ok := convertEufCertToKernel(lem.EUF, lem.Clause)
			if !ok {
				return nil, nil, 0, false
			}
			out = append(out, kernel.TLemma{
				Theory: "euf",
				Clause: lem.Clause,
				Euf:    ep,
			})
		case "bv_blast":
			// smt.TLemma does not carry a bit-blast RUP payload; fall back cleanly.
			return nil, nil, 0, false
		case "bb_split":
			collectVarsFromBB(lem.BBSplit, vset)
			vars := sortedStrings(vset)
			bb, ok := convertBBNodeToKernel(lem.BBSplit, vars, clauseSet)
			if !ok {
				return nil, nil, 0, false
			}
			out = append(out, kernel.TLemma{
				Theory:  "bb_split",
				Clause:  lem.Clause,
				Vars:    vars,
				BBSplit: bb,
			})
		case "cg_cut":
			cgSrc := lem.CGCut
			if lem.BBSplit != nil && lem.BBSplit.Kind == "cg_cut" && lem.BBSplit.Cut != nil {
				collectVarsFromBB(lem.BBSplit, vset)
				vars := sortedStrings(vset)
				curClause := append(rup.Clause(nil), lem.Clause...)
				cur := lem.BBSplit
				for cur != nil && cur.Kind == "cg_cut" && cur.Cut != nil {
					stepCut := cur.Cut
					cutCoeffsRat := make(map[string]*big.Rat, len(stepCut.Coeffs))
					for k, cs := range stepCut.Coeffs {
						if r, ok := new(big.Rat).SetString(cs); ok {
							cutCoeffsRat[k] = r
						}
					}
					cutRHSRat, _ := new(big.Rat).SetString(stepCut.RHS)
					cutVar := curVars
					curVars++
					cutPos := rup.Lit(cutVar, false)
					cutNeg := rup.Lit(cutVar, true)
					outAtoms = append(outAtoms, kernel.SmtAtom{
						Var:  cutVar,
						Kind: "lia",
						Expr: formatSmtConstraint(smt.LinearConstraint{Coeffs: cutCoeffsRat, Op: smt.OpLE, RHS: cutRHSRat}),
					})
					cgClause := append(rup.Clause(nil), curClause...)
					cgClause = append(cgClause, cutPos)
					cgClauseSet := make(map[int32]bool, len(cgClause))
					for _, lit := range cgClause {
						cgClauseSet[lit] = true
					}
					cg, ok := convertCGCutToKernel(stepCut, vars, intVars, cgClauseSet)
					if !ok {
						return nil, nil, 0, false
					}
					out = append(out, kernel.TLemma{
						Theory: "cg_cut",
						Clause: cgClause,
						Vars:   vars,
						CGCut:  cg,
					})
					curClause = append(curClause, cutNeg)
					cur = cur.Left
				}
				if cur != nil && cur.Kind == "farkas" && cur.Farkas != nil {
					fClauseSet := make(map[int32]bool, len(curClause))
					for _, lit := range curClause {
						fClauseSet[lit] = true
					}
					fk, lits, ok := convertFarkasToKernel(cur.Farkas, vars, fClauseSet)
					if !ok {
						return nil, nil, 0, false
					}
					matchSyntheticRowLits(cur.Farkas, lits, fClauseSet, outAtoms)
					out = append(out, kernel.TLemma{
						Theory:  "farkas",
						Clause:  curClause,
						Vars:    vars,
						RowLits: lits,
						Farkas:  fk,
					})
				} else if cur != nil && cur.Kind == "split" {
					fClauseSet := make(map[int32]bool, len(curClause))
					for _, lit := range curClause {
						fClauseSet[lit] = true
					}
					bb, ok := convertBBNodeToKernelWithAtoms(cur, vars, fClauseSet, outAtoms)
					if !ok {
						return nil, nil, 0, false
					}
					out = append(out, kernel.TLemma{
						Theory:  "bb_split",
						Clause:  curClause,
						Vars:    vars,
						BBSplit: bb,
					})
				}
				continue
			}
			if cgSrc != nil {
				for _, row := range cgSrc.Rows {
					for k := range row.Coeffs {
						vset[k] = true
					}
				}
				for k := range cgSrc.Coeffs {
					vset[k] = true
				}
			}
			vars := sortedStrings(vset)
			cg, ok := convertCGCutToKernel(cgSrc, vars, intVars, clauseSet)
			if !ok {
				return nil, nil, 0, false
			}
			out = append(out, kernel.TLemma{
				Theory: "cg_cut",
				Clause: lem.Clause,
				Vars:   vars,
				CGCut:  cg,
			})
		default:
			return nil, nil, 0, false
		}
	}
	return out, outAtoms, curVars, true
}
