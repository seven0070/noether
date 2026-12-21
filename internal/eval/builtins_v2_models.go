package eval

import (
	"fmt"
	"math"
	"math/big"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/ode"
	"noether/internal/quantum"
	"noether/internal/sym"
	"noether/internal/value"
)

const (
	qubitClaim = "Mathematical qubit model. This can represent a qubit state. It is not a physical qubit and not a hardware measurement."
	bioClaim   = "Mathematical bioelectric model. This can represent a membrane voltage. It is not a measurement of a living cell."
	qubitTol   = quantum.DefaultFloatTol
)

func (e *Evaluator) installModelBuiltins(reg func(string, value.BuiltinFunc)) {
	reg("qubit_model", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("qubit_model", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		return e.qubitFromAmplitudes(ctx.Span, args[0], args[1])
	})
	reg("qubit_apply", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("qubit_apply", args, 2, ctx.Span); err != nil {
			return nil, err
		}
		ket0, ket1, err := qubitKet(args[0], ctx.Span)
		if err != nil {
			return nil, err
		}
		a, b, err := applyQubitGate(ket0, ket1, args[1], ctx.Span)
		if err != nil {
			return nil, err
		}
		return e.qubitFromAmplitudes(ctx.Span, a, b)
	})
	reg("bioelectric_model", func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
		if err := requireArity("bioelectric_model", args, 1, ctx.Span); err != nil {
			return nil, err
		}
		spec, err := asSpecMap(args[0], ctx.Span, "bioelectric_model")
		if err != nil {
			return nil, err
		}
		return e.runBioelectric(ctx.Span, spec)
	})
}

func qubitKet(v value.Value, span diag.Span) (value.Value, value.Value, error) {
	rec, ok := v.(*value.RecordVal)
	if !ok {
		return nil, nil, runtimeErr("E_TYPE_MISMATCH", span, "qubit_apply() expects a qubit_model record")
	}
	kind, ok := rec.Get("kind")
	if !ok || value.FormatDisplay(kind) != "mathematical-qubit" {
		return nil, nil, runtimeErr("E_RUNTIME_DOMAIN", span, "qubit_apply() expects kind mathematical-qubit")
	}
	ketVal, ok := rec.Get("ket")
	if !ok {
		return nil, nil, runtimeErr("E_RUNTIME_DOMAIN", span, "qubit_apply() record is missing ket")
	}
	ket, ok := ketVal.(value.ListVal)
	if !ok || len(ket.Items) != 2 {
		return nil, nil, runtimeErr("E_RUNTIME_DOMAIN", span, "qubit_apply() ket must be a length-2 list")
	}
	return ket.Items[0], ket.Items[1], nil
}

func applyQubitGate(a, b, gate value.Value, span diag.Span) (value.Value, value.Value, error) {
	ca, err := asComplex(a, span, "qubit_apply")
	if err != nil {
		return nil, nil, err
	}
	cb, err := asComplex(b, span, "qubit_apply")
	if err != nil {
		return nil, nil, err
	}
	if ca.Mode != cb.Mode {
		return nil, nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "qubit_apply() cannot mix complex modes in the ket")
	}
	rows, ok := gate.(value.ListVal)
	if !ok || len(rows.Items) != 2 {
		return nil, nil, runtimeErr("E_TYPE_MISMATCH", span, "qubit_apply() expects a 2x2 complex matrix")
	}
	g := make([][]value.ComplexVal, 2)
	for i := 0; i < 2; i++ {
		row, ok := rows.Items[i].(value.ListVal)
		if !ok || len(row.Items) != 2 {
			return nil, nil, runtimeErr("E_TYPE_MISMATCH", span, "qubit_apply() expects a 2x2 complex matrix")
		}
		g[i] = make([]value.ComplexVal, 2)
		for j := 0; j < 2; j++ {
			c, err := asComplex(row.Items[j], span, "qubit_apply")
			if err != nil {
				return nil, nil, err
			}
			if c.Mode != ca.Mode {
				return nil, nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "qubit_apply() cannot mix complex modes")
			}
			g[i][j] = c
		}
	}
	switch ca.Mode {
	case value.ComplexModeRat:
		out0 := g[0][0].Rat.Mul(ca.Rat).Add(g[0][1].Rat.Mul(cb.Rat))
		out1 := g[1][0].Rat.Mul(ca.Rat).Add(g[1][1].Rat.Mul(cb.Rat))
		return value.ComplexRat(out0), value.ComplexRat(out1), nil
	case value.ComplexModeIV:
		out0 := g[0][0].IV.Mul(ca.IV).Add(g[0][1].IV.Mul(cb.IV))
		out1 := g[1][0].IV.Mul(ca.IV).Add(g[1][1].IV.Mul(cb.IV))
		return value.ComplexIV(out0), value.ComplexIV(out1), nil
	default:
		out0 := g[0][0].Flt.Mul(ca.Flt).Add(g[0][1].Flt.Mul(cb.Flt))
		out1 := g[1][0].Flt.Mul(ca.Flt).Add(g[1][1].Flt.Mul(cb.Flt))
		return value.ComplexFloat(out0), value.ComplexFloat(out1), nil
	}
}

func (e *Evaluator) qubitFromAmplitudes(span diag.Span, aVal, bVal value.Value) (value.Value, error) {
	a, err := asComplex(aVal, span, "qubit_model")
	if err != nil {
		return nil, err
	}
	b, err := asComplex(bVal, span, "qubit_model")
	if err != nil {
		return nil, err
	}
	if a.Mode != b.Mode {
		return nil, runtimeErr("E_PROMO_UNCERTIFIED", span, "qubit_model() cannot mix complex modes")
	}
	ket := value.List([]value.Value{aVal, bVal})
	switch a.Mode {
	case value.ComplexModeRat:
		return e.qubitRat(span, ket, a.Rat, b.Rat)
	case value.ComplexModeIV:
		return e.qubitIV(span, ket, a.IV, b.IV)
	default:
		return e.qubitFloat(span, ket, a.Flt, b.Flt)
	}
}

func (e *Evaluator) qubitRat(span diag.Span, ket value.Value, a, b *num.ComplexRat) (value.Value, error) {
	p0 := a.Abs2()
	p1 := b.Abs2()
	norm := p0.Add(p1)
	lhs := fmt.Sprintf("%s*%s + %s*%s + %s*%s + %s*%s",
		parenRat(a.Re), parenRat(a.Re), parenRat(a.Im), parenRat(a.Im),
		parenRat(b.Re), parenRat(b.Re), parenRat(b.Im), parenRat(b.Im))
	status := kernel.StatusProved
	normalized := norm.Cmp(num.NewRat(1, 1)) == 0
	if !normalized {
		status = kernel.StatusRefuted
	}
	cert, err := e.emitCheckedObligation(span, status, kernel.RulePolyEq, lhs+" == 1", kernel.PolyEqEvidence{LHS: lhs, RHS: "1"})
	if err != nil {
		status = kernel.StatusUnknown
		normalized = false
	}
	return qubitRecord(ket, value.Rat(p0), value.Rat(p1), value.Rat(norm), normalized, status, cert), nil
}

func (e *Evaluator) qubitIV(span diag.Span, ket value.Value, a, b *num.ComplexIV) (value.Value, error) {
	p0 := a.Abs2()
	p1 := b.Abs2()
	norm := p0.Add(p1)
	prec := a.Re.Prec
	if b.Re.Prec > prec {
		prec = b.Re.Prec
	}
	if prec < 128 {
		prec = 128
	}
	vars := []string{"ar", "ai", "br", "bi"}
	box := kernel.IntervalBox{Bounds: map[string][2]string{
		"ar": ivToRatPair(a.Re),
		"ai": ivToRatPair(a.Im),
		"br": ivToRatPair(b.Re),
		"bi": ivToRatPair(b.Im),
	}}
	normExpr := "ar*ar + ai*ai + br*br + bi*bi"
	tol := "1/1000000000000"
	loExpr := normExpr + " - (1 - " + tol + ")"
	hiExpr := "(1 + " + tol + ") - (" + normExpr + ")"
	one := num.NewRat(1, 1)
	tolRat := num.NewRat(1, 1_000_000_000_000)
	loBound := one.Sub(tolRat)
	hiBound := one.Add(tolRat)
	status := kernel.StatusUnknown
	normalized := false
	var cert value.Value
	loPair := ivToRatPair(norm)
	normLo, _ := new(big.Rat).SetString(loPair[0])
	normHi, _ := new(big.Rat).SetString(loPair[1])
	outside := normHi.Cmp(loBound.ToBigRat()) < 0 || normLo.Cmp(hiBound.ToBigRat()) > 0
	if outside {
		status = kernel.StatusRefuted
		witness := map[string]string{
			"ar": midRat(box.Bounds["ar"]),
			"ai": midRat(box.Bounds["ai"]),
			"br": midRat(box.Bounds["br"]),
			"bi": midRat(box.Bounds["bi"]),
		}
		opExpr := loExpr
		if normLo.Cmp(hiBound.ToBigRat()) > 0 {
			opExpr = hiExpr
		}
		obl, err := e.verifiedObligation(span, status, kernel.RuleIntervalBound, opExpr+" >= 0", kernel.IntervalBoundEvidence{
			Expr: opExpr, Vars: vars, Boxes: []kernel.IntervalBox{box}, Op: ">=", Witness: witness, Prec: prec,
		})
		if err != nil {
			status = kernel.StatusUnknown
			cert = value.CertObl(&kernel.Obligation{ID: "qubit-iv", Status: kernel.StatusUnknown, Rule: kernel.RuleRuntimeCheck, Goal: "qubit norm"})
		} else {
			cert = value.CertDoc(kernel.FinalizeCertV2("", []kernel.Obligation{obl}))
		}
	} else {
		loObl, loErr := e.verifiedObligation(span, kernel.StatusCertified, kernel.RuleIntervalBound, loExpr+" >= 0", kernel.IntervalBoundEvidence{
			Expr: loExpr, Vars: vars, Boxes: []kernel.IntervalBox{box}, Op: ">=", Prec: prec,
		})
		hiObl, hiErr := e.verifiedObligation(span, kernel.StatusCertified, kernel.RuleIntervalBound, hiExpr+" >= 0", kernel.IntervalBoundEvidence{
			Expr: hiExpr, Vars: vars, Boxes: []kernel.IntervalBox{box}, Op: ">=", Prec: prec,
		})
		if loErr == nil && hiErr == nil {
			status = kernel.StatusCertified
			normalized = true
			cert = value.CertDoc(kernel.FinalizeCertV2("", []kernel.Obligation{loObl, hiObl}))
		} else {
			status = kernel.StatusUnknown
			cert = value.CertObl(&kernel.Obligation{ID: "qubit-iv", Status: kernel.StatusUnknown, Rule: kernel.RuleRuntimeCheck, Goal: "qubit norm enclosure is inconclusive"})
		}
	}
	return qubitRecord(ket, value.Interval(p0), value.Interval(p1), value.Interval(norm), normalized, status, cert), nil
}

func (e *Evaluator) qubitFloat(span diag.Span, ket value.Value, a, b num.ComplexFloat) (value.Value, error) {
	p0 := a.Abs2()
	p1 := b.Abs2()
	norm := p0 + p1
	ok := math.Abs(norm-1) <= qubitTol && !math.IsNaN(norm) && !math.IsInf(norm, 0)
	status := kernel.StatusChecked
	if !ok {
		status = kernel.StatusRefuted
	}
	cert, err := e.emitCheckedObligation(span, status, kernel.RuleRuntimeCheck, "mathematical qubit norm within float tolerance", kernel.RuntimeCheckEvidence{
		Contract: "abs(|alpha|^2 + |beta|^2 - 1) <= 1e-12",
		Passed:   ok,
	})
	if err != nil {
		status = kernel.StatusUnknown
		ok = false
	}
	return qubitRecord(ket, value.Float(p0), value.Float(p1), value.Float(norm), ok, status, cert), nil
}

func qubitRecord(ket, p0, p1, norm value.Value, normalized bool, status kernel.Status, cert value.Value) value.Value {
	return value.NewRecordVal("", map[string]value.Value{
		"kind":            value.String("mathematical-qubit"),
		"actual_hardware": value.Bool(false),
		"claim":           value.String(qubitClaim),
		"ket":             ket,
		"p0":              p0,
		"p1":              p1,
		"norm2":           norm,
		"normalized":      value.Bool(normalized),
		"status":          value.Status(status),
		"cert":            cert,
	}, []string{"kind", "actual_hardware", "claim", "ket", "p0", "p1", "norm2", "normalized", "status", "cert"})
}

func (e *Evaluator) runBioelectric(span diag.Span, spec map[string]value.Value) (value.Value, error) {
	model := "leak"
	if mv, ok := spec["model"]; ok {
		model = value.FormatDisplay(mv)
	}
	if model != "leak" && model != "gap" {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "bioelectric_model() model must be \"leak\" or \"gap\"")
	}
	eRest, err := specRat(spec, "e_rest", span, "bioelectric_model")
	if err != nil {
		return nil, err
	}
	tau, err := specRat(spec, "tau", span, "bioelectric_model")
	if err != nil {
		return nil, err
	}
	if tau.Sign() <= 0 {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "bioelectric_model() tau must be positive")
	}
	dt, err := specRat(spec, "dt", span, "bioelectric_model")
	if err != nil {
		return nil, err
	}
	if dt.Sign() <= 0 {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "bioelectric_model() dt must be positive")
	}
	steps := int64(1)
	if sv, ok := spec["steps"]; ok {
		steps, err = asInt64(sv, span, "bioelectric_model")
		if err != nil {
			return nil, err
		}
	}
	if steps < 1 || steps > 4096 {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "bioelectric_model() steps must be in 1..4096")
	}
	prec := uint(128)
	drive := num.NewRat(0, 1)
	if dv, ok := spec["drive"]; ok {
		drive, err = exactRat(dv, span, "bioelectric_model", "drive")
		if err != nil {
			return nil, err
		}
	}
	invTau, err := num.NewRat(1, 1).Quo(tau)
	if err != nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
	}
	var vars []string
	var rhsStr []string
	var y0 []*num.Interval
	switch model {
	case "leak":
		v0, err := specRat(spec, "v0", span, "bioelectric_model")
		if err != nil {
			return nil, err
		}
		vars = []string{"V"}
		rhsStr = []string{fmt.Sprintf("(-%s)*(V - %s) + %s", parenRat(invTau), parenRat(eRest), parenRat(drive))}
		y0 = []*num.Interval{num.NewIntervalFromRat(v0, prec)}
	default:
		v1, err := specRat(spec, "v1", span, "bioelectric_model")
		if err != nil {
			return nil, err
		}
		v2, err := specRat(spec, "v2", span, "bioelectric_model")
		if err != nil {
			return nil, err
		}
		g, err := specRat(spec, "g_gap", span, "bioelectric_model")
		if err != nil {
			return nil, err
		}
		if g.Sign() < 0 {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "bioelectric_model() g_gap must be >= 0")
		}
		vars = []string{"V1", "V2"}
		rhsStr = []string{
			fmt.Sprintf("(-%s)*(V1 - %s) + %s*(V2 - V1)", parenRat(invTau), parenRat(eRest), parenRat(g)),
			fmt.Sprintf("(-%s)*(V2 - %s) + %s*(V1 - V2)", parenRat(invTau), parenRat(eRest), parenRat(g)),
		}
		y0 = []*num.Interval{num.NewIntervalFromRat(v1, prec), num.NewIntervalFromRat(v2, prec)}
	}
	rhs := make([]sym.Expr, len(rhsStr))
	for i, s := range rhsStr {
		ex, err := sym.ParseExpr(s)
		if err != nil {
			return nil, runtimeErr("E_RUNTIME_DOMAIN", span, "bioelectric_model() rhs: "+err.Error())
		}
		rhs[i] = ex
	}
	cfg := ode.Config{
		RHS:      rhs,
		Vars:     vars,
		TimeVar:  "t",
		T0:       num.NewIntervalFromInt(num.NewInt(0), prec),
		Y0:       y0,
		StepSize: dt,
		Steps:    int(steps),
		Order:    6,
		Prec:     prec,
	}
	res, err := ode.Enclose(cfg)
	if err != nil {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, err.Error())
	}
	last := res.Steps[len(res.Steps)-1]
	vEnd := make([]value.Value, len(last.YOut))
	for i, iv := range last.YOut {
		vEnd[i] = value.Interval(iv)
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
			T0: ivToRatPair(st.T0), T1: ivToRatPair(st.T1),
			YIn: yin, YHull: yhull, YOut: yout, Order: st.Order,
		}
	}
	status := kernel.StatusCertified
	ev := kernel.OdeEnclosureEvidence{TVar: "t", Vars: vars, RHS: rhsStr, Steps: evSteps, Prec: prec}
	obl, oerr := kernel.NewObligation(e.nextID("bioelectric"), span, status, kernel.RuleOdeEnclosure, "certified bioelectric membrane enclosure", ev)
	var cert value.Value
	if oerr != nil || kernel.VerifyObligation(&obl) != nil {
		status = kernel.StatusUnknown
		if oerr != nil {
			obl = kernel.Obligation{ID: "bioelectric", Status: kernel.StatusUnknown, Rule: kernel.RuleRuntimeCheck, Goal: "bioelectric enclosure"}
		} else {
			obl.Status = kernel.StatusUnknown
			obl.Rule = kernel.RuleRuntimeCheck
		}
		cert = value.CertObl(&obl)
	} else {
		e.recordObligation(obl)
		_, cert = makeV2CertVal(obl)
	}
	return value.NewRecordVal("", map[string]value.Value{
		"kind":        value.String("mathematical-bioelectric"),
		"actual_cell": value.Bool(false),
		"claim":       value.String(bioClaim),
		"model":       value.String(model),
		"status":      value.Status(status),
		"verified":    value.Bool(res.Verified && status == kernel.StatusCertified),
		"steps":       value.Int64(int64(len(res.Steps))),
		"t_end":       value.Interval(last.T1),
		"v_end":       value.List(vEnd),
		"cert":        cert,
	}, []string{"kind", "actual_cell", "claim", "model", "status", "verified", "steps", "t_end", "v_end", "cert"}), nil
}

func (e *Evaluator) emitCheckedObligation(span diag.Span, status kernel.Status, rule kernel.Rule, goal string, ev any) (value.Value, error) {
	obl, err := e.verifiedObligation(span, status, rule, goal, ev)
	if err != nil {
		return value.CertObl(&kernel.Obligation{ID: "model", Status: kernel.StatusUnknown, Rule: kernel.RuleRuntimeCheck, Goal: goal}), err
	}
	return value.CertDoc(kernel.FinalizeCertV2("", []kernel.Obligation{obl})), nil
}

func (e *Evaluator) verifiedObligation(span diag.Span, status kernel.Status, rule kernel.Rule, goal string, ev any) (kernel.Obligation, error) {
	obl, err := kernel.NewObligation(e.nextID("model"), span, status, rule, goal, ev)
	if err != nil {
		return kernel.Obligation{}, err
	}
	if err := kernel.VerifyObligation(&obl); err != nil {
		return kernel.Obligation{}, err
	}
	e.recordObligation(obl)
	return obl, nil
}

func specRat(spec map[string]value.Value, key string, span diag.Span, fn string) (*num.Rat, error) {
	v, ok := spec[key]
	if !ok {
		return nil, runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("%s() requires %s: Int|Rat", fn, key))
	}
	return exactRat(v, span, fn, key)
}

func exactRat(v value.Value, span diag.Span, fn, key string) (*num.Rat, error) {
	r, ok := toExactRat(v)
	if !ok {
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("%s() %s must be exact Int or Rat", fn, key))
	}
	return r, nil
}

func parenRat(r *num.Rat) string {
	return "(" + ratStr(r) + ")"
}

func midRat(pair [2]string) string {
	lo, ok1 := new(big.Rat).SetString(pair[0])
	hi, ok2 := new(big.Rat).SetString(pair[1])
	if !ok1 || !ok2 {
		return pair[0]
	}
	mid := new(big.Rat).Add(lo, hi)
	mid.Quo(mid, big.NewRat(2, 1))
	return mid.RatString()
}
