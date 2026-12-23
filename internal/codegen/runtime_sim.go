package codegen

const runtimeSimSource = `
// ---- Standalone Symplectic / ODE Integrator Runtime (Euler, RK4, Verlet, Yoshida-4) ----

type noeSimRec struct {
	status          noeStatus
	method          string
	steps           int64
	h0              float64
	h_end           float64
	max_dh          float64
	end_dh          float64
	rel_drift       float64
	drift_slope     float64
	max_dp          float64
	max_dl          float64
	liouville_err   float64
	symplectic_err  float64
	drift_violation bool
	final_state     *noeMapVal[string, float64]
	cert            noeCert
}

func noeSymEvalF64(s *noeSym, env map[string]float64) float64 {
	switch s.kind {
	case noeSymNum:
		f, _ := s.num.Float64()
		return f
	case noeSymVarK:
		return env[s.name]
	case noeSymNegK:
		return -noeSymEvalF64(s.l, env)
	case noeSymAddK:
		return noeSymEvalF64(s.l, env) + noeSymEvalF64(s.r, env)
	case noeSymSubK:
		return noeSymEvalF64(s.l, env) - noeSymEvalF64(s.r, env)
	case noeSymMulK:
		return noeSymEvalF64(s.l, env) * noeSymEvalF64(s.r, env)
	case noeSymDivK:
		return noeSymEvalF64(s.l, env) / noeSymEvalF64(s.r, env)
	case noeSymPowK:
		return math.Pow(noeSymEvalF64(s.l, env), float64(s.exp))
	case noeSymSqrtK:
		return math.Sqrt(noeSymEvalF64(s.l, env))
	}
	return 0
}

func noeMapToF64[V any](m *noeMapVal[string, V]) *noeMapVal[string, float64] {
	out := noeNewMap[string, float64]()
	for _, e := range m.entries {
		var f float64
		switch x := any(e.v).(type) {
		case float64:
			f = x
		case int64:
			f = float64(x)
		case *noebig.Rat:
			f, _ = x.Float64()
		case *noebig.Int:
			f, _ = new(noebig.Float).SetInt(x).Float64()
		default:
			noeFail("E_TYPE_MISMATCH", "simulate state/params values must be numeric")
		}
		out.Set(e.k, f)
	}
	return out
}

func noeSimulate(H *noeSym, method string, stateMap, paramsMap *noeMapVal[string, float64], dt float64, steps int64, tol float64) noeSimRec {
	// Pair canonical (q, p) coordinates from stateMap
	var qNames, pNames []string
	hasKey := func(k string) bool { _, ok := stateMap.idx[k]; return ok }
	for _, e := range stateMap.entries {
		k := e.k
		if strings.HasPrefix(k, "p") && len(k) > 1 {
			continue
		}
		if hasKey("p" + k) {
			qNames = append(qNames, k)
			pNames = append(pNames, "p"+k)
		} else if hasKey("p_" + k) {
			qNames = append(qNames, k)
			pNames = append(pNames, "p_"+k)
		}
	}
	n := len(qNames)
	if n == 0 {
		noeFail("E_RUNTIME_DOMAIN", "simulate: no canonical (q, p) pairs found in state")
	}
	// Substitute constant parameters into H
	paramSub := map[string]*noeSym{}
	for _, e := range paramsMap.entries {
		r := new(noebig.Rat).SetFloat64(e.v)
		if r != nil {
			paramSub[e.k] = noeSymR(r)
		}
	}
	Hs := noeSymSubst(H, paramSub)
	dqExpr := make([]*noeSym, n)
	dpExpr := make([]*noeSym, n)
	for i := 0; i < n; i++ {
		dqExpr[i] = noeSymDiff(Hs, pNames[i])
		dpExpr[i] = noeSymNeg(noeSymDiff(Hs, qNames[i]))
	}
	env := make(map[string]float64, 2*n+len(paramsMap.entries))
	for _, e := range paramsMap.entries {
		env[e.k] = e.v
	}
	setEnv := func(q, p []float64) {
		for i := 0; i < n; i++ {
			env[qNames[i]] = q[i]
			env[pNames[i]] = p[i]
		}
	}
	evalH := func(q, p []float64) float64 {
		setEnv(q, p)
		return noeSymEvalF64(Hs, env)
	}
	evalDQ := func(q, p, out []float64) {
		setEnv(q, p)
		for i := 0; i < n; i++ {
			out[i] = noeSymEvalF64(dqExpr[i], env)
		}
	}
	evalDP := func(q, p, out []float64) {
		setEnv(q, p)
		for i := 0; i < n; i++ {
			out[i] = noeSymEvalF64(dpExpr[i], env)
		}
	}
	evalL := func(q, p []float64) float64 {
		if n >= 2 {
			return q[0]*p[1] - q[1]*p[0]
		}
		return 0
	}

	c2 := math.Cbrt(2.0)
	yW1 := 1.0 / (2.0 - c2)
	yW0 := -c2 / (2.0 - c2)
	yC := [4]float64{yW1 / 2.0, (yW0 + yW1) / 2.0, (yW0 + yW1) / 2.0, yW1 / 2.0}
	yD := [3]float64{yW1, yW0, yW1}

	stepOne := func(q, p []float64, h float64) {
		dq1 := make([]float64, n)
		dp1 := make([]float64, n)
		switch method {
		case "euler":
			evalDQ(q, p, dq1)
			evalDP(q, p, dp1)
			for i := 0; i < n; i++ {
				q[i] += h * dq1[i]
				p[i] += h * dp1[i]
			}
		case "rk4":
			qt := make([]float64, n)
			pt := make([]float64, n)
			dq2, dp2 := make([]float64, n), make([]float64, n)
			dq3, dp3 := make([]float64, n), make([]float64, n)
			dq4, dp4 := make([]float64, n), make([]float64, n)
			evalDQ(q, p, dq1)
			evalDP(q, p, dp1)
			for i := 0; i < n; i++ {
				qt[i] = q[i] + 0.5*h*dq1[i]
				pt[i] = p[i] + 0.5*h*dp1[i]
			}
			evalDQ(qt, pt, dq2)
			evalDP(qt, pt, dp2)
			for i := 0; i < n; i++ {
				qt[i] = q[i] + 0.5*h*dq2[i]
				pt[i] = p[i] + 0.5*h*dp2[i]
			}
			evalDQ(qt, pt, dq3)
			evalDP(qt, pt, dp3)
			for i := 0; i < n; i++ {
				qt[i] = q[i] + h*dq3[i]
				pt[i] = p[i] + h*dp3[i]
			}
			evalDQ(qt, pt, dq4)
			evalDP(qt, pt, dp4)
			for i := 0; i < n; i++ {
				q[i] += (h / 6.0) * (dq1[i] + 2*dq2[i] + 2*dq3[i] + dq4[i])
				p[i] += (h / 6.0) * (dp1[i] + 2*dp2[i] + 2*dp3[i] + dp4[i])
			}
		case "verlet":
			evalDP(q, p, dp1)
			for i := 0; i < n; i++ {
				p[i] += 0.5 * h * dp1[i]
			}
			evalDQ(q, p, dq1)
			for i := 0; i < n; i++ {
				q[i] += h * dq1[i]
			}
			evalDP(q, p, dp1)
			for i := 0; i < n; i++ {
				p[i] += 0.5 * h * dp1[i]
			}
		case "yoshida4":
			for k := 0; k < 3; k++ {
				evalDQ(q, p, dq1)
				for i := 0; i < n; i++ {
					q[i] += yC[k] * h * dq1[i]
				}
				evalDP(q, p, dp1)
				for i := 0; i < n; i++ {
					p[i] += yD[k] * h * dp1[i]
				}
			}
			evalDQ(q, p, dq1)
			for i := 0; i < n; i++ {
				q[i] += yC[3] * h * dq1[i]
			}
		default:
			noeFail("E_RUNTIME_DOMAIN", "unknown simulate method: "+method)
		}
	}

	q := make([]float64, n)
	p := make([]float64, n)
	for i := 0; i < n; i++ {
		q[i] = stateMap.Get(qNames[i])
		p[i] = stateMap.Get(pNames[i])
	}
	h0 := evalH(q, p)
	l0 := evalL(q, p)
	maxDH := 0.0
	maxDL := 0.0
	// Track linear regression of |H(t)-H0| over sampled points for drift_slope
	stride := steps / 1000
	if stride < 1 {
		stride = 1
	}
	var sumT, sumE, sumTT, sumTE float64
	var cnt float64
	for st := int64(1); st <= steps; st++ {
		stepOne(q, p, dt)
		if st%stride == 0 || st == steps {
			hi := evalH(q, p)
			dh := math.Abs(hi - h0)
			if dh > maxDH {
				maxDH = dh
			}
			dl := math.Abs(evalL(q, p) - l0)
			if dl > maxDL {
				maxDL = dl
			}
			t := float64(st) * dt
			sumT += t
			sumE += dh
			sumTT += t * t
			sumTE += t * dh
			cnt += 1.0
		}
	}
	hEnd := evalH(q, p)
	endDH := math.Abs(hEnd - h0)
	if endDH > maxDH {
		maxDH = endDH
	}
	denom := math.Abs(h0)
	if denom < 1.0 {
		denom = 1.0
	}
	relDrift := maxDH / denom
	driftSlope := 0.0
	if cnt > 1 {
		d := cnt*sumTT - sumT*sumT
		if math.Abs(d) > 1e-30 {
			driftSlope = (cnt*sumTE - sumT*sumE) / d
		}
	}
	// Estimate single-step Liouville volume preservation error |det(J) - 1|
	dim := 2 * n
	eps := 1e-6
	J := make([][]float64, dim)
	for i := 0; i < dim; i++ {
		J[i] = make([]float64, dim)
	}
	q0 := make([]float64, n)
	p0 := make([]float64, n)
	for i := 0; i < n; i++ {
		q0[i] = stateMap.Get(qNames[i])
		p0[i] = stateMap.Get(pNames[i])
	}
	for col := 0; col < dim; col++ {
		qp, pp := append([]float64(nil), q0...), append([]float64(nil), p0...)
		qm, pm := append([]float64(nil), q0...), append([]float64(nil), p0...)
		if col < n {
			qp[col] += eps
			qm[col] -= eps
		} else {
			pp[col-n] += eps
			pm[col-n] -= eps
		}
		stepOne(qp, pp, dt)
		stepOne(qm, pm, dt)
		for row := 0; row < n; row++ {
			J[row][col] = (qp[row] - qm[row]) / (2 * eps)
			J[n+row][col] = (pp[row] - pm[row]) / (2 * eps)
		}
	}
	det := 1.0
	for col := 0; col < dim; col++ {
		piv := col
		for r := col + 1; r < dim; r++ {
			if math.Abs(J[r][col]) > math.Abs(J[piv][col]) {
				piv = r
			}
		}
		if piv != col {
			J[col], J[piv] = J[piv], J[col]
			det = -det
		}
		det *= J[col][col]
		if math.Abs(J[col][col]) < 1e-30 {
			det = 0
			break
		}
		for r := col + 1; r < dim; r++ {
			f := J[r][col] / J[col][col]
			for c := col; c < dim; c++ {
				J[r][c] -= f * J[col][c]
			}
		}
	}
	liouvilleErr := math.Abs(det - 1.0)
	viol := maxDH > tol
	st := noeStatus("CHECKED")
	if viol {
		st = noeStatus("UNKNOWN")
	}
	finalMap := noeNewMap[string, float64]()
	for i := 0; i < n; i++ {
		finalMap.Set(qNames[i], q[i])
		finalMap.Set(pNames[i], p[i])
	}
	return noeSimRec{
		status:          st,
		method:          method,
		steps:           steps,
		h0:              h0,
		h_end:           hEnd,
		max_dh:          maxDH,
		end_dh:          endDH,
		rel_drift:       relDrift,
		drift_slope:     driftSlope,
		max_dl:          maxDL,
		liouville_err:   liouvilleErr,
		drift_violation: viol,
		final_state:     finalMap,
		cert:            noeCert{kind: "sim_monitor", verify: func() bool { return !viol }},
	}
}
`
