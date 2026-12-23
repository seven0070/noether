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

type noeSimSystem struct {
	H     func(q, p []float64) float64
	Vel   func(p []float64) []float64
	Force func(q []float64) []float64
	GradQ func(q, p []float64) []float64
	GradP func(q, p []float64) []float64
}

// Exact Yoshida 4th-order triple-jump coefficients (identical expressions to internal/sim).
var (
	noeYoshidaW1 = 1.0 / (2.0 - math.Cbrt(2.0))
	noeYoshidaW0 = 1.0 - 2.0*noeYoshidaW1
	noeYoshidaC1 = noeYoshidaW1 * 0.5
	noeYoshidaC2 = (noeYoshidaW0 + noeYoshidaW1) * 0.5
	noeYoshidaC3 = noeYoshidaC2
	noeYoshidaC4 = noeYoshidaC1
	noeYoshidaD1 = noeYoshidaW1
	noeYoshidaD2 = noeYoshidaW0
	noeYoshidaD3 = noeYoshidaW1
)

type noeSimStepper struct {
	sys    noeSimSystem
	method string
	dt     float64
	dof    int
	hasSep bool
	k1q, k1p, k2q, k2p, k3q, k3p, k4q, k4p, tq, tp []float64
}

func noeSimNewStepper(sys noeSimSystem, method string, dt float64, dof int, hasSep bool) *noeSimStepper {
	s := &noeSimStepper{sys: sys, method: method, dt: dt, dof: dof, hasSep: hasSep}
	if method == "rk4" {
		s.k1q, s.k1p = make([]float64, dof), make([]float64, dof)
		s.k2q, s.k2p = make([]float64, dof), make([]float64, dof)
		s.k3q, s.k3p = make([]float64, dof), make([]float64, dof)
		s.k4q, s.k4p = make([]float64, dof), make([]float64, dof)
		s.tq, s.tp = make([]float64, dof), make([]float64, dof)
	}
	return s
}

func (s *noeSimStepper) qdot(q, p []float64) []float64 {
	if s.hasSep {
		return s.sys.Vel(p)
	}
	return s.sys.GradP(q, p)
}

func (s *noeSimStepper) pdot(q, p []float64) []float64 {
	if s.hasSep {
		return s.sys.Force(q)
	}
	gq := s.sys.GradQ(q, p)
	out := make([]float64, len(gq))
	for i, v := range gq {
		out[i] = -v
	}
	return out
}

func (s *noeSimStepper) step(q, p []float64) {
	dt := s.dt
	n := s.dof
	switch s.method {
	case "euler":
		dq := s.qdot(q, p)
		dp := s.pdot(q, p)
		for i := 0; i < n; i++ {
			q[i] += dt * dq[i]
			p[i] += dt * dp[i]
		}
	case "rk4":
		dq1 := s.qdot(q, p)
		dp1 := s.pdot(q, p)
		copy(s.k1q, dq1)
		copy(s.k1p, dp1)
		halfDT := 0.5 * dt
		for i := 0; i < n; i++ {
			s.tq[i] = q[i] + halfDT*s.k1q[i]
			s.tp[i] = p[i] + halfDT*s.k1p[i]
		}
		dq2 := s.qdot(s.tq, s.tp)
		dp2 := s.pdot(s.tq, s.tp)
		copy(s.k2q, dq2)
		copy(s.k2p, dp2)
		for i := 0; i < n; i++ {
			s.tq[i] = q[i] + halfDT*s.k2q[i]
			s.tp[i] = p[i] + halfDT*s.k2p[i]
		}
		dq3 := s.qdot(s.tq, s.tp)
		dp3 := s.pdot(s.tq, s.tp)
		copy(s.k3q, dq3)
		copy(s.k3p, dp3)
		for i := 0; i < n; i++ {
			s.tq[i] = q[i] + dt*s.k3q[i]
			s.tp[i] = p[i] + dt*s.k3p[i]
		}
		dq4 := s.qdot(s.tq, s.tp)
		dp4 := s.pdot(s.tq, s.tp)
		copy(s.k4q, dq4)
		copy(s.k4p, dp4)
		dt6 := dt / 6.0
		for i := 0; i < n; i++ {
			q[i] += dt6 * (s.k1q[i] + 2.0*s.k2q[i] + 2.0*s.k3q[i] + s.k4q[i])
			p[i] += dt6 * (s.k1p[i] + 2.0*s.k2p[i] + 2.0*s.k3p[i] + s.k4p[i])
		}
	case "verlet":
		f := s.sys.Force(q)
		halfDT := 0.5 * dt
		for i := 0; i < n; i++ {
			p[i] += halfDT * f[i]
		}
		v := s.sys.Vel(p)
		for i := 0; i < n; i++ {
			q[i] += dt * v[i]
		}
		f = s.sys.Force(q)
		for i := 0; i < n; i++ {
			p[i] += halfDT * f[i]
		}
	case "yoshida4":
		v := s.sys.Vel(p)
		c1dt := noeYoshidaC1 * dt
		for i := 0; i < n; i++ {
			q[i] += c1dt * v[i]
		}
		f := s.sys.Force(q)
		d1dt := noeYoshidaD1 * dt
		for i := 0; i < n; i++ {
			p[i] += d1dt * f[i]
		}
		v = s.sys.Vel(p)
		c2dt := noeYoshidaC2 * dt
		for i := 0; i < n; i++ {
			q[i] += c2dt * v[i]
		}
		f = s.sys.Force(q)
		d2dt := noeYoshidaD2 * dt
		for i := 0; i < n; i++ {
			p[i] += d2dt * f[i]
		}
		v = s.sys.Vel(p)
		c3dt := noeYoshidaC3 * dt
		for i := 0; i < n; i++ {
			q[i] += c3dt * v[i]
		}
		f = s.sys.Force(q)
		d3dt := noeYoshidaD3 * dt
		for i := 0; i < n; i++ {
			p[i] += d3dt * f[i]
		}
		v = s.sys.Vel(p)
		c4dt := noeYoshidaC4 * dt
		for i := 0; i < n; i++ {
			q[i] += c4dt * v[i]
		}
	}
}

func noeSimOlsSlope(x, y []float64) float64 {
	n := len(x)
	if n < 2 {
		return 0
	}
	var mx, my float64
	for i := 0; i < n; i++ {
		mx += x[i]
		my += y[i]
	}
	fn := float64(n)
	mx /= fn
	my /= fn
	var num, den float64
	for i := 0; i < n; i++ {
		dx := x[i] - mx
		num += dx * (y[i] - my)
		den += dx * dx
	}
	if den == 0 {
		return 0
	}
	return num / den
}

func noeSimMatrixDet(src [][]float64) float64 {
	n := len(src)
	a := make([][]float64, n)
	for i := 0; i < n; i++ {
		a[i] = make([]float64, n)
		copy(a[i], src[i])
	}
	sign := 1.0
	det := 1.0
	for col := 0; col < n; col++ {
		piv := col
		maxAbs := math.Abs(a[col][col])
		for r := col + 1; r < n; r++ {
			if v := math.Abs(a[r][col]); v > maxAbs {
				maxAbs = v
				piv = r
			}
		}
		if maxAbs == 0 {
			return 0
		}
		if piv != col {
			a[col], a[piv] = a[piv], a[col]
			sign = -sign
		}
		pv := a[col][col]
		det *= pv
		for r := col + 1; r < n; r++ {
			f := a[r][col] / pv
			for c := col + 1; c < n; c++ {
				a[r][c] -= f * a[col][c]
			}
		}
	}
	return sign * det
}

func noeSimVariational(sys noeSimSystem, initQ, initP []float64, method string, dt float64, d int, hasSep bool) (float64, float64) {
	dof := len(initQ)
	if d <= 0 {
		return 0, 0
	}
	dim := 2 * dof
	phi := make([][]float64, dim)
	for i := 0; i < dim; i++ {
		phi[i] = make([]float64, dim)
	}
	qp := make([]float64, dof)
	pp := make([]float64, dof)
	qm := make([]float64, dof)
	pm := make([]float64, dof)
	st := noeSimNewStepper(sys, method, dt, dof, hasSep)
	for col := 0; col < dim; col++ {
		copy(qp, initQ)
		copy(pp, initP)
		copy(qm, initQ)
		copy(pm, initP)
		var base float64
		if col < dof {
			base = initQ[col]
		} else {
			base = initP[col-dof]
		}
		eps := 1e-6 * math.Max(1.0, math.Abs(base))
		if col < dof {
			qp[col] += eps
			qm[col] -= eps
		} else {
			pp[col-dof] += eps
			pm[col-dof] -= eps
		}
		for s := 0; s < d; s++ {
			st.step(qp, pp)
			st.step(qm, pm)
		}
		inv2Eps := 1.0 / (2.0 * eps)
		for i := 0; i < dof; i++ {
			phi[i][col] = (qp[i] - qm[i]) * inv2Eps
			phi[i+dof][col] = (pp[i] - pm[i]) * inv2Eps
		}
	}
	for i := 0; i < dim; i++ {
		for j := 0; j < dim; j++ {
			if math.IsNaN(phi[i][j]) || math.IsInf(phi[i][j], 0) {
				return math.NaN(), math.NaN()
			}
		}
	}
	det := noeSimMatrixDet(phi)
	liouvilleErr := math.Abs(det - 1.0)
	sympErr := 0.0
	for i := 0; i < dim; i++ {
		rowSum := 0.0
		for j := 0; j < dim; j++ {
			val := 0.0
			for k := 0; k < dof; k++ {
				val += phi[k][i]*phi[k+dof][j] - phi[k+dof][i]*phi[k][j]
			}
			var jVal float64
			if i < dof && j == i+dof {
				jVal = 1.0
			} else if i >= dof && j == i-dof {
				jVal = -1.0
			}
			rowSum += math.Abs(val - jVal)
		}
		if rowSum > sympErr {
			sympErr = rowSum
		}
	}
	return liouvilleErr, sympErr
}

func noeSimKepler(gm, m float64) noeSimSystem {
	invM := 1.0 / m
	k := gm * m
	return noeSimSystem{
		H: func(q, p []float64) float64 {
			r := math.Hypot(q[0], q[1])
			ke := 0.5 * (p[0]*p[0] + p[1]*p[1]) * invM
			pe := -k / r
			return ke + pe
		},
		Vel: func(p []float64) []float64 { return []float64{p[0] * invM, p[1] * invM} },
		Force: func(q []float64) []float64 {
			r2 := q[0]*q[0] + q[1]*q[1]
			r := math.Sqrt(r2)
			s := -k / (r2 * r)
			return []float64{s * q[0], s * q[1]}
		},
		GradQ: func(q, p []float64) []float64 {
			r2 := q[0]*q[0] + q[1]*q[1]
			r := math.Sqrt(r2)
			s := k / (r2 * r)
			return []float64{s * q[0], s * q[1]}
		},
		GradP: func(q, p []float64) []float64 { return []float64{p[0] * invM, p[1] * invM} },
	}
}

func noeSimIsKepler2D(dof int, qNames, pNames []string, h *noeSym, params *noeMapVal[string, float64]) bool {
	if dof != 2 || qNames[0] != "x" || qNames[1] != "y" || pNames[0] != "px" || pNames[1] != "py" {
		return false
	}
	_, hasMu := params.idx["mu"]
	_, hasM := params.idx["m"]
	mu, m := params.Get("mu"), params.Get("m")
	if !hasMu || !hasM || mu == 0 || m == 0 {
		return false
	}
	pts := [][4]float64{{0.4, 0.0, 0.0, 2.0}, {1.0, 0.5, -0.3, 0.7}, {-0.8, 1.2, 0.4, -0.5}, {2.1, -0.9, 0.2, 0.6}}
	for _, pt := range pts {
		env := map[string]float64{"x": pt[0], "y": pt[1], "px": pt[2], "py": pt[3], "mu": mu, "m": m}
		got := noeSymEvalF64(h, env)
		r := math.Hypot(pt[0], pt[1])
		want := (pt[2]*pt[2]+pt[3]*pt[3])/(2*m) - mu*m/r
		if math.Abs(got-want) > 1e-12*(1+math.Abs(want)) {
			return false
		}
	}
	return true
}

func noeSimulate(H *noeSym, method string, stateMap, paramsMap *noeMapVal[string, float64], dt float64, steps int64, tol float64) noeSimRec {
	method = strings.ToLower(method)
	if steps <= 0 {
		noeFail("E_RUNTIME_DOMAIN", "simulate steps must be positive Int")
	}
	var qNames, pNames []string
	var initQ, initP []float64
	if _, hasQ := stateMap.idx["q"]; hasQ {
		if _, hasP := stateMap.idx["p"]; !hasP {
			noeFail("E_RUNTIME_DOMAIN", "simulate state with q must also specify p")
		}
		qNames, pNames = []string{"q"}, []string{"p"}
		initQ, initP = []float64{stateMap.Get("q")}, []float64{stateMap.Get("p")}
	} else {
		hasKey := func(k string) bool { _, ok := stateMap.idx[k]; return ok }
		for _, e := range stateMap.entries {
			k := e.k
			pKey := "p" + k
			if !hasKey(pKey) {
				pKey = "p_" + k
			}
			if hasKey(pKey) {
				qNames = append(qNames, k)
				pNames = append(pNames, pKey)
				initQ = append(initQ, e.v)
				initP = append(initP, stateMap.Get(pKey))
			}
		}
	}
	dof := len(qNames)
	if dof == 0 {
		noeFail("E_RUNTIME_DOMAIN", "could not infer canonical (q, p) coordinates from simulate state")
	}
	paramSub := map[string]*noeSym{}
	for _, e := range paramsMap.entries {
		if r := new(noebig.Rat).SetFloat64(e.v); r != nil {
			paramSub[e.k] = noeSymR(r)
		}
	}
	hSub := noeSymSubst(H, paramSub)
	dHdQ := make([]*noeSym, dof)
	dHdP := make([]*noeSym, dof)
	for i := 0; i < dof; i++ {
		dHdQ[i] = noeSymDiff(hSub, qNames[i])
		dHdP[i] = noeSymDiff(hSub, pNames[i])
	}
	var sys noeSimSystem
	if noeSimIsKepler2D(dof, qNames, pNames, hSub, paramsMap) {
		mu := paramsMap.Get("mu")
		m := paramsMap.Get("m")
		if mu == 0 {
			mu = 1
		}
		if m == 0 {
			m = 1
		}
		sys = noeSimKepler(mu, m)
	} else {
		evalEnv := make(map[string]float64, 2*dof+len(paramsMap.entries))
		fillEnv := func(q, p []float64) {
			for _, e := range paramsMap.entries {
				evalEnv[e.k] = e.v
			}
			for i := 0; i < dof; i++ {
				evalEnv[qNames[i]] = q[i]
				evalEnv[pNames[i]] = p[i]
			}
		}
		sys = noeSimSystem{
			H: func(q, p []float64) float64 {
				fillEnv(q, p)
				return noeSymEvalF64(hSub, evalEnv)
			},
			Vel: func(p []float64) []float64 {
				fillEnv(initQ, p)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					out[i] = noeSymEvalF64(dHdP[i], evalEnv)
				}
				return out
			},
			Force: func(q []float64) []float64 {
				fillEnv(q, initP)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					out[i] = -noeSymEvalF64(dHdQ[i], evalEnv)
				}
				return out
			},
			GradQ: func(q, p []float64) []float64 {
				fillEnv(q, p)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					out[i] = noeSymEvalF64(dHdQ[i], evalEnv)
				}
				return out
			},
			GradP: func(q, p []float64) []float64 {
				fillEnv(q, p)
				out := make([]float64, dof)
				for i := 0; i < dof; i++ {
					out[i] = noeSymEvalF64(dHdP[i], evalEnv)
				}
				return out
			},
		}
	}

	nsteps := int(steps)
	if nsteps > 0 && (dt == 0 || math.IsNaN(dt) || math.IsInf(dt, 0)) {
		noeFail("E_RUNTIME_DOMAIN", "sim: invalid time step dt="+strconv.FormatFloat(dt, 'g', -1, 64))
	}
	switch method {
	case "euler", "rk4", "verlet", "yoshida4":
	default:
		noeFail("E_RUNTIME_DOMAIN", "sim: unknown integration method "+strconv.Quote(method))
	}
	hasSep := sys.Vel != nil && sys.Force != nil
	if tol <= 0 {
		tol = 1e-3
	}
	q := make([]float64, dof)
	p := make([]float64, dof)
	copy(q, initQ)
	copy(p, initP)
	h0 := sys.H(q, p)
	p0 := make([]float64, dof)
	copy(p0, p)
	hasAngMom := dof >= 2
	l0 := 0.0
	if hasAngMom {
		l0 = q[0]*p[1] - q[1]*p[0]
	}
	maxDH, maxDP, maxDL := 0.0, 0.0, 0.0
	hasNaN := math.IsNaN(h0)
	hEnd := h0
	const maxSamples = 1024
	sampleStride := 1
	if nsteps > maxSamples {
		sampleStride = nsteps / maxSamples
	}
	var sampleT, sampleDH []float64
	if !hasNaN && !math.IsInf(h0, 0) {
		sampleT = append(sampleT, 0)
		sampleDH = append(sampleDH, 0)
	}
	st := noeSimNewStepper(sys, method, dt, dof, hasSep)
	for step := 1; step <= nsteps; step++ {
		st.step(q, p)
		h := sys.H(q, p)
		hEnd = h
		dh := math.Abs(h - h0)
		if math.IsNaN(dh) {
			hasNaN = true
			maxDH = math.NaN()
		} else if !hasNaN && dh > maxDH {
			maxDH = dh
		}
		sumSq := 0.0
		for i := 0; i < dof; i++ {
			dp := p[i] - p0[i]
			sumSq += dp * dp
		}
		dpNorm := math.Sqrt(sumSq)
		if !math.IsNaN(dpNorm) && dpNorm > maxDP {
			maxDP = dpNorm
		}
		if hasAngMom {
			l := q[0]*p[1] - q[1]*p[0]
			dl := math.Abs(l - l0)
			if !math.IsNaN(dl) && dl > maxDL {
				maxDL = dl
			}
		}
		if (step%sampleStride == 0 || step == nsteps) && !math.IsNaN(dh) && !math.IsInf(dh, 0) {
			sampleT = append(sampleT, float64(step)*dt)
			sampleDH = append(sampleDH, dh)
		}
	}
	endDH := math.Abs(hEnd - h0)
	if hasNaN {
		endDH = math.NaN()
	}
	relDenom := math.Max(1.0, math.Abs(h0))
	relDrift := maxDH / relDenom
	driftSlope := noeSimOlsSlope(sampleT, sampleDH)
	jacSteps := nsteps
	if jacSteps > 10 {
		jacSteps = 10
	}
	if dof > 6 && jacSteps > 1 {
		jacSteps = 1
	}
	liouvilleErr, symplecticErr := noeSimVariational(sys, initQ, initP, method, dt, jacSteps, hasSep)
	viol := math.IsNaN(maxDH) || math.IsInf(maxDH, 0) || maxDH > tol
	stt := noeStatus("CHECKED")
	if viol {
		stt = noeStatus("UNKNOWN")
	}
	finalMap := noeNewMap[string, float64]()
	for i := 0; i < dof; i++ {
		finalMap.Set(qNames[i], q[i])
		finalMap.Set(pNames[i], p[i])
	}
	return noeSimRec{
		status:          stt,
		method:          method,
		steps:           steps,
		h0:              h0,
		h_end:           hEnd,
		max_dh:          maxDH,
		end_dh:          endDH,
		rel_drift:       relDrift,
		drift_slope:     driftSlope,
		max_dp:          maxDP,
		max_dl:          maxDL,
		liouville_err:   liouvilleErr,
		symplectic_err:  symplecticErr,
		drift_violation: viol,
		final_state:     finalMap,
		cert:            noeCert{kind: "sim_monitor", verify: func() bool { return !viol }},
	}
}
`
