package sim

import (
	"fmt"
	"math"
)

// Exact Yoshida 4th-order triple-jump composition coefficients.
var (
	yoshidaW1 = 1.0 / (2.0 - math.Cbrt(2.0))
	yoshidaW0 = 1.0 - 2.0*yoshidaW1
	yoshidaC1 = yoshidaW1 * 0.5
	yoshidaC2 = (yoshidaW0 + yoshidaW1) * 0.5
	yoshidaC3 = yoshidaC2
	yoshidaC4 = yoshidaC1
	yoshidaD1 = yoshidaW1
	yoshidaD2 = yoshidaW0
	yoshidaD3 = yoshidaW1
)

type stepper struct {
	sys    System
	method Method
	dt     float64
	dof    int
	hasSep bool

	// Preallocated scratch buffers to avoid allocations in hot integration loops.
	k1q, k1p []float64
	k2q, k2p []float64
	k3q, k3p []float64
	k4q, k4p []float64
	tq, tp   []float64
}

func newStepper(sys System, method Method, dt float64, dof int, hasSep bool) *stepper {
	s := &stepper{
		sys:    sys,
		method: method,
		dt:     dt,
		dof:    dof,
		hasSep: hasSep,
	}
	if method == RK4 {
		s.k1q = make([]float64, dof)
		s.k1p = make([]float64, dof)
		s.k2q = make([]float64, dof)
		s.k2p = make([]float64, dof)
		s.k3q = make([]float64, dof)
		s.k3p = make([]float64, dof)
		s.k4q = make([]float64, dof)
		s.k4p = make([]float64, dof)
		s.tq = make([]float64, dof)
		s.tp = make([]float64, dof)
	}
	return s
}

func (s *stepper) qdot(q, p []float64) []float64 {
	if s.hasSep {
		return s.sys.Vel(p)
	}
	return s.sys.GradP(q, p)
}

func (s *stepper) pdot(q, p []float64) []float64 {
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

func (s *stepper) step(q, p []float64) {
	dt := s.dt
	n := s.dof
	switch s.method {
	case Euler:
		dq := s.qdot(q, p)
		dp := s.pdot(q, p)
		for i := 0; i < n; i++ {
			q[i] += dt * dq[i]
			p[i] += dt * dp[i]
		}
	case RK4:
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
	case Verlet:
		// Kick-drift-kick Velocity Verlet (2nd-order symplectic).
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
	case Yoshida4:
		// Exact triple-jump 4th-order symplectic composition (drift-kick-...-drift).
		v := s.sys.Vel(p)
		c1dt := yoshidaC1 * dt
		for i := 0; i < n; i++ {
			q[i] += c1dt * v[i]
		}
		f := s.sys.Force(q)
		d1dt := yoshidaD1 * dt
		for i := 0; i < n; i++ {
			p[i] += d1dt * f[i]
		}
		v = s.sys.Vel(p)
		c2dt := yoshidaC2 * dt
		for i := 0; i < n; i++ {
			q[i] += c2dt * v[i]
		}
		f = s.sys.Force(q)
		d2dt := yoshidaD2 * dt
		for i := 0; i < n; i++ {
			p[i] += d2dt * f[i]
		}
		v = s.sys.Vel(p)
		c3dt := yoshidaC3 * dt
		for i := 0; i < n; i++ {
			q[i] += c3dt * v[i]
		}
		f = s.sys.Force(q)
		d3dt := yoshidaD3 * dt
		for i := 0; i < n; i++ {
			p[i] += d3dt * f[i]
		}
		v = s.sys.Vel(p)
		c4dt := yoshidaC4 * dt
		for i := 0; i < n; i++ {
			q[i] += c4dt * v[i]
		}
	}
}

// Integrate evolves the Hamiltonian system sys from init using cfg and records
// conservation-law and symplecticity diagnostics in Result.Monitor.
func Integrate(sys System, init State, cfg Config) (Result, error) {
	if len(init.Q) == 0 || len(init.Q) != len(init.P) {
		return Result{}, fmt.Errorf("sim: invalid initial state dimensions: len(Q)=%d, len(P)=%d", len(init.Q), len(init.P))
	}
	if cfg.Steps < 0 {
		return Result{}, fmt.Errorf("sim: steps must be >= 0, got %d", cfg.Steps)
	}
	if cfg.Steps > 0 && (cfg.DT == 0 || math.IsNaN(cfg.DT) || math.IsInf(cfg.DT, 0)) {
		return Result{}, fmt.Errorf("sim: invalid time step dt=%v", cfg.DT)
	}
	if sys.H == nil {
		return Result{}, fmt.Errorf("sim: system requires Hamiltonian H")
	}

	method := cfg.Method
	if method == "" {
		method = Yoshida4
	}
	switch method {
	case Euler, RK4, Verlet, Yoshida4:
	default:
		return Result{}, fmt.Errorf("sim: unknown integration method %q", method)
	}

	hasSep := sys.Vel != nil && sys.Force != nil
	hasGen := sys.GradQ != nil && sys.GradP != nil
	if (method == Verlet || method == Yoshida4) && !hasSep {
		return Result{}, fmt.Errorf("sim: symplectic method %q requires separable Vel and Force functions", method)
	}
	if !hasSep && !hasGen {
		return Result{}, fmt.Errorf("sim: system requires either (Vel, Force) or (GradQ, GradP)")
	}

	tol := cfg.Tol
	if tol <= 0 {
		tol = 1e-3
	}

	dof := len(init.Q)
	q := make([]float64, dof)
	p := make([]float64, dof)
	copy(q, init.Q)
	copy(p, init.P)

	h0 := sys.H(q, p)
	p0 := make([]float64, dof)
	copy(p0, p)
	hasAngMom := dof >= 2
	l0 := 0.0
	if hasAngMom {
		l0 = q[0]*p[1] - q[1]*p[0]
	}

	maxDH := 0.0
	maxDP := 0.0
	maxDL := 0.0
	hasNaN := math.IsNaN(h0)
	hEnd := h0

	// Sample up to 1024 points for OLS drift slope calculation.
	const maxSamples = 1024
	sampleStride := 1
	if cfg.Steps > maxSamples {
		sampleStride = cfg.Steps / maxSamples
	}
	sampleT := make([]float64, 0, min(cfg.Steps+1, maxSamples+2))
	sampleDH := make([]float64, 0, min(cfg.Steps+1, maxSamples+2))
	if !hasNaN && !math.IsInf(h0, 0) {
		sampleT = append(sampleT, 0)
		sampleDH = append(sampleDH, 0)
	}

	st := newStepper(sys, method, cfg.DT, dof, hasSep)
	for step := 1; step <= cfg.Steps; step++ {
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

		// Linear momentum deviation ||p(t) - p(0)||_2.
		sumSq := 0.0
		for i := 0; i < dof; i++ {
			dp := p[i] - p0[i]
			sumSq += dp * dp
		}
		dpNorm := math.Sqrt(sumSq)
		if !math.IsNaN(dpNorm) && dpNorm > maxDP {
			maxDP = dpNorm
		}

		// Angular momentum deviation |L_z(t) - L_z(0)| for dof >= 2.
		if hasAngMom {
			l := q[0]*p[1] - q[1]*p[0]
			dl := math.Abs(l - l0)
			if !math.IsNaN(dl) && dl > maxDL {
				maxDL = dl
			}
		}

		if (step%sampleStride == 0 || step == cfg.Steps) && !math.IsNaN(dh) && !math.IsInf(dh, 0) {
			sampleT = append(sampleT, float64(step)*cfg.DT)
			sampleDH = append(sampleDH, dh)
		}
	}

	endDH := math.Abs(hEnd - h0)
	if hasNaN {
		endDH = math.NaN()
	}
	relDenom := math.Max(1.0, math.Abs(h0))
	relDrift := maxDH / relDenom
	driftSlope := olsSlope(sampleT, sampleDH)

	// Compute variational Jacobian Phi over d steps for Liouville & symplectic diagnostics.
	jacSteps := cfg.Steps
	if jacSteps > 10 {
		jacSteps = 10
	}
	if dof > 6 && jacSteps > 1 {
		jacSteps = 1
	}
	liouvilleErr, symplecticErr := computeVariationalErrors(sys, init, method, cfg.DT, jacSteps, hasSep)

	violation := math.IsNaN(maxDH) || math.IsInf(maxDH, 0) || maxDH > tol

	return Result{
		Method: method,
		Steps:  cfg.Steps,
		Final:  State{Q: q, P: p},
		Monitor: Monitor{
			H0:            h0,
			HEnd:          hEnd,
			MaxDH:         maxDH,
			EndDH:         endDH,
			RelDrift:      relDrift,
			DriftSlope:    driftSlope,
			MaxDP:         maxDP,
			MaxDL:         maxDL,
			LiouvilleErr:  liouvilleErr,
			SymplecticErr: symplecticErr,
			Violation:     violation,
		},
	}, nil
}

// olsSlope returns the ordinary least squares slope of y vs x.
func olsSlope(x, y []float64) float64 {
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

// computeVariationalErrors estimates the discrete flow Jacobian Phi over d steps
// using central finite differences and returns |det(Phi)-1| and ||Phi^T J Phi - J||_inf.
func computeVariationalErrors(sys System, init State, method Method, dt float64, d int, hasSep bool) (float64, float64) {
	dof := len(init.Q)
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
	st := newStepper(sys, method, dt, dof, hasSep)

	for col := 0; col < dim; col++ {
		copy(qp, init.Q)
		copy(pp, init.P)
		copy(qm, init.Q)
		copy(pm, init.P)

		var base float64
		if col < dof {
			base = init.Q[col]
		} else {
			base = init.P[col-dof]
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

	det := matrixDet(phi)
	liouvilleErr := math.Abs(det - 1.0)

	// Compute M = Phi^T * J * Phi - J, where J = [[0, I], [-I, 0]].
	// For (u, v) = (J * Phi) column j:
	//   u_k =  Phi[k+dof][j]  for k < dof
	//   u_k = -Phi[k-dof][j]  for k >= dof
	// So (Phi^T J Phi)[i][j] = sum_{k=0}^{dof-1} (Phi[k][i]*Phi[k+dof][j] - Phi[k+dof][i]*Phi[k][j]).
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

// matrixDet computes the determinant of a square matrix via Gaussian elimination
// with partial pivoting. Does not mutate the input matrix.
func matrixDet(src [][]float64) float64 {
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
