package quantum

import (
	"math"
	"testing"

	"noether/internal/num"
)

func scaleMatRat(s num.ComplexRat, m MatRat) MatRat {
	out := make(MatRat, len(m))
	for i, row := range m {
		orow := make([]num.ComplexRat, len(row))
		for j, v := range row {
			orow[j] = cRatMul(s, v)
		}
		out[i] = orow
	}
	return out
}

func makeGaussianPeriodic(n int, l, x0, sigma, k0 float64) []num.ComplexFloat {
	dx := l / float64(n)
	psi := make([]num.ComplexFloat, n)
	normSq := 0.0
	for j := range n {
		x := float64(j) * dx
		// Shortest periodic distance to x0.
		d := x - x0
		if d > 0.5*l {
			d -= l
		} else if d < -0.5*l {
			d += l
		}
		env := math.Exp(-d * d / (2.0 * sigma * sigma))
		ph := k0 * x
		psi[j] = num.ComplexFloat{Re: env * math.Cos(ph), Im: env * math.Sin(ph)}
		normSq += cF64Abs2(psi[j])
	}
	scale := 1.0 / math.Sqrt(dx*normSq)
	for j := range n {
		psi[j].Re *= scale
		psi[j].Im *= scale
	}
	return psi
}

func makeGaussianDirichlet(n int, l, x0, sigma, k0 float64) []num.ComplexFloat {
	dx := l / float64(n-1)
	psi := make([]num.ComplexFloat, n)
	normSq := 0.0
	for j := 1; j < n-1; j++ {
		x := float64(j) * dx
		d := x - x0
		env := math.Exp(-d * d / (2.0 * sigma * sigma))
		ph := k0 * x
		psi[j] = num.ComplexFloat{Re: env * math.Cos(ph), Im: env * math.Sin(ph)}
		normSq += cF64Abs2(psi[j])
	}
	scale := 1.0 / math.Sqrt(dx*normSq)
	for j := 1; j < n-1; j++ {
		psi[j].Re *= scale
		psi[j].Im *= scale
	}
	return psi
}

func expectationXPeriodic(psi []num.ComplexFloat, l float64) float64 {
	n := len(psi)
	dx := l / float64(n)
	acc := 0.0
	for j := range n {
		acc += float64(j) * dx * cF64Abs2(psi[j]) * dx
	}
	return acc
}

func TestPauliCommutatorsAndAnticommutatorsExact(t *testing.T) {
	sx, sy, sz := PauliX(), PauliY(), PauliZ()
	id2 := Identity(2)
	twoI := cRatFromInt(0, 2)

	for name, m := range map[string]MatRat{"X": sx, "Y": sy, "Z": sz, "I": id2} {
		h, err := IsHermitianRat(m)
		if err != nil || h.Status != StatusProved {
			t.Fatalf("%s Hermitian: got (%+v, %v), want PROVED", name, h, err)
		}
		u, err := IsUnitaryRat(m)
		if err != nil || u.Status != StatusProved {
			t.Fatalf("%s Unitary: got (%+v, %v), want PROVED", name, u, err)
		}
	}

	cases := []struct {
		name string
		a, b MatRat
		want MatRat
	}{
		{"[sx, sy] == 2i*sz", sx, sy, scaleMatRat(twoI, sz)},
		{"[sy, sz] == 2i*sx", sy, sz, scaleMatRat(twoI, sx)},
		{"[sz, sx] == 2i*sy", sz, sx, scaleMatRat(twoI, sy)},
	}
	for _, tc := range cases {
		comm, err := CommutatorRat(tc.a, tc.b)
		if err != nil {
			t.Fatalf("%s error: %v", tc.name, err)
		}
		eq, err := MatEqualRat(comm, tc.want)
		if err != nil || !eq {
			t.Fatalf("%s mismatch: got %v, want %v (err=%v)", tc.name, comm, tc.want, err)
		}
	}

	// Anticommutator {sx, sy} == 0, {sx, sx} == 2I.
	antiXY, err := AnticommutatorRat(sx, sy)
	if err != nil {
		t.Fatalf("AnticommutatorRat(sx, sy): %v", err)
	}
	zero2 := MatRat{
		{cRatZero(), cRatZero()},
		{cRatZero(), cRatZero()},
	}
	if eq, _ := MatEqualRat(antiXY, zero2); !eq {
		t.Fatalf("{sx, sy} != 0: %v", antiXY)
	}
	antiXX, err := AnticommutatorRat(sx, sx)
	if err != nil {
		t.Fatalf("AnticommutatorRat(sx, sx): %v", err)
	}
	if eq, _ := MatEqualRat(antiXX, scaleMatRat(cRatFromInt(2, 0), id2)); !eq {
		t.Fatalf("{sx, sx} != 2I: %v", antiXX)
	}

	// 2-qubit Kron(X, Z) is Hermitian and Unitary.
	xz, err := Kron(sx, sz)
	if err != nil {
		t.Fatalf("Kron(sx, sz): %v", err)
	}
	if len(xz) != 4 || len(xz[0]) != 4 {
		t.Fatalf("Kron shape: got %dx%d, want 4x4", len(xz), len(xz[0]))
	}
	if h, _ := IsHermitianRat(xz); h.Status != StatusProved {
		t.Fatalf("Kron(X,Z) not Hermitian: %+v", h)
	}
	if u, _ := IsUnitaryRat(xz); u.Status != StatusProved {
		t.Fatalf("Kron(X,Z) not Unitary: %+v", u)
	}
}

func TestNonUnitaryAndNonHermitianRejected(t *testing.T) {
	badUnitary := MatRat{
		{cRatFromInt(2, 0), cRatZero()},
		{cRatZero(), cRatOne()},
	}
	if r, err := IsUnitaryRat(badUnitary); err != nil || r.Status != StatusRefuted {
		t.Fatalf("IsUnitaryRat(bad): got (%+v, %v), want REFUTED", r, err)
	}
	if r, err := IsUnitaryIV(MatRatToIV(badUnitary, 256)); err != nil || r.Status != StatusRefuted {
		t.Fatalf("IsUnitaryIV(bad): got (%+v, %v), want REFUTED", r, err)
	}
	if r, err := IsUnitaryF64(MatRatToF64(badUnitary), 1e-12); err != nil || r.Status != StatusRefuted {
		t.Fatalf("IsUnitaryF64(bad): got (%+v, %v), want REFUTED", r, err)
	}

	badHermitian := MatRat{
		{cRatOne(), cRatOne()},
		{cRatZero(), cRatOne()},
	}
	if r, err := IsHermitianRat(badHermitian); err != nil || r.Status != StatusRefuted {
		t.Fatalf("IsHermitianRat(bad): got (%+v, %v), want REFUTED", r, err)
	}
	if r, err := IsHermitianIV(MatRatToIV(badHermitian, 256)); err != nil || r.Status != StatusRefuted {
		t.Fatalf("IsHermitianIV(bad): got (%+v, %v), want REFUTED", r, err)
	}
	if r, err := IsHermitianF64(MatRatToF64(badHermitian), 1e-12); err != nil || r.Status != StatusRefuted {
		t.Fatalf("IsHermitianF64(bad): got (%+v, %v), want REFUTED", r, err)
	}

	// Non-zero-width interval containing PauliX should return UNKNOWN (not CERTIFIED!).
	lo, _ := num.NewIntervalFromEndpoints(num.NewRat(-1, 1000).V, num.NewRat(1, 1000).V, 256)
	one := num.NewIntervalFromRat(num.NewRat(1, 1), 256)
	zero := num.NewIntervalFromRat(num.NewRat(0, 1), 256)
	fuzzy := MatIV{
		{{Re: lo, Im: zero}, {Re: one, Im: zero}},
		{{Re: one, Im: zero}, {Re: zero, Im: zero}},
	}
	if r, err := IsHermitianIV(fuzzy); err != nil || r.Status != StatusUnknown {
		t.Fatalf("IsHermitianIV(fuzzy): got (%+v, %v), want UNKNOWN", r, err)
	}
	if r, err := IsUnitaryIV(fuzzy); err != nil || r.Status != StatusUnknown {
		t.Fatalf("IsUnitaryIV(fuzzy): got (%+v, %v), want UNKNOWN", r, err)
	}
}

func TestFloat64NeverProvedOrCertified(t *testing.T) {
	sx, sy := PauliXF64(), PauliYF64()
	spinUp := []num.ComplexFloat{{Re: 1, Im: 0}, {Re: 0, Im: 0}}

	h, err := IsHermitianF64(sx, 1e-12)
	if err != nil || h.Status != StatusChecked {
		t.Fatalf("IsHermitianF64(sx): got (%+v, %v), want CHECKED", h, err)
	}
	u, err := IsUnitaryF64(sx, 1e-12)
	if err != nil || u.Status != StatusChecked {
		t.Fatalf("IsUnitaryF64(sx): got (%+v, %v), want CHECKED", u, err)
	}
	hr, err := HeisenbergCheckF64(sx, sy, spinUp, 1e-12)
	if err != nil || hr.Status != StatusChecked {
		t.Fatalf("HeisenbergCheckF64: got (%+v, %v), want CHECKED", hr, err)
	}
	if !hr.Tight || math.Abs(hr.LHS-1.0) > 1e-12 || math.Abs(hr.RHS-1.0) > 1e-12 {
		t.Fatalf("HeisenbergCheckF64 values unexpected: %+v", hr)
	}
}

func TestHeisenbergSpinUpExactAndIV(t *testing.T) {
	sx, sy, sz := PauliX(), PauliY(), PauliZ()
	spinUp := []num.ComplexRat{cRatOne(), cRatZero()}

	// Expectations on |0>.
	ez, err := ExpectRat(sz, spinUp)
	if err != nil || !cRatEqual(ez, cRatOne()) {
		t.Fatalf("<0|sz|0>: got (%v, %v), want 1", ez, err)
	}
	ex, err := ExpectRat(sx, spinUp)
	if err != nil || !cRatEqual(ex, cRatZero()) {
		t.Fatalf("<0|sx|0>: got (%v, %v), want 0", ex, err)
	}

	// Exact tight bound: Var(sx)*Var(sy) = 1*1 = 1 == (1/4)*|<2i*sz>|^2 = 1.
	resRat, err := HeisenbergCheckRat(sx, sy, spinUp)
	if err != nil {
		t.Fatalf("HeisenbergCheckRat error: %v", err)
	}
	if resRat.Status != StatusProved {
		t.Fatalf("HeisenbergCheckRat status = %q, want PROVED (reason: %s)", resRat.Status, resRat.Reason)
	}
	if !resRat.Tight {
		t.Fatalf("expected tight Heisenberg bound on |0>")
	}
	if !resRat.VarARat.Equal(num.NewRat(1, 1)) || !resRat.VarBRat.Equal(num.NewRat(1, 1)) {
		t.Fatalf("unexpected variances: VarA=%s VarB=%s", resRat.VarARat, resRat.VarBRat)
	}
	if !resRat.LHSRat.Equal(num.NewRat(1, 1)) || !resRat.RHSRat.Equal(num.NewRat(1, 1)) {
		t.Fatalf("unexpected LHS/RHS: LHS=%s RHS=%s", resRat.LHSRat, resRat.RHSRat)
	}

	// Exact ComplexIV certifies tight bound as well.
	resIV, err := HeisenbergCheckIV(MatRatToIV(sx, 256), MatRatToIV(sy, 256), VecRatToIV(spinUp, 256))
	if err != nil {
		t.Fatalf("HeisenbergCheckIV error: %v", err)
	}
	if resIV.Status != StatusCertified {
		t.Fatalf("HeisenbergCheckIV status = %q, want CERTIFIED (reason: %s)", resIV.Status, resIV.Reason)
	}
	if !resIV.Tight {
		t.Fatalf("expected tight IV Heisenberg bound on |0>")
	}

	// Exact IV unitary & Hermitian certification.
	if r, err := IsHermitianIV(MatRatToIV(sy, 256)); err != nil || r.Status != StatusCertified {
		t.Fatalf("IsHermitianIV(sy): got (%+v, %v), want CERTIFIED", r, err)
	}
	if r, err := IsUnitaryIV(MatRatToIV(sy, 256)); err != nil || r.Status != StatusCertified {
		t.Fatalf("IsUnitaryIV(sy): got (%+v, %v), want CERTIFIED", r, err)
	}

	// Unnormalized state must be REFUTED.
	unnorm := []num.ComplexRat{cRatFromInt(2, 0), cRatZero()}
	if r, err := HeisenbergCheckRat(sx, sy, unnorm); err != nil || r.Status != StatusRefuted {
		t.Fatalf("unnormalized Rat state: got (%+v, %v), want REFUTED", r, err)
	}
	if r, err := HeisenbergCheckIV(MatRatToIV(sx, 256), MatRatToIV(sy, 256), VecRatToIV(unnorm, 256)); err != nil || r.Status != StatusRefuted {
		t.Fatalf("unnormalized IV state: got (%+v, %v), want REFUTED", r, err)
	}
	if r, err := HeisenbergCheckF64(PauliXF64(), PauliYF64(), VecRatToF64(unnorm), 1e-12); err != nil || r.Status != StatusRefuted {
		t.Fatalf("unnormalized F64 state: got (%+v, %v), want REFUTED", r, err)
	}

	// Fuzzy state spanning norm 1 must report UNKNOWN in IV.
	oneFuzzy, _ := num.NewIntervalFromEndpoints(num.NewRat(999, 1000).V, num.NewRat(1001, 1000).V, 256)
	zero := num.NewIntervalFromRat(num.NewRat(0, 1), 256)
	fuzzyState := []num.ComplexIV{{Re: oneFuzzy, Im: zero}, {Re: zero, Im: zero}}
	if r, err := HeisenbergCheckIV(MatRatToIV(sx, 256), MatRatToIV(sy, 256), fuzzyState); err != nil || r.Status != StatusUnknown {
		t.Fatalf("fuzzy IV state: got (%+v, %v), want UNKNOWN", r, err)
	}
}

func TestSplitStepFreeGaussianAndHarmonicOscillator(t *testing.T) {
	// Free Gaussian wavepacket on [0, L).
	n := 256
	l := 40.0
	mass := 1.0
	hbar := 1.0
	x0 := 12.0
	sigma := 1.5
	k0 := 2.0
	dt := 0.02
	steps := 200
	psi0 := makeGaussianPeriodic(n, l, x0, sigma, k0)

	freeRes, err := SplitStep(SplitStepConfig{
		N:     n,
		L:     l,
		Mass:  mass,
		HBar:  hbar,
		Dt:    dt,
		Steps: steps,
		Psi0:  psi0,
		Tol:   1e-12,
	})
	if err != nil {
		t.Fatalf("SplitStep free error: %v", err)
	}
	if freeRes.Status != StatusChecked {
		t.Fatalf("SplitStep free status = %q, want CHECKED (reason: %s)", freeRes.Status, freeRes.Reason)
	}
	if freeRes.MaxNormErr >= 1e-12 {
		t.Fatalf("SplitStep free MaxNormErr = %.3e, want < 1e-12", freeRes.MaxNormErr)
	}
	if freeRes.MaxEnergyDrift >= 1e-12 {
		t.Fatalf("SplitStep free MaxEnergyDrift = %.3e, want < 1e-12", freeRes.MaxEnergyDrift)
	}
	// Group velocity check: <x>(T) ≈ x0 + (ħ k0 / m) * T.
	// Note discrete periodic k slightly matches continuous k0 to high precision.
	xFinal := expectationXPeriodic(freeRes.Wave, l)
	xWant := x0 + (hbar*k0/mass)*float64(steps)*dt
	if math.Abs(xFinal-xWant) > 1e-2 {
		t.Fatalf("SplitStep free <x>(T) = %.6f, want ≈ %.6f", xFinal, xWant)
	}
	t.Logf("SplitStep free: MaxNormErr=%.3e UnitarityErr=%.3e MaxEnergyDrift=%.3e <x>=%.4f (want %.4f)",
		freeRes.MaxNormErr, freeRes.UnitarityErr, freeRes.MaxEnergyDrift, xFinal, xWant)

	// Harmonic oscillator ground state: E0 = 0.5 * ħ * ω.
	omega := 1.0
	dx := l / float64(n)
	vHO := make([]float64, n)
	psiHO := make([]num.ComplexFloat, n)
	normSq := 0.0
	center := l / 2.0
	for j := range n {
		x := float64(j)*dx - center
		vHO[j] = 0.5 * mass * omega * omega * x * x
		val := math.Exp(-0.5 * mass * omega * x * x / hbar)
		psiHO[j] = num.ComplexFloat{Re: val, Im: 0}
		normSq += val * val
	}
	scale := 1.0 / math.Sqrt(dx*normSq)
	for j := range n {
		psiHO[j].Re *= scale
	}

	hoRes, err := SplitStep(SplitStepConfig{
		N:         n,
		L:         l,
		Mass:      mass,
		HBar:      hbar,
		Dt:        0.01,
		Steps:     300,
		V:         vHO,
		Psi0:      psiHO,
		Tol:       1e-12,
		EnergyTol: 1e-4,
	})
	if err != nil {
		t.Fatalf("SplitStep HO error: %v", err)
	}
	if hoRes.Status != StatusChecked {
		t.Fatalf("SplitStep HO status = %q, want CHECKED (reason: %s)", hoRes.Status, hoRes.Reason)
	}
	if hoRes.MaxNormErr >= 1e-12 {
		t.Fatalf("SplitStep HO MaxNormErr = %.3e, want < 1e-12", hoRes.MaxNormErr)
	}
	if math.Abs(hoRes.InitialEnergy-0.5*hbar*omega) > 1e-6 {
		t.Fatalf("SplitStep HO E0 = %.9f, want ≈ 0.5", hoRes.InitialEnergy)
	}
	if hoRes.MaxEnergyDrift >= 1e-4 {
		t.Fatalf("SplitStep HO MaxEnergyDrift = %.3e, want < 1e-4", hoRes.MaxEnergyDrift)
	}
	t.Logf("SplitStep HO:   MaxNormErr=%.3e UnitarityErr=%.3e E0=%.9f MaxEnergyDrift=%.3e",
		hoRes.MaxNormErr, hoRes.UnitarityErr, hoRes.InitialEnergy, hoRes.MaxEnergyDrift)

	// Non-power-of-2 grid rejected.
	if _, err := SplitStep(SplitStepConfig{N: 100, L: 10, Mass: 1, Dt: 0.01, Psi0: make([]num.ComplexFloat, 100)}); err == nil {
		t.Fatalf("expected error for non-power-of-2 N")
	}

	// Impossibly tight tolerance must honestly report UNKNOWN.
	strictRes, err := SplitStep(SplitStepConfig{
		N:         n,
		L:         l,
		Mass:      mass,
		HBar:      hbar,
		Dt:        0.05,
		Steps:     50,
		V:         vHO,
		Psi0:      psiHO,
		Tol:       1e-12,
		EnergyTol: 1e-15,
	})
	if err != nil {
		t.Fatalf("SplitStep strict error: %v", err)
	}
	if strictRes.Status != StatusUnknown {
		t.Fatalf("SplitStep strict status = %q, want UNKNOWN (drift=%.3e)", strictRes.Status, strictRes.MaxEnergyDrift)
	}
}

func TestCrankNicolsonBarrierAndWellScattering(t *testing.T) {
	n := 401
	l := 40.0
	dx := l / float64(n-1)
	mass := 1.0
	hbar := 1.0
	dt := 0.01
	steps := 250
	psi0 := makeGaussianDirichlet(n, l, 12.0, 1.2, 3.0)

	// Potential barrier centered at x = 20.
	vBarrier := make([]float64, n)
	for j := range n {
		x := float64(j) * dx
		if x >= 19.5 && x <= 20.5 {
			vBarrier[j] = 6.0
		}
	}

	resB, err := CrankNicolson(CrankNicolsonConfig{
		N:     n,
		L:     l,
		Mass:  mass,
		HBar:  hbar,
		Dt:    dt,
		Steps: steps,
		V:     vBarrier,
		Psi0:  psi0,
		Tol:   1e-12,
	})
	if err != nil {
		t.Fatalf("CrankNicolson barrier error: %v", err)
	}
	if resB.Status != StatusChecked {
		t.Fatalf("CrankNicolson barrier status = %q, want CHECKED (reason: %s)", resB.Status, resB.Reason)
	}
	if resB.MaxNormErr >= 1e-12 {
		t.Fatalf("CrankNicolson barrier MaxNormErr = %.3e, want < 1e-12", resB.MaxNormErr)
	}
	if resB.MaxEnergyDrift >= 1e-11 {
		t.Fatalf("CrankNicolson barrier MaxEnergyDrift = %.3e, want < 1e-11", resB.MaxEnergyDrift)
	}
	// Verify Dirichlet boundary enforcement.
	if resB.Wave[0] != (num.ComplexFloat{}) || resB.Wave[n-1] != (num.ComplexFloat{}) {
		t.Fatalf("Dirichlet BCs violated: psi[0]=%v psi[N-1]=%v", resB.Wave[0], resB.Wave[n-1])
	}
	// Verify non-trivial reflection + transmission across barrier.
	var refl, trans float64
	for j := range n {
		x := float64(j) * dx
		p := resB.Prob[j] * dx
		if x < 19.5 {
			refl += p
		} else if x > 20.5 {
			trans += p
		}
	}
	if refl < 0.05 || trans < 0.05 {
		t.Fatalf("expected both reflection and transmission across barrier, got R=%.4f T=%.4f", refl, trans)
	}
	t.Logf("CN barrier:     MaxNormErr=%.3e UnitarityErr=%.3e MaxEnergyDrift=%.3e R=%.4f T=%.4f",
		resB.MaxNormErr, resB.UnitarityErr, resB.MaxEnergyDrift, refl, trans)

	// Potential well centered at x = 20.
	vWell := make([]float64, n)
	for j := range n {
		x := float64(j) * dx
		if x >= 18.0 && x <= 22.0 {
			vWell[j] = -5.0
		}
	}
	resW, err := CrankNicolson(CrankNicolsonConfig{
		N:     n,
		L:     l,
		Mass:  mass,
		HBar:  hbar,
		Dt:    dt,
		Steps: 150,
		V:     vWell,
		Psi0:  psi0,
		Tol:   1e-12,
	})
	if err != nil {
		t.Fatalf("CrankNicolson well error: %v", err)
	}
	if resW.Status != StatusChecked || resW.MaxNormErr >= 1e-12 || resW.MaxEnergyDrift >= 1e-11 {
		t.Fatalf("CrankNicolson well failed: status=%s normErr=%.3e eDrift=%.3e reason=%s",
			resW.Status, resW.MaxNormErr, resW.MaxEnergyDrift, resW.Reason)
	}

	// Time-reversal check: propagate forward +dt, then backward -dt.
	back, err := CrankNicolson(CrankNicolsonConfig{
		N:     n,
		L:     l,
		Mass:  mass,
		HBar:  hbar,
		Dt:    -dt,
		Steps: 150,
		V:     vWell,
		Psi0:  resW.Wave,
		Tol:   1e-12,
	})
	if err != nil {
		t.Fatalf("CrankNicolson backward error: %v", err)
	}
	maxDiff := 0.0
	for j := range n {
		d := cF64Abs(cF64Sub(back.Wave[j], psi0[j]))
		if d > maxDiff {
			maxDiff = d
		}
	}
	if maxDiff >= 1e-10 {
		t.Fatalf("CrankNicolson time-reversal max diff = %.3e, want < 1e-10", maxDiff)
	}
	t.Logf("CN well:        MaxNormErr=%.3e UnitarityErr=%.3e MaxEnergyDrift=%.3e TimeRevMaxDiff=%.3e",
		resW.MaxNormErr, resW.UnitarityErr, resW.MaxEnergyDrift, maxDiff)
}
