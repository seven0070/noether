package quantum

import (
	"fmt"
	"math"

	"noether/internal/num"
)

// DefaultSchrodingerTol is the default norm/unitarity tolerance for 1D Schrödinger solvers.
const DefaultSchrodingerTol = 1e-10

// SplitStepConfig configures the 1D Strang Split-Step Fourier solver (periodic BCs).
type SplitStepConfig struct {
	N         int                // grid size, must be a power of 2 >= 2
	L         float64            // periodic domain length > 0
	Mass      float64            // particle mass > 0
	HBar      float64            // reduced Planck constant > 0 (defaults to 1 if 0)
	Dt        float64            // time step (finite, != 0)
	Steps     int                // number of steps >= 0
	V         []float64          // potential V(x_j), len == N (nil treated as zero)
	Psi0      []num.ComplexFloat // initial wavefunction, len == N
	Tol       float64            // norm & unitarity tolerance (default 1e-10 if <= 0)
	EnergyTol float64            // optional energy drift tolerance (<= 0 uses max(Tol, 1e-2*max(1,|E0|)))
}

// CrankNicolsonConfig configures the 1D Crank-Nicolson solver (Dirichlet BCs).
type CrankNicolsonConfig struct {
	N         int                // total grid size >= 3 (endpoints 0 and N-1 clamped to 0)
	L         float64            // domain length > 0 (dx = L / (N - 1))
	Mass      float64            // particle mass > 0
	HBar      float64            // reduced Planck constant > 0 (defaults to 1 if 0)
	Dt        float64            // time step (finite, != 0)
	Steps     int                // number of steps >= 0
	V         []float64          // potential V(x_j), len == N (nil treated as zero)
	Psi0      []num.ComplexFloat // initial wavefunction, len == N
	Tol       float64            // norm, unitarity & energy tolerance (default 1e-10 if <= 0)
	EnergyTol float64            // optional energy drift tolerance (<= 0 uses Tol)
}

// SchrodingerResult holds the final wavefunction and conservation monitors.
// Float64 solvers report CHECKED (within tolerance) or UNKNOWN (drift > tol or non-finite).
type SchrodingerResult struct {
	Status         string             // "CHECKED" | "UNKNOWN"
	Scheme         string             // "split_step_strang" | "crank_nicolson"
	Norm           float64            // final dx * sum |psi|^2
	InitialNorm    float64            // initial dx * sum |psi|^2
	NormErr        float64            // final |norm - 1|
	MaxNormErr     float64            // max |norm - 1| across all steps
	InitialNormErr float64            // |norm(0) - 1|
	Energy         float64            // final <H> = <T> + <V>
	InitialEnergy  float64            // initial <H>
	EnergyDrift    float64            // final |E - E0|
	MaxEnergyDrift float64            // max |E - E0| across all steps
	UnitarityErr   float64            // | ||psi_final||_2 - ||psi_0||_2 |
	Wave           []num.ComplexFloat // final wavefunction
	Prob           []float64          // probability density |psi|^2
	Steps          int
	Dx             float64
	Dt             float64
	Reason         string
}

// ToResult projects a SchrodingerResult into the common Result struct.
func (s SchrodingerResult) ToResult() Result {
	return Result{
		Status:  s.Status,
		Value:   s.EnergyDrift,
		NormErr: s.MaxNormErr,
		Energy:  s.Energy,
		Wave:    s.Wave,
	}
}

// -----------------------------------------------------------------------------
// Local iterative radix-2 Cooley-Tukey 1D FFT (zero external deps, avoids
// blocking on concurrent Wave 2A work in internal/tensor/fft.go).
// -----------------------------------------------------------------------------

func isPow2(n int) bool {
	return n >= 2 && (n&(n-1)) == 0
}

func fft1dInPlace(buf []num.ComplexFloat, inverse bool) error {
	n := len(buf)
	if !isPow2(n) {
		return quantumErr("E_FFT_SIZE", fmt.Sprintf("FFT length must be a power of 2 >= 2, got %d", n))
	}
	// Bit-reversal permutation.
	j := 0
	for i := 1; i < n; i++ {
		bit := n >> 1
		for ; j&bit != 0; bit >>= 1 {
			j ^= bit
		}
		j ^= bit
		if i < j {
			buf[i], buf[j] = buf[j], buf[i]
		}
	}
	sign := -2.0 * math.Pi
	if inverse {
		sign = 2.0 * math.Pi
	}
	for size := 2; size <= n; size <<= 1 {
		half := size >> 1
		angleStep := sign / float64(size)
		for k := range half {
			sinA, cosA := math.Sincos(angleStep * float64(k))
			w := num.ComplexFloat{Re: cosA, Im: sinA}
			for start := 0; start < n; start += size {
				u := buf[start+k]
				v := cF64Mul(w, buf[start+k+half])
				buf[start+k] = cF64Add(u, v)
				buf[start+k+half] = cF64Sub(u, v)
			}
		}
	}
	if inverse {
		invN := 1.0 / float64(n)
		for i := range buf {
			buf[i].Re *= invN
			buf[i].Im *= invN
		}
	}
	return nil
}

func cF64Div(a, b num.ComplexFloat) (num.ComplexFloat, bool) {
	denom := b.Re*b.Re + b.Im*b.Im
	if denom == 0 || math.IsNaN(denom) || math.IsInf(denom, 0) {
		return num.ComplexFloat{}, false
	}
	return num.ComplexFloat{
		Re: (a.Re*b.Re + a.Im*b.Im) / denom,
		Im: (a.Im*b.Re - a.Re*b.Im) / denom,
	}, true
}

func normL2Sq(psi []num.ComplexFloat, dx float64) float64 {
	sum := 0.0
	for _, z := range psi {
		sum += cF64Abs2(z)
	}
	return dx * sum
}

func probDensity(psi []num.ComplexFloat) []float64 {
	prob := make([]float64, len(psi))
	for i, z := range psi {
		prob[i] = cF64Abs2(z)
	}
	return prob
}

func isFiniteFloat(x float64) bool {
	return !math.IsNaN(x) && !math.IsInf(x, 0)
}

func isFiniteWave(psi []num.ComplexFloat) bool {
	for _, z := range psi {
		if !cF64IsFinite(z) {
			return false
		}
	}
	return true
}

// -----------------------------------------------------------------------------
// Split-Step Fourier (Strang splitting, periodic BC)
// -----------------------------------------------------------------------------

func spectralEnergy(psi []num.ComplexFloat, v []float64, kinetic []float64, dx float64, scratch []num.ComplexFloat) (float64, error) {
	n := len(psi)
	copy(scratch, psi)
	if err := fft1dInPlace(scratch, false); err != nil {
		return 0, err
	}
	tSum := 0.0
	vSum := 0.0
	for i := range n {
		tSum += kinetic[i] * cF64Abs2(scratch[i])
		vSum += v[i] * cF64Abs2(psi[i])
	}
	return (dx/float64(n))*tSum + dx*vSum, nil
}

// SplitStep solves the 1D time-dependent Schrödinger equation using 2nd-order
// Strang Split-Step Fourier propagation on a periodic grid of size N = 2^m:
//
//	psi(t+dt) = e^{-i V dt/(2ħ)} F^{-1} e^{-i ħ k^2 dt/(2m)} F e^{-i V dt/(2ħ)} psi(t)
func SplitStep(cfg SplitStepConfig) (SchrodingerResult, error) {
	if !isPow2(cfg.N) {
		return SchrodingerResult{}, quantumErr("E_FFT_SIZE", fmt.Sprintf("split-step N must be a power of 2 >= 2, got %d", cfg.N))
	}
	if cfg.L <= 0 || !isFiniteFloat(cfg.L) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "domain length L must be finite and > 0")
	}
	if cfg.Mass <= 0 || !isFiniteFloat(cfg.Mass) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "mass must be finite and > 0")
	}
	hbar := cfg.HBar
	if hbar == 0 {
		hbar = 1.0
	}
	if hbar <= 0 || !isFiniteFloat(hbar) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "hbar must be finite and > 0")
	}
	if cfg.Dt == 0 || !isFiniteFloat(cfg.Dt) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "time step Dt must be finite and non-zero")
	}
	if cfg.Steps < 0 {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "Steps must be >= 0")
	}
	if len(cfg.Psi0) != cfg.N {
		return SchrodingerResult{}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("len(Psi0)=%d != N=%d", len(cfg.Psi0), cfg.N))
	}
	v := make([]float64, cfg.N)
	if cfg.V != nil {
		if len(cfg.V) != cfg.N {
			return SchrodingerResult{}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("len(V)=%d != N=%d", len(cfg.V), cfg.N))
		}
		for i, vi := range cfg.V {
			if !isFiniteFloat(vi) {
				return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "potential V contains NaN or Inf")
			}
			v[i] = vi
		}
	}

	tol := cfg.Tol
	if tol <= 0 || !isFiniteFloat(tol) {
		tol = DefaultSchrodingerTol
	}

	n := cfg.N
	dx := cfg.L / float64(n)
	dt := cfg.Dt

	psi := make([]num.ComplexFloat, n)
	copy(psi, cfg.Psi0)
	if !isFiniteWave(psi) {
		return SchrodingerResult{Status: StatusUnknown, Scheme: "split_step_strang", Reason: "initial wavefunction contains NaN or Inf"}, nil
	}

	// Precompute half-potential phase factors e^{-i V dt / (2 hbar)},
	// kinetic energies ħ^2 k^2 / (2m), and kinetic phase factors e^{-i ħ k^2 dt / (2m)}.
	halfV := make([]num.ComplexFloat, n)
	kinetic := make([]float64, n)
	kinPhase := make([]num.ComplexFloat, n)
	dk := 2.0 * math.Pi / cfg.L
	halfN := n / 2
	for j := range n {
		angV := -v[j] * dt / (2.0 * hbar)
		halfV[j] = num.ComplexFloat{Re: math.Cos(angV), Im: math.Sin(angV)}

		var kIdx int
		if j < halfN {
			kIdx = j
		} else {
			kIdx = j - n
		}
		k := float64(kIdx) * dk
		kinetic[j] = (hbar * hbar * k * k) / (2.0 * cfg.Mass)
		angK := -(hbar * k * k * dt) / (2.0 * cfg.Mass)
		kinPhase[j] = num.ComplexFloat{Re: math.Cos(angK), Im: math.Sin(angK)}
	}

	scratch := make([]num.ComplexFloat, n)
	initNorm := normL2Sq(psi, dx)
	initNormErr := math.Abs(initNorm - 1.0)
	initEnergy, err := spectralEnergy(psi, v, kinetic, dx, scratch)
	if err != nil {
		return SchrodingerResult{}, err
	}

	maxNormErr := initNormErr
	maxEnergyDrift := 0.0
	curNorm := initNorm
	curEnergy := initEnergy
	finite := isFiniteFloat(initNorm) && isFiniteFloat(initEnergy)

	for range cfg.Steps {
		// Half potential kick.
		for j := range n {
			psi[j] = cF64Mul(psi[j], halfV[j])
		}
		// Forward FFT, kinetic phase, inverse FFT.
		if err := fft1dInPlace(psi, false); err != nil {
			return SchrodingerResult{}, err
		}
		for j := range n {
			psi[j] = cF64Mul(psi[j], kinPhase[j])
		}
		if err := fft1dInPlace(psi, true); err != nil {
			return SchrodingerResult{}, err
		}
		// Half potential kick.
		for j := range n {
			psi[j] = cF64Mul(psi[j], halfV[j])
		}

		curNorm = normL2Sq(psi, dx)
		if !isFiniteFloat(curNorm) || !isFiniteWave(psi) {
			finite = false
			break
		}
		if ne := math.Abs(curNorm - 1.0); ne > maxNormErr {
			maxNormErr = ne
		}
		curEnergy, err = spectralEnergy(psi, v, kinetic, dx, scratch)
		if err != nil {
			return SchrodingerResult{}, err
		}
		if !isFiniteFloat(curEnergy) {
			finite = false
			break
		}
		if ed := math.Abs(curEnergy - initEnergy); ed > maxEnergyDrift {
			maxEnergyDrift = ed
		}
	}

	normErr := math.Abs(curNorm - 1.0)
	energyDrift := math.Abs(curEnergy - initEnergy)
	unitarityErr := math.Abs(math.Sqrt(math.Max(curNorm, 0)) - math.Sqrt(math.Max(initNorm, 0)))

	energyTol := cfg.EnergyTol
	if energyTol <= 0 || !isFiniteFloat(energyTol) {
		scale := math.Max(1.0, math.Abs(initEnergy))
		energyTol = math.Max(tol, 1e-2*scale)
	}

	res := SchrodingerResult{
		Scheme:         "split_step_strang",
		Norm:           curNorm,
		InitialNorm:    initNorm,
		NormErr:        normErr,
		MaxNormErr:     maxNormErr,
		InitialNormErr: initNormErr,
		Energy:         curEnergy,
		InitialEnergy:  initEnergy,
		EnergyDrift:    energyDrift,
		MaxEnergyDrift: maxEnergyDrift,
		UnitarityErr:   unitarityErr,
		Wave:           psi,
		Prob:           probDensity(psi),
		Steps:          cfg.Steps,
		Dx:             dx,
		Dt:             dt,
	}

	switch {
	case !finite:
		res.Status = StatusUnknown
		res.Reason = "non-finite value encountered during propagation"
	case maxNormErr > tol:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("max norm error %.3e exceeds tol %.3e", maxNormErr, tol)
	case unitarityErr > tol:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("unitarity drift %.3e exceeds tol %.3e", unitarityErr, tol)
	case maxEnergyDrift > energyTol:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("max energy drift %.3e exceeds energy tol %.3e", maxEnergyDrift, energyTol)
	default:
		res.Status = StatusChecked
	}
	return res, nil
}

// -----------------------------------------------------------------------------
// Crank-Nicolson (Dirichlet BCs, O(N) complex Thomas tridiagonal solver)
// -----------------------------------------------------------------------------

func discreteEnergyCN(psi []num.ComplexFloat, v []float64, tCoeff, dx float64) float64 {
	n := len(psi)
	var acc float64
	for j := 1; j < n-1; j++ {
		lap := cF64Sub(cF64Add(psi[j-1], psi[j+1]), num.ComplexFloat{Re: 2 * psi[j].Re, Im: 2 * psi[j].Im})
		hPsi := num.ComplexFloat{
			Re: -tCoeff*lap.Re + v[j]*psi[j].Re,
			Im: -tCoeff*lap.Im + v[j]*psi[j].Im,
		}
		acc += psi[j].Re*hPsi.Re + psi[j].Im*hPsi.Im
	}
	return dx * acc
}

// CrankNicolson solves the 1D time-dependent Schrödinger equation with
// Dirichlet boundary conditions (psi[0] = psi[N-1] = 0) via:
//
//	(I + i dt H/(2ħ)) psi^{n+1} = (I - i dt H/(2ħ)) psi^n
//
// using a pre-factored O(N) complex Thomas tridiagonal solver.
func CrankNicolson(cfg CrankNicolsonConfig) (SchrodingerResult, error) {
	if cfg.N < 3 {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", fmt.Sprintf("crank-nicolson N must be >= 3, got %d", cfg.N))
	}
	if cfg.L <= 0 || !isFiniteFloat(cfg.L) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "domain length L must be finite and > 0")
	}
	if cfg.Mass <= 0 || !isFiniteFloat(cfg.Mass) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "mass must be finite and > 0")
	}
	hbar := cfg.HBar
	if hbar == 0 {
		hbar = 1.0
	}
	if hbar <= 0 || !isFiniteFloat(hbar) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "hbar must be finite and > 0")
	}
	if cfg.Dt == 0 || !isFiniteFloat(cfg.Dt) {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "time step Dt must be finite and non-zero")
	}
	if cfg.Steps < 0 {
		return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "Steps must be >= 0")
	}
	if len(cfg.Psi0) != cfg.N {
		return SchrodingerResult{}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("len(Psi0)=%d != N=%d", len(cfg.Psi0), cfg.N))
	}
	v := make([]float64, cfg.N)
	if cfg.V != nil {
		if len(cfg.V) != cfg.N {
			return SchrodingerResult{}, quantumErr("E_SHAPE_MISMATCH", fmt.Sprintf("len(V)=%d != N=%d", len(cfg.V), cfg.N))
		}
		for i, vi := range cfg.V {
			if !isFiniteFloat(vi) {
				return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", "potential V contains NaN or Inf")
			}
			v[i] = vi
		}
	}

	tol := cfg.Tol
	if tol <= 0 || !isFiniteFloat(tol) {
		tol = DefaultSchrodingerTol
	}
	energyTol := cfg.EnergyTol
	if energyTol <= 0 || !isFiniteFloat(energyTol) {
		energyTol = tol
	}

	n := cfg.N
	m := n - 2 // interior unknowns
	dx := cfg.L / float64(n-1)
	dt := cfg.Dt
	tCoeff := (hbar * hbar) / (2.0 * cfg.Mass * dx * dx)
	c := dt / (2.0 * hbar)
	r := c * tCoeff // = hbar * dt / (4 * m * dx^2)

	psi := make([]num.ComplexFloat, n)
	copy(psi, cfg.Psi0)
	// Enforce Dirichlet boundary conditions.
	psi[0] = num.ComplexFloat{}
	psi[n-1] = num.ComplexFloat{}
	if !isFiniteWave(psi) {
		return SchrodingerResult{Status: StatusUnknown, Scheme: "crank_nicolson", Reason: "initial wavefunction contains NaN or Inf"}, nil
	}

	// Pre-factor LHS tridiagonal matrix A = I + i c H:
	// lower = upper = -i*r, diag[p] = 1 + i*(2*r + c*V[p+1]).
	aOff := num.ComplexFloat{Re: 0, Im: -r}
	bOff := num.ComplexFloat{Re: 0, Im: r}
	bDiag := make([]num.ComplexFloat, m)
	denom := make([]num.ComplexFloat, m)
	cPrime := make([]num.ComplexFloat, m)

	for p := range m {
		diagImag := 2.0*r + c*v[p+1]
		aDiag := num.ComplexFloat{Re: 1.0, Im: diagImag}
		bDiag[p] = num.ComplexFloat{Re: 1.0, Im: -diagImag}

		if p == 0 {
			denom[0] = aDiag
		} else {
			denom[p] = cF64Sub(aDiag, cF64Mul(aOff, cPrime[p-1]))
		}
		if cF64Abs(denom[p]) < 1e-15 {
			return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", fmt.Sprintf("singular tridiagonal pivot at interior index %d", p))
		}
		if p < m-1 {
			cp, ok := cF64Div(aOff, denom[p])
			if !ok {
				return SchrodingerResult{}, quantumErr("E_RUNTIME_DOMAIN", fmt.Sprintf("invalid Thomas pivot at interior index %d", p))
			}
			cPrime[p] = cp
		}
	}

	rhs := make([]num.ComplexFloat, m)
	dPrime := make([]num.ComplexFloat, m)

	initNorm := normL2Sq(psi, dx)
	initNormErr := math.Abs(initNorm - 1.0)
	initEnergy := discreteEnergyCN(psi, v, tCoeff, dx)
	maxNormErr := initNormErr
	maxEnergyDrift := 0.0
	curNorm := initNorm
	curEnergy := initEnergy
	finite := isFiniteFloat(initNorm) && isFiniteFloat(initEnergy)

	for range cfg.Steps {
		// Compute RHS = (I - i c H) psi.
		for p := range m {
			j := p + 1
			acc := cF64Mul(bDiag[p], psi[j])
			if p > 0 {
				acc = cF64Add(acc, cF64Mul(bOff, psi[j-1]))
			}
			if p < m-1 {
				acc = cF64Add(acc, cF64Mul(bOff, psi[j+1]))
			}
			rhs[p] = acc
		}
		// Forward Thomas sweep.
		var ok bool
		dPrime[0], ok = cF64Div(rhs[0], denom[0])
		if !ok {
			finite = false
			break
		}
		for p := 1; p < m; p++ {
			numVal := cF64Sub(rhs[p], cF64Mul(aOff, dPrime[p-1]))
			dPrime[p], ok = cF64Div(numVal, denom[p])
			if !ok {
				finite = false
				break
			}
		}
		if !finite {
			break
		}
		// Back substitution directly into interior slice psi[1..n-2].
		psi[m] = dPrime[m-1]
		for p := m - 2; p >= 0; p-- {
			psi[p+1] = cF64Sub(dPrime[p], cF64Mul(cPrime[p], psi[p+2]))
		}
		psi[0] = num.ComplexFloat{}
		psi[n-1] = num.ComplexFloat{}

		curNorm = normL2Sq(psi, dx)
		if !isFiniteFloat(curNorm) || !isFiniteWave(psi) {
			finite = false
			break
		}
		if ne := math.Abs(curNorm - 1.0); ne > maxNormErr {
			maxNormErr = ne
		}
		curEnergy = discreteEnergyCN(psi, v, tCoeff, dx)
		if !isFiniteFloat(curEnergy) {
			finite = false
			break
		}
		if ed := math.Abs(curEnergy - initEnergy); ed > maxEnergyDrift {
			maxEnergyDrift = ed
		}
	}

	normErr := math.Abs(curNorm - 1.0)
	energyDrift := math.Abs(curEnergy - initEnergy)
	unitarityErr := math.Abs(math.Sqrt(math.Max(curNorm, 0)) - math.Sqrt(math.Max(initNorm, 0)))

	res := SchrodingerResult{
		Scheme:         "crank_nicolson",
		Norm:           curNorm,
		InitialNorm:    initNorm,
		NormErr:        normErr,
		MaxNormErr:     maxNormErr,
		InitialNormErr: initNormErr,
		Energy:         curEnergy,
		InitialEnergy:  initEnergy,
		EnergyDrift:    energyDrift,
		MaxEnergyDrift: maxEnergyDrift,
		UnitarityErr:   unitarityErr,
		Wave:           psi,
		Prob:           probDensity(psi),
		Steps:          cfg.Steps,
		Dx:             dx,
		Dt:             dt,
	}

	switch {
	case !finite:
		res.Status = StatusUnknown
		res.Reason = "non-finite value encountered during propagation"
	case maxNormErr > tol:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("max norm error %.3e exceeds tol %.3e", maxNormErr, tol)
	case unitarityErr > tol:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("unitarity drift %.3e exceeds tol %.3e", unitarityErr, tol)
	case maxEnergyDrift > energyTol:
		res.Status = StatusUnknown
		res.Reason = fmt.Sprintf("max energy drift %.3e exceeds energy tol %.3e", maxEnergyDrift, energyTol)
	default:
		res.Status = StatusChecked
	}
	return res, nil
}
