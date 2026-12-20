package tensor

import (
	"math"
	"testing"

	"noether/internal/num"
)

func complexDist(a, b num.ComplexFloat) float64 {
	return math.Hypot(a.Re-b.Re, a.Im-b.Im)
}

func naiveDFT1D(x []num.ComplexFloat) []num.ComplexFloat {
	n := len(x)
	out := make([]num.ComplexFloat, n)
	for k := 0; k < n; k++ {
		var sr, si float64
		for j := 0; j < n; j++ {
			sin, cos := math.Sincos(-2.0 * math.Pi * float64(j*k) / float64(n))
			sr += x[j].Re*cos - x[j].Im*sin
			si += x[j].Re*sin + x[j].Im*cos
		}
		out[k] = num.ComplexFloat{Re: sr, Im: si}
	}
	return out
}

func TestFFT1DImpulseAndCosine(t *testing.T) {
	// Unit impulse delta[0] -> all ones.
	const n = 16
	imp := make([]num.ComplexFloat, n)
	imp[0] = num.ComplexFloat{Re: 1}
	spec, err := FFT1D(imp)
	if err != nil {
		t.Fatalf("FFT1D impulse: %v", err)
	}
	for k, v := range spec {
		if d := complexDist(v, num.ComplexFloat{Re: 1}); d > 1e-14 {
			t.Fatalf("impulse spec[%d] = %+v, want 1+0i (dist %.3e)", k, v, d)
		}
	}
	// Verify Parseval on impulse.
	perr, err := ParsevalError1D(imp, spec)
	if err != nil {
		t.Fatalf("ParsevalError1D: %v", err)
	}
	if perr >= 1e-12 {
		t.Fatalf("Parseval impulse err = %.3e", perr)
	}

	// Pure cosine cos(2π*3*j/N) -> N/2 spikes at k=3 and k=N-3.
	const nCos = 64
	const freq = 3
	cosSig := make([]float64, nCos)
	for j := 0; j < nCos; j++ {
		cosSig[j] = math.Cos(2.0 * math.Pi * freq * float64(j) / float64(nCos))
	}
	cspec, err := FFT1DReal(cosSig)
	if err != nil {
		t.Fatalf("FFT1DReal cosine: %v", err)
	}
	for k, v := range cspec {
		want := num.ComplexFloat{}
		if k == freq || k == nCos-freq {
			want = num.ComplexFloat{Re: float64(nCos) / 2.0}
		}
		if d := complexDist(v, want); d > 1e-12 {
			t.Fatalf("cosine spec[%d] = %+v, want %+v (dist %.3e)", k, v, want, d)
		}
	}
}

func TestFFT1DRoundTripAndNaiveDFT(t *testing.T) {
	sizes := []int{1, 2, 4, 8, 16, 64, 256, 1024}
	for _, n := range sizes {
		sig := make([]num.ComplexFloat, n)
		for i := 0; i < n; i++ {
			fi := float64(i)
			sig[i] = num.ComplexFloat{
				Re: math.Sin(0.37*fi) + 0.5*math.Cos(1.13*fi),
				Im: -0.4*math.Cos(0.71*fi) + 0.2*math.Sin(2.1*fi),
			}
		}
		orig := append([]num.ComplexFloat(nil), sig...)

		spec, err := FFT1D(sig)
		if err != nil {
			t.Fatalf("FFT1D(%d): %v", n, err)
		}
		// Ensure input was not mutated.
		for i := range sig {
			if sig[i] != orig[i] {
				t.Fatalf("FFT1D(%d) mutated input at %d", n, i)
			}
		}

		// Compare against naive DFT for moderate sizes.
		if n <= 64 {
			ref := naiveDFT1D(sig)
			for k := 0; k < n; k++ {
				if d := complexDist(spec[k], ref[k]); d > 1e-12 {
					t.Fatalf("FFT1D(%d) vs DFT at k=%d: diff=%.3e", n, k, d)
				}
			}
		}

		perr, err := ParsevalError1D(sig, spec)
		if err != nil {
			t.Fatalf("ParsevalError1D(%d): %v", n, err)
		}
		if perr >= 1e-12 {
			t.Fatalf("ParsevalError1D(%d) = %.3e >= 1e-12", n, perr)
		}

		rec, err := IFFT1D(spec)
		if err != nil {
			t.Fatalf("IFFT1D(%d): %v", n, err)
		}
		maxErr := 0.0
		for i := range sig {
			if d := complexDist(rec[i], sig[i]); d > maxErr {
				maxErr = d
			}
		}
		if maxErr >= 1e-13 {
			t.Fatalf("FFT1D/IFFT1D(%d) round-trip maxErr = %.3e >= 1e-13", n, maxErr)
		}
	}
}

func TestFFT2DRoundTripAndParseval(t *testing.T) {
	const rows, cols = 16, 32
	sig := make([]num.ComplexFloat, rows*cols)
	for r := 0; r < rows; r++ {
		for c := 0; c < cols; c++ {
			x := 2.0 * math.Pi * float64(r) / float64(rows)
			y := 2.0 * math.Pi * float64(c) / float64(cols)
			sig[r*cols+c] = num.ComplexFloat{
				Re: math.Cos(2*x)*math.Sin(3*y) + 0.3*math.Sin(x+y),
				Im: 0.4 * math.Cos(x-2*y),
			}
		}
	}

	spec, err := FFT2D(sig, rows, cols)
	if err != nil {
		t.Fatalf("FFT2D: %v", err)
	}
	perr, err := ParsevalError2D(sig, spec, rows, cols)
	if err != nil {
		t.Fatalf("ParsevalError2D: %v", err)
	}
	if perr >= 1e-12 {
		t.Fatalf("ParsevalError2D = %.3e >= 1e-12", perr)
	}

	rec, err := IFFT2D(spec, rows, cols)
	if err != nil {
		t.Fatalf("IFFT2D: %v", err)
	}
	maxErr := 0.0
	for i := range sig {
		if d := complexDist(rec[i], sig[i]); d > maxErr {
			maxErr = d
		}
	}
	if maxErr >= 1e-13 {
		t.Fatalf("FFT2D/IFFT2D round-trip maxErr = %.3e >= 1e-13", maxErr)
	}

	// Verify 2D impulse spectrum is constant 1.
	imp := make([]num.ComplexFloat, 8*4)
	imp[0] = num.ComplexFloat{Re: 1}
	ispec, err := FFT2D(imp, 8, 4)
	if err != nil {
		t.Fatalf("FFT2D impulse: %v", err)
	}
	for i, v := range ispec {
		if d := complexDist(v, num.ComplexFloat{Re: 1}); d > 1e-14 {
			t.Fatalf("2D impulse spec[%d] = %+v, want 1+0i", i, v)
		}
	}
}

func TestFFTSizeGuards(t *testing.T) {
	for _, bad := range []int{0, 3, 5, 6, 10, 12, 15} {
		x := make([]num.ComplexFloat, bad)
		_, err := FFT1D(x)
		assertErrCode(t, err, ErrFFTSize)
		_, err = IFFT1D(x)
		assertErrCode(t, err, ErrFFTSize)
		_, err = FFT1DReal(make([]float64, bad))
		assertErrCode(t, err, ErrFFTSize)
	}
	_, err := FFT2D(make([]num.ComplexFloat, 12), 3, 4)
	assertErrCode(t, err, ErrFFTSize)
	_, err = FFT2D(make([]num.ComplexFloat, 12), 4, 3)
	assertErrCode(t, err, ErrFFTSize)
	_, err = IFFT2D(make([]num.ComplexFloat, 24), 4, 6)
	assertErrCode(t, err, ErrFFTSize)
	_, err = FFT2D(make([]num.ComplexFloat, 10), 4, 4)
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = ParsevalError1D(make([]num.ComplexFloat, 4), make([]num.ComplexFloat, 8))
	assertErrCode(t, err, ErrShapeMismatch)
	_, err = ParsevalError2D(make([]num.ComplexFloat, 12), make([]num.ComplexFloat, 12), 3, 4)
	assertErrCode(t, err, ErrFFTSize)
}
