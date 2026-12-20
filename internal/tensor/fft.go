package tensor

import (
	"fmt"
	"math"

	"noether/internal/num"
)

func isPow2(n int) bool {
	return n > 0 && (n&(n-1)) == 0
}

func checkFFTSize(op string, n int) error {
	if !isPow2(n) {
		return tensorErr(ErrFFTSize, fmt.Sprintf("%s: length %d must be a positive power of 2", op, n))
	}
	return nil
}

// fftInPlace runs an iterative radix-2 Cooley-Tukey FFT in place on buf.
// Caller must guarantee len(buf) is a positive power of 2.
// sign is -1 for forward FFT and +1 for inverse FFT (unscaled).
func fftInPlace(buf []num.ComplexFloat, sign float64) {
	n := len(buf)
	if n <= 1 {
		return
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

	// Reusable twiddle buffers avoid repeated trig calls across butterflies while
	// computing each angle directly to prevent cumulative phase drift.
	twRe := make([]float64, n>>1)
	twIm := make([]float64, n>>1)

	for size := 2; size <= n; size <<= 1 {
		half := size >> 1
		angleStep := sign * 2.0 * math.Pi / float64(size)
		for k := 0; k < half; k++ {
			twIm[k], twRe[k] = math.Sincos(angleStep * float64(k))
		}
		for start := 0; start < n; start += size {
			for k := 0; k < half; k++ {
				ei := start + k
				oi := ei + half
				u := buf[ei]
				o := buf[oi]
				wr, wi := twRe[k], twIm[k]
				vr := wr*o.Re - wi*o.Im
				vi := wr*o.Im + wi*o.Re
				buf[ei] = num.ComplexFloat{Re: u.Re + vr, Im: u.Im + vi}
				buf[oi] = num.ComplexFloat{Re: u.Re - vr, Im: u.Im - vi}
			}
		}
	}
}

// FFT1D computes the forward 1D radix-2 Cooley-Tukey discrete Fourier transform:
// X[k] = Σ_{j=0}^{N-1} x[j] * exp(-2πi*j*k/N).
// Returns E_FFT_SIZE if len(x) is not a positive power of 2.
func FFT1D(x []num.ComplexFloat) ([]num.ComplexFloat, error) {
	if err := checkFFTSize("FFT1D", len(x)); err != nil {
		return nil, err
	}
	out := make([]num.ComplexFloat, len(x))
	copy(out, x)
	fftInPlace(out, -1)
	return out, nil
}

// IFFT1D computes the inverse 1D radix-2 Cooley-Tukey discrete Fourier transform:
// x[j] = (1/N) * Σ_{k=0}^{N-1} X[k] * exp(+2πi*j*k/N).
// Returns E_FFT_SIZE if len(X) is not a positive power of 2.
func IFFT1D(X []num.ComplexFloat) ([]num.ComplexFloat, error) {
	if err := checkFFTSize("IFFT1D", len(X)); err != nil {
		return nil, err
	}
	out := make([]num.ComplexFloat, len(X))
	copy(out, X)
	fftInPlace(out, +1)
	invN := 1.0 / float64(len(out))
	for i := range out {
		out[i].Re *= invN
		out[i].Im *= invN
	}
	return out, nil
}

// FFT1DReal computes the forward 1D FFT of a real-valued slice.
// Returns E_FFT_SIZE if len(x) is not a positive power of 2.
func FFT1DReal(x []float64) ([]num.ComplexFloat, error) {
	if err := checkFFTSize("FFT1DReal", len(x)); err != nil {
		return nil, err
	}
	out := make([]num.ComplexFloat, len(x))
	for i, v := range x {
		out[i] = num.ComplexFloat{Re: v}
	}
	fftInPlace(out, -1)
	return out, nil
}

func fft2DWithSign(src []num.ComplexFloat, rows, cols int, sign float64, op string) ([]num.ComplexFloat, error) {
	if err := checkFFTSize(op+" rows", rows); err != nil {
		return nil, err
	}
	if err := checkFFTSize(op+" cols", cols); err != nil {
		return nil, err
	}
	if rows > math.MaxInt/cols {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("%s: dimensions %dx%d overflow int", op, rows, cols))
	}
	total := rows * cols
	if len(src) != total {
		return nil, tensorErr(ErrShapeMismatch, fmt.Sprintf("%s: data length %d does not match %dx%d (%d)", op, len(src), rows, cols, total))
	}
	out := make([]num.ComplexFloat, total)
	copy(out, src)

	// Transform each row in place.
	for r := 0; r < rows; r++ {
		fftInPlace(out[r*cols:(r+1)*cols], sign)
	}
	// Transform each column using a single reusable scratch buffer.
	colBuf := make([]num.ComplexFloat, rows)
	for c := 0; c < cols; c++ {
		for r := 0; r < rows; r++ {
			colBuf[r] = out[r*cols+c]
		}
		fftInPlace(colBuf, sign)
		for r := 0; r < rows; r++ {
			out[r*cols+c] = colBuf[r]
		}
	}
	return out, nil
}

// FFT2D computes the forward 2D radix-2 Cooley-Tukey FFT on a flat row-major
// rows×cols slice of complex floats. Both rows and cols must be positive powers of 2.
func FFT2D(x []num.ComplexFloat, rows, cols int) ([]num.ComplexFloat, error) {
	return fft2DWithSign(x, rows, cols, -1, "FFT2D")
}

// IFFT2D computes the inverse 2D radix-2 Cooley-Tukey FFT on a flat row-major
// rows×cols slice of complex floats, normalized by 1/(rows*cols).
func IFFT2D(X []num.ComplexFloat, rows, cols int) ([]num.ComplexFloat, error) {
	out, err := fft2DWithSign(X, rows, cols, +1, "IFFT2D")
	if err != nil {
		return nil, err
	}
	invN := 1.0 / float64(rows*cols)
	for i := range out {
		out[i].Re *= invN
		out[i].Im *= invN
	}
	return out, nil
}

func complexEnergy(x []num.ComplexFloat) float64 {
	var sum, c float64
	for _, z := range x {
		e := z.Re*z.Re + z.Im*z.Im
		t := sum + e
		if math.Abs(sum) >= math.Abs(e) {
			c += (sum - t) + e
		} else {
			c += (e - t) + sum
		}
		sum = t
	}
	return sum + c
}

// ParsevalError1D returns |Σ|x|² - (1/N)Σ|X|²| for a 1D signal and its spectrum.
func ParsevalError1D(x, X []num.ComplexFloat) (float64, error) {
	if len(x) != len(X) {
		return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("ParsevalError1D: length mismatch %d vs %d", len(x), len(X)))
	}
	if err := checkFFTSize("ParsevalError1D", len(x)); err != nil {
		return 0, err
	}
	ex := complexEnergy(x)
	eX := complexEnergy(X) / float64(len(x))
	return math.Abs(ex - eX), nil
}

// ParsevalError2D returns |Σ|x|² - (1/(rows*cols))Σ|X|²| for a flat row-major
// 2D signal and its spectrum.
func ParsevalError2D(x, X []num.ComplexFloat, rows, cols int) (float64, error) {
	if err := checkFFTSize("ParsevalError2D rows", rows); err != nil {
		return 0, err
	}
	if err := checkFFTSize("ParsevalError2D cols", cols); err != nil {
		return 0, err
	}
	if rows > math.MaxInt/cols {
		return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("ParsevalError2D: dimensions %dx%d overflow int", rows, cols))
	}
	total := rows * cols
	if len(x) != total || len(X) != total {
		return 0, tensorErr(ErrShapeMismatch, fmt.Sprintf("ParsevalError2D: lengths %d and %d must both equal %dx%d (%d)", len(x), len(X), rows, cols, total))
	}
	ex := complexEnergy(x)
	eX := complexEnergy(X) / float64(total)
	return math.Abs(ex - eX), nil
}
