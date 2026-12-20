package pde

import (
	"fmt"
	"math"
	"noether/internal/diag"
)

func isPow2(n int) bool {
	return n > 0 && (n&(n-1)) == 0
}

// fft1D computes the in-place iterative radix-2 Cooley-Tukey FFT (or IFFT when inverse is true).
// Requires len(buf) to be a power of 2; otherwise returns E_FFT_SIZE.
func fft1D(buf []complex128, inverse bool) error {
	n := len(buf)
	if !isPow2(n) {
		return &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:        "E_FFT_SIZE",
				Severity:    "error",
				Message:     fmt.Sprintf("FFT length must be a positive power of 2, got %d", n),
				ProofStatus: "REFUTED",
			},
		}
	}
	if n == 1 {
		return nil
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
		ang := sign / float64(size)
		wStep := complex(math.Cos(ang), math.Sin(ang))
		for start := 0; start < n; start += size {
			w := complex(1.0, 0.0)
			for k := 0; k < half; k++ {
				u := buf[start+k]
				v := buf[start+k+half] * w
				buf[start+k] = u + v
				buf[start+k+half] = u - v
				w *= wStep
			}
		}
	}

	if inverse {
		invN := 1.0 / float64(n)
		for i := range buf {
			buf[i] *= complex(invN, 0)
		}
	}
	return nil
}

// fft2D computes the in-place 2D FFT (or IFFT) on a row-major n x n array.
// Indexing convention: data[i*n + j] corresponds to (x_i, y_j), so after a
// forward transform spec[i*n + j] corresponds to wavenumber (kx_i, ky_j).
func fft2D(data []complex128, n int, inverse bool) error {
	if !isPow2(n) {
		return &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:        "E_FFT_SIZE",
				Severity:    "error",
				Message:     fmt.Sprintf("2D FFT grid size must be a positive power of 2, got %d", n),
				ProofStatus: "REFUTED",
			},
		}
	}
	if len(data) != n*n {
		return &diag.RuntimeError{
			Diag: diag.Diagnostic{
				Code:        "E_FFT_SIZE",
				Severity:    "error",
				Message:     fmt.Sprintf("2D FFT buffer length %d does not match %d*%d", len(data), n, n),
				ProofStatus: "REFUTED",
			},
		}
	}

	// Transform along rows (y / second axis).
	for i := 0; i < n; i++ {
		if err := fft1D(data[i*n:(i+1)*n], inverse); err != nil {
			return err
		}
	}

	// Transform along columns (x / first axis).
	col := make([]complex128, n)
	for j := 0; j < n; j++ {
		for i := 0; i < n; i++ {
			col[i] = data[i*n+j]
		}
		if err := fft1D(col, inverse); err != nil {
			return err
		}
		for i := 0; i < n; i++ {
			data[i*n+j] = col[i]
		}
	}
	return nil
}
