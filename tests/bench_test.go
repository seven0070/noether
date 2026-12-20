package tests

import (
	"os"
	"path/filepath"
	"testing"
	"time"
)

func benchExample(b *testing.B, relPath string) {
	bin := buildNoetherBin(b)
	root := repoRoot(b)
	fullPath := filepath.Join(root, relPath)
	if _, err := os.Stat(fullPath); err != nil {
		b.Fatalf("benchmark example missing: %s (%v)", fullPath, err)
	}

	// Warm-up check to verify the demo exits cleanly before timing.
	warm := runCLI(b, root, 120*time.Second, bin, "run", fullPath)
	if warm.exitCode != 0 {
		b.Fatalf("warm-up run %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
			relPath, warm.exitCode, warm.stdout, warm.stderr)
	}

	b.ResetTimer()
	start := time.Now()
	for range b.N {
		res := runCLI(b, root, 120*time.Second, bin, "run", fullPath)
		if res.exitCode != 0 {
			b.Fatalf("benchmark run %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
				relPath, res.exitCode, res.stdout, res.stderr)
		}
	}
	elapsed := time.Since(start)
	b.ReportMetric(float64(elapsed.Microseconds())/1000.0/float64(b.N), "ms/run")
}

func BenchmarkCollatzSieve(b *testing.B) {
	benchExample(b, "examples/01_collatz_sieve.noe")
}

func BenchmarkSOSAndQuinticRoot(b *testing.B) {
	benchExample(b, "examples/02_sos_and_quintic_root.noe")
}

func BenchmarkKeplerSymplectic(b *testing.B) {
	benchExample(b, "examples/04_kepler_symplectic.noe")
}

func BenchmarkRamseyR33RUP(b *testing.B) {
	benchExample(b, "examples/06_ramsey_r33_rup.noe")
}

func BenchmarkRamseyVerifyCert(b *testing.B) {
	bin := buildNoetherBin(b)
	root := repoRoot(b)
	fullPath := filepath.Join(root, "examples/06_ramsey_r33_rup.noe")
	if _, err := os.Stat(fullPath); err != nil {
		b.Fatalf("benchmark example missing: %s (%v)", fullPath, err)
	}

	certPath := filepath.Join(b.TempDir(), "ramsey_r33.cert.json")
	gen := runCLI(b, root, 120*time.Second, bin, "prove", "--cert", certPath, fullPath)
	if gen.exitCode != 1 {
		b.Fatalf("prove %s expected exit=1 (overall_status REFUTED), got %d\nstdout:\n%s\nstderr:\n%s",
			fullPath, gen.exitCode, gen.stdout, gen.stderr)
	}
	info, err := os.Stat(certPath)
	if err != nil || info.Size() == 0 {
		b.Fatalf("expected non-empty cert at %s (err=%v)", certPath, err)
	}
	check := runCLI(b, root, 30*time.Second, bin, "verify-cert", certPath)
	if check.exitCode != 0 {
		b.Fatalf("pre-benchmark verify-cert %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
			certPath, check.exitCode, check.stdout, check.stderr)
	}

	b.ResetTimer()
	start := time.Now()
	for range b.N {
		res := runCLI(b, root, 30*time.Second, bin, "verify-cert", certPath)
		if res.exitCode != 0 {
			b.Fatalf("verify-cert %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
				certPath, res.exitCode, res.stdout, res.stderr)
		}
	}
	elapsed := time.Since(start)
	b.ReportMetric(float64(info.Size()), "cert_bytes")
	b.ReportMetric(float64(elapsed.Microseconds())/1000.0/float64(b.N), "ms/verify")
}
