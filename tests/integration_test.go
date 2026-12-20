package tests

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"
)

var (
	buildOnce sync.Once
	builtBin  string
	buildErr  error
)

func repoRoot(tb testing.TB) string {
	tb.Helper()
	_, file, _, ok := runtime.Caller(0)
	if !ok {
		tb.Fatal("runtime.Caller failed")
	}
	dir := filepath.Dir(file)
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			tb.Fatalf("could not locate go.mod above %s", file)
		}
		dir = parent
	}
}

func buildNoetherBin(tb testing.TB) string {
	tb.Helper()
	buildOnce.Do(func() {
		if envBin := os.Getenv("NOETHER_BIN"); envBin != "" {
			if info, err := os.Stat(envBin); err == nil && !info.IsDir() {
				builtBin = envBin
				return
			}
		}
		root := repoRoot(tb)
		tmpDir, err := os.MkdirTemp("", "noether-tests-bin-*")
		if err != nil {
			buildErr = err
			return
		}
		binPath := filepath.Join(tmpDir, "noether")
		cmd := exec.Command("go", "build", "-o", binPath, "./cmd/noether")
		cmd.Dir = root
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
		out, err := cmd.CombinedOutput()
		if err != nil {
			buildErr = errors.New("go build ./cmd/noether failed: " + err.Error() + "\n" + string(out))
			return
		}
		builtBin = binPath
	})
	if buildErr != nil {
		tb.Fatalf("%v", buildErr)
	}
	return builtBin
}

type cmdResult struct {
	stdout   string
	stderr   string
	exitCode int
}

func runCLI(tb testing.TB, workDir string, timeout time.Duration, bin string, args ...string) cmdResult {
	tb.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), timeout)
	defer cancel()

	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = workDir
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()

	res := cmdResult{
		stdout: stdout.String(),
		stderr: stderr.String(),
	}
	if err == nil {
		return res
	}
	if errors.Is(ctx.Err(), context.DeadlineExceeded) {
		tb.Fatalf("command timed out after %s: %s %s\nstdout:\n%s\nstderr:\n%s",
			timeout, bin, strings.Join(args, " "), res.stdout, res.stderr)
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		res.exitCode = exitErr.ExitCode()
		return res
	}
	tb.Fatalf("failed to execute %s %s: %v", bin, strings.Join(args, " "), err)
	return res
}

type certHeader struct {
	Schema             string `json:"schema"`
	Lang               string `json:"lang"`
	SourceSHA256       string `json:"source_sha256"`
	OverallStatus      string `json:"overall_status"`
	KernelDigestSHA256 string `json:"kernel_digest_sha256"`
	Obligations        []struct {
		ID     string `json:"id"`
		Status string `json:"status"`
		Rule   string `json:"rule"`
	} `json:"obligations"`
}

func readAndValidateCert(t *testing.T, certPath string) certHeader {
	t.Helper()
	data, err := os.ReadFile(certPath)
	if err != nil {
		t.Fatalf("read cert %s: %v", certPath, err)
	}
	var ch certHeader
	if err := json.Unmarshal(data, &ch); err != nil {
		t.Fatalf("invalid cert JSON in %s: %v\ncontent:\n%s", certPath, err, string(data))
	}
	if ch.Schema != "cert/v1" {
		t.Errorf("cert %s: expected schema \"cert/v1\", got %q", certPath, ch.Schema)
	}
	if ch.KernelDigestSHA256 == "" {
		t.Errorf("cert %s: empty kernel_digest_sha256", certPath)
	}
	return ch
}

func TestCLISmoke(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	tmp := t.TempDir()

	smokeSrc := `module smoke

let x: Rat = 0.1 + 0.2
theorem exact_dec { 0.1 + 0.2 == 0.3 } by eq

test "exact decimal arithmetic" {
    assert(x == 0.3)
}
`
	smokeFile := filepath.Join(tmp, "smoke.noe")
	if err := os.WriteFile(smokeFile, []byte(smokeSrc), 0o644); err != nil {
		t.Fatalf("write smoke.noe: %v", err)
	}

	t.Run("check", func(t *testing.T) {
		res := runCLI(t, root, 30*time.Second, bin, "check", smokeFile)
		if res.exitCode != 0 {
			t.Fatalf("check failed (exit=%d)\nstdout:\n%s\nstderr:\n%s", res.exitCode, res.stdout, res.stderr)
		}
	})

	t.Run("run", func(t *testing.T) {
		res := runCLI(t, root, 30*time.Second, bin, "run", smokeFile)
		if res.exitCode != 0 {
			t.Fatalf("run failed (exit=%d)\nstdout:\n%s\nstderr:\n%s", res.exitCode, res.stdout, res.stderr)
		}
	})

	t.Run("ast", func(t *testing.T) {
		res := runCLI(t, root, 30*time.Second, bin, "ast", "--json", smokeFile)
		if res.exitCode != 0 {
			t.Fatalf("ast --json failed (exit=%d)\nstdout:\n%s\nstderr:\n%s", res.exitCode, res.stdout, res.stderr)
		}
		if !json.Valid([]byte(res.stdout)) {
			t.Fatalf("ast --json did not emit valid JSON:\n%s", res.stdout)
		}
	})

	t.Run("test", func(t *testing.T) {
		res := runCLI(t, root, 30*time.Second, bin, "test", smokeFile)
		if res.exitCode != 0 {
			t.Fatalf("test failed (exit=%d)\nstdout:\n%s\nstderr:\n%s", res.exitCode, res.stdout, res.stderr)
		}
	})

	t.Run("prove_and_verify_cert", func(t *testing.T) {
		certPath := filepath.Join(tmp, "smoke.cert.json")
		res := runCLI(t, root, 30*time.Second, bin, "prove", "--cert", certPath, smokeFile)
		if res.exitCode != 0 {
			t.Fatalf("prove failed (exit=%d)\nstdout:\n%s\nstderr:\n%s", res.exitCode, res.stdout, res.stderr)
		}
		readAndValidateCert(t, certPath)

		vres := runCLI(t, root, 30*time.Second, bin, "verify-cert", certPath)
		if vres.exitCode != 0 {
			t.Fatalf("verify-cert failed (exit=%d)\nstdout:\n%s\nstderr:\n%s", vres.exitCode, vres.stdout, vres.stderr)
		}
	})
}

func TestCLIUsageError(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	res := runCLI(t, root, 15*time.Second, bin, "definitely-not-a-subcommand")
	if res.exitCode != 2 {
		t.Fatalf("expected usage exit code 2, got %d\nstdout:\n%s\nstderr:\n%s", res.exitCode, res.stdout, res.stderr)
	}
}

func TestExamplesAndCerts(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	certDir := t.TempDir()

	demos := []struct {
		relPath         string
		expectCert      bool
		expectRefuted   bool
		expectProveExit int
	}{
		{"examples/01_collatz_sieve.noe", false, false, 0},
		{"examples/02_sos_and_quintic_root.noe", true, false, 0},
		{"examples/03_prime_cert_gaps.noe", true, false, 0},
		{"examples/04_kepler_symplectic.noe", false, false, 0},
		{"examples/05_noether_buckingham.noe", true, false, 2},
		{"examples/06_ramsey_r33_rup.noe", true, true, 1},
		{"examples/07_verified_bsearch.noe", false, false, 0},
	}

	for _, demo := range demos {
		demo := demo
		t.Run(filepath.Base(demo.relPath), func(t *testing.T) {
			fullPath := filepath.Join(root, demo.relPath)
			if _, err := os.Stat(fullPath); err != nil {
				t.Fatalf("required demo missing: %s (%v)", fullPath, err)
			}

			base := strings.TrimSuffix(filepath.Base(demo.relPath), ".noe")
			runCert := filepath.Join(certDir, base+".run.cert.json")
			runRes := runCLI(t, root, 120*time.Second, bin, "run", "--cert", runCert, fullPath)
			if runRes.exitCode != 0 {
				t.Fatalf("run %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
					demo.relPath, runRes.exitCode, runRes.stdout, runRes.stderr)
			}

			if info, err := os.Stat(runCert); err == nil && info.Size() > 0 {
				readAndValidateCert(t, runCert)
				vres := runCLI(t, root, 30*time.Second, bin, "verify-cert", runCert)
				if vres.exitCode != 0 {
					t.Fatalf("verify-cert %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
						runCert, vres.exitCode, vres.stdout, vres.stderr)
				}
			}

			if demo.expectCert {
				proveCert := filepath.Join(certDir, base+".prove.cert.json")
				pres := runCLI(t, root, 120*time.Second, bin, "prove", "--cert", proveCert, fullPath)
				if pres.exitCode != demo.expectProveExit {
					t.Fatalf("prove %s expected exit=%d, got %d\nstdout:\n%s\nstderr:\n%s",
						demo.relPath, demo.expectProveExit, pres.exitCode, pres.stdout, pres.stderr)
				}
				if demo.expectProveExit == 2 {
					combined := pres.stdout + "\n" + pres.stderr
					if !strings.Contains(combined, "E_VC_UNPROVED") && !strings.Contains(combined, "UNKNOWN") {
						t.Errorf("prove %s exit=2 expected E_VC_UNPROVED/UNKNOWN, got:\n%s", demo.relPath, combined)
					}
					return
				}
				ch := readAndValidateCert(t, proveCert)
				if len(ch.Obligations) == 0 {
					t.Errorf("prove %s emitted cert with 0 obligations", demo.relPath)
				}
				if demo.expectRefuted && ch.OverallStatus != "REFUTED" {
					t.Errorf("prove %s expected overall_status \"REFUTED\", got %q", demo.relPath, ch.OverallStatus)
				}
				vres := runCLI(t, root, 30*time.Second, bin, "verify-cert", proveCert)
				if vres.exitCode != 0 {
					t.Fatalf("verify-cert %s failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
						proveCert, vres.exitCode, vres.stdout, vres.stderr)
				}
			}
		})
	}
}
