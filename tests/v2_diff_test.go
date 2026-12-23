package tests

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"
)

var (
	timingLineRe = regexp.MustCompile(`(?i)^[ \t]*(elapsed|wall[-_ ]?time|timing|runtime)[ \t]*[:=].*\b(ns|µs|us|ms|s)\b`)
	stepsCountRe = regexp.MustCompile(`\bsteps:\s*\d+\b`)
	mapLitRe     = regexp.MustCompile(`#\{([^{}]*)\}`)
	diagCodeRe   = regexp.MustCompile(`\b(E_[A-Z0-9_]+)\b`)
)

func sortFlatMapEntries(match string) string {
	inner := strings.TrimSpace(match[2 : len(match)-1])
	if inner == "" {
		return match
	}
	parts := strings.Split(inner, ",")
	for i := range parts {
		parts[i] = strings.TrimSpace(parts[i])
	}
	slices.Sort(parts)
	return "#{ " + strings.Join(parts, ", ") + " }"
}

func normalizeStdout(raw string) string {
	s := strings.ReplaceAll(raw, "\r\n", "\n")
	lines := strings.Split(s, "\n")
	out := make([]string, 0, len(lines))
	for _, line := range lines {
		if timingLineRe.MatchString(line) {
			continue
		}
		line = stepsCountRe.ReplaceAllString(line, "steps: <STEPS>")
		line = mapLitRe.ReplaceAllStringFunc(line, sortFlatMapEntries)
		out = append(out, line)
	}
	return strings.Join(out, "\n")
}

func primaryDiagCode(res cmdResult) string {
	for _, raw := range []string{res.stdout, res.stderr} {
		if diags, ok := parseDiagnostics(raw); ok {
			for _, d := range diags {
				if d.Code != "" {
					return d.Code
				}
			}
		}
	}
	for _, raw := range []string{res.stdout, res.stderr} {
		if m := diagCodeRe.FindStringSubmatch(raw); len(m) > 1 {
			return m[1]
		}
	}
	return ""
}

type parityCert struct {
	Schema             string          `json:"schema"`
	Lang               string          `json:"lang"`
	SourceSHA256       string          `json:"source_sha256"`
	OverallStatus      string          `json:"overall_status"`
	KernelDigestSHA256 string          `json:"kernel_digest_sha256"`
	Obligations        json.RawMessage `json:"obligations"`
}

func canonicalJSONBytes(t *testing.T, raw json.RawMessage) []byte {
	t.Helper()
	if len(bytes.TrimSpace(raw)) == 0 {
		return nil
	}
	var v any
	if err := json.Unmarshal(raw, &v); err != nil {
		t.Fatalf("invalid obligations JSON: %v", err)
	}
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatalf("re-marshal canonical JSON: %v", err)
	}
	return b
}

func assertCertParity(t *testing.T, label, vmCertPath, treeCertPath string) {
	t.Helper()
	vmData, vmErr := os.ReadFile(vmCertPath)
	treeData, treeErr := os.ReadFile(treeCertPath)

	vmHas := vmErr == nil && len(bytes.TrimSpace(vmData)) > 0
	treeHas := treeErr == nil && len(bytes.TrimSpace(treeData)) > 0
	if !vmHas && !treeHas {
		return
	}
	if vmHas != treeHas {
		t.Fatalf("%s: cert presence mismatch (vm=%v, tree=%v)", label, vmHas, treeHas)
	}

	var vmCert, treeCert parityCert
	if err := json.Unmarshal(vmData, &vmCert); err != nil {
		t.Fatalf("%s: invalid VM cert JSON: %v", label, err)
	}
	if err := json.Unmarshal(treeData, &treeCert); err != nil {
		t.Fatalf("%s: invalid tree cert JSON: %v", label, err)
	}

	if vmCert.Schema != treeCert.Schema {
		t.Errorf("%s: cert schema mismatch: vm=%q tree=%q", label, vmCert.Schema, treeCert.Schema)
	}
	if vmCert.Lang != treeCert.Lang {
		t.Errorf("%s: cert lang mismatch: vm=%q tree=%q", label, vmCert.Lang, treeCert.Lang)
	}
	if vmCert.SourceSHA256 != treeCert.SourceSHA256 {
		t.Errorf("%s: cert source_sha256 mismatch: vm=%q tree=%q", label, vmCert.SourceSHA256, treeCert.SourceSHA256)
	}
	if vmCert.OverallStatus != treeCert.OverallStatus {
		t.Errorf("%s: cert overall_status mismatch: vm=%q tree=%q", label, vmCert.OverallStatus, treeCert.OverallStatus)
	}
	if vmCert.KernelDigestSHA256 != treeCert.KernelDigestSHA256 {
		t.Errorf("%s: cert kernel_digest_sha256 mismatch: vm=%q tree=%q", label, vmCert.KernelDigestSHA256, treeCert.KernelDigestSHA256)
	}

	vmObs := canonicalJSONBytes(t, vmCert.Obligations)
	treeObs := canonicalJSONBytes(t, treeCert.Obligations)
	if !bytes.Equal(vmObs, treeObs) {
		t.Errorf("%s: cert obligations mismatch\nvm:   %s\ntree: %s", label, vmObs, treeObs)
	}
}

func listNoeFiles(t *testing.T, dir string, exclude ...string) []string {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("read dir %s: %v", dir, err)
	}
	var out []string
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".noe") {
			continue
		}
		if slices.Contains(exclude, e.Name()) {
			continue
		}
		out = append(out, filepath.Join(dir, e.Name()))
	}
	slices.Sort(out)
	return out
}

func runDiffPair(t *testing.T, bin, root, certDir, file string, checkCert bool) {
	t.Helper()
	base := filepath.Base(file)
	vmCert := filepath.Join(certDir, base+".vm.cert.json")
	treeCert := filepath.Join(certDir, base+".tree.cert.json")

	vmArgs := []string{"run", "--engine=vm"}
	treeArgs := []string{"run", "--engine=tree"}
	if checkCert {
		vmArgs = append(vmArgs, "--cert", vmCert)
		treeArgs = append(treeArgs, "--cert", treeCert)
	} else {
		vmArgs = append(vmArgs, "--json")
		treeArgs = append(treeArgs, "--json")
	}
	vmArgs = append(vmArgs, file)
	treeArgs = append(treeArgs, file)

	vmRes := runCLI(t, root, 120*time.Second, bin, vmArgs...)
	treeRes := runCLI(t, root, 120*time.Second, bin, treeArgs...)

	if vmRes.exitCode != treeRes.exitCode {
		t.Fatalf("%s: exit code mismatch: vm=%d tree=%d\n--- vm stdout ---\n%s\n--- vm stderr ---\n%s\n--- tree stdout ---\n%s\n--- tree stderr ---\n%s",
			base, vmRes.exitCode, treeRes.exitCode, vmRes.stdout, vmRes.stderr, treeRes.stdout, treeRes.stderr)
	}

	if checkCert {
		vmOut := normalizeStdout(vmRes.stdout)
		treeOut := normalizeStdout(treeRes.stdout)
		if vmOut != treeOut {
			t.Errorf("%s: stdout mismatch between --engine=vm and --engine=tree\n--- vm ---\n%s\n--- tree ---\n%s",
				base, vmOut, treeOut)
		}
		assertCertParity(t, base, vmCert, treeCert)
		return
	}

	// For failing fixtures, assert matching primary diagnostic code.
	vmCode := primaryDiagCode(vmRes)
	treeCode := primaryDiagCode(treeRes)
	if vmCode != treeCode {
		t.Errorf("%s: primary diagnostic code mismatch: vm=%q tree=%q\n--- vm ---\n%s\n%s\n--- tree ---\n%s\n%s",
			base, vmCode, treeCode, vmRes.stdout, vmRes.stderr, treeRes.stdout, treeRes.stderr)
	}
}

func TestVMDiffParity(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	certDir := t.TempDir()

	t.Run("demos", func(t *testing.T) {
		demos := listNoeFiles(t, filepath.Join(root, "examples"))
		if len(demos) < 13 {
			t.Fatalf("expected all 13 demo files in examples/, found %d", len(demos))
		}
		for _, demo := range demos {
			demo := demo
			t.Run(filepath.Base(demo), func(t *testing.T) {
				runDiffPair(t, bin, root, certDir, demo, true)
			})
		}
	})

	t.Run("pass", func(t *testing.T) {
		files := listNoeFiles(t, filepath.Join(root, "testdata", "pass"))
		if len(files) == 0 {
			t.Fatalf("no .noe fixtures found in testdata/pass")
		}
		for _, f := range files {
			f := f
			t.Run(filepath.Base(f), func(t *testing.T) {
				runDiffPair(t, bin, root, certDir, f, true)
			})
		}
	})

	t.Run("fail", func(t *testing.T) {
		files := listNoeFiles(t, filepath.Join(root, "testdata", "fail"), "06_import_cycle_b.noe")
		if len(files) == 0 {
			t.Fatalf("no .noe fixtures found in testdata/fail")
		}
		for _, f := range files {
			f := f
			// Sandbox-escape fixtures are NEVER executed on the host by the diff harness (plot_svg
			// really writes /tmp/noether-should-never-exist.svg); soundness_test.go checks them
			// through the sandboxed verify-ai path (E_SANDBOX_DENIED) instead.
			if strings.HasPrefix(filepath.Base(f), "14_sandbox_escape_") || strings.HasPrefix(filepath.Base(f), "14b_sandbox_escape_") {
				continue
			}
			t.Run(filepath.Base(f), func(t *testing.T) {
				runDiffPair(t, bin, root, certDir, f, false)
			})
		}
	})
}

func parProgramSource(workers int) string {
	return fmt.Sprintf(`module par_det_test

let xs = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
let mapped = par_map(xs, |x: Int| x * x + 1, %d)
let filtered = par_filter(xs, |x: Int| x %% 3 == 0, %d)
let reduced = par_reduce(mapped, 0, |a: Int, b: Int| a + b, %d)
let ranged = par_range(1, 101, |i: Int| i * i, %d)
let ranged_sum = par_reduce(ranged, 0, |a: Int, b: Int| a + b, %d)

assert_eq(reduced, 4924)
assert_eq(ranged_sum, 338350)
println(mapped)
println(filtered)
println(reduced)
println(ranged_sum)
`, workers, workers, workers, workers, workers)
}

func TestParallelDeterminismAndSafety(t *testing.T) {
	bin := buildNoetherBin(t)
	root := repoRoot(t)
	tmp := t.TempDir()

	w1File := filepath.Join(tmp, "par_w1.noe")
	w4File := filepath.Join(tmp, "par_w4.noe")
	if err := os.WriteFile(w1File, []byte(parProgramSource(1)), 0o644); err != nil {
		t.Fatalf("write %s: %v", w1File, err)
	}
	if err := os.WriteFile(w4File, []byte(parProgramSource(4)), 0o644); err != nil {
		t.Fatalf("write %s: %v", w4File, err)
	}

	outputs := make(map[string]string)
	for _, engine := range []string{"vm", "tree"} {
		engine := engine
		t.Run("determinism/"+engine, func(t *testing.T) {
			r1 := runCLI(t, root, 60*time.Second, bin, "run", "--engine="+engine, w1File)
			if r1.exitCode != 0 {
				t.Fatalf("engine=%s workers=1 failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
					engine, r1.exitCode, r1.stdout, r1.stderr)
			}
			r4 := runCLI(t, root, 60*time.Second, bin, "run", "--engine="+engine, w4File)
			if r4.exitCode != 0 {
				t.Fatalf("engine=%s workers=4 failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
					engine, r4.exitCode, r4.stdout, r4.stderr)
			}
			if r1.stdout != r4.stdout {
				t.Fatalf("engine=%s non-deterministic output between workers=1 and workers=4\n--- w=1 ---\n%s\n--- w=4 ---\n%s",
					engine, r1.stdout, r4.stdout)
			}
			outputs[engine] = r1.stdout
		})
	}
	if vmOut, ok1 := outputs["vm"]; ok1 {
		if treeOut, ok2 := outputs["tree"]; ok2 && vmOut != treeOut {
			t.Errorf("parallel output mismatch between vm and tree\n--- vm ---\n%s\n--- tree ---\n%s", vmOut, treeOut)
		}
	}

	t.Run("mutable_capture_rejected", func(t *testing.T) {
		badSrc := `module par_mut_capture

let mut acc: Int = 0
let _ = par_map([1, 2, 3, 4], |x: Int| {
    acc = acc + x
    x
}, 2)
`
		badFile := filepath.Join(tmp, "par_mut_capture.noe")
		if err := os.WriteFile(badFile, []byte(badSrc), 0o644); err != nil {
			t.Fatalf("write %s: %v", badFile, err)
		}
		res := runCLI(t, root, 30*time.Second, bin, "check", "--json", badFile)
		if res.exitCode == 0 {
			t.Fatalf("expected check to reject mutable capture with E_PAR_MUTABLE_CAPTURE, got exit=0\nstdout:\n%s\nstderr:\n%s",
				res.stdout, res.stderr)
		}
		combined := res.stdout + "\n" + res.stderr
		if !strings.Contains(combined, "E_PAR_MUTABLE_CAPTURE") {
			t.Fatalf("expected E_PAR_MUTABLE_CAPTURE, got exit=%d:\n%s", res.exitCode, combined)
		}
	})
}

func benchCLIWithEngine(b *testing.B, bin, root, file, engine string) {
	b.Helper()
	args := []string{"run", "--engine=" + engine, file}
	warm := runCLI(b, root, 120*time.Second, bin, args...)
	if warm.exitCode != 0 {
		b.Fatalf("warm-up run (%s, engine=%s) failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
			filepath.Base(file), engine, warm.exitCode, warm.stdout, warm.stderr)
	}
	b.ResetTimer()
	start := time.Now()
	for range b.N {
		res := runCLI(b, root, 120*time.Second, bin, args...)
		if res.exitCode != 0 {
			b.Fatalf("bench run (%s, engine=%s) failed (exit=%d)\nstdout:\n%s\nstderr:\n%s",
				filepath.Base(file), engine, res.exitCode, res.stdout, res.stderr)
		}
	}
	elapsed := time.Since(start)
	b.ReportMetric(float64(elapsed.Microseconds())/1000.0/float64(b.N), "ms/run")
}

func parBenchSource(workers int) string {
	return fmt.Sprintf(`module par_bench

fn c_steps(n0: Int) -> Int {
    let mut n = n0
    let mut steps = 0
    while n > 1 {
        if n %% 2 == 0 {
            n = idiv(n, 2)
        } else {
            n = 3 * n + 1
        }
        steps = steps + 1
    }
    return steps
}

let counts = par_range(1, 2001, |i: Int| c_steps(i), %d)
let total = par_reduce(counts, 0, |a: Int, b: Int| a + b, %d)
println(total)
`, workers, workers)
}

func BenchmarkV2EngineComparison(b *testing.B) {
	bin := buildNoetherBin(b)
	root := repoRoot(b)
	tmp := b.TempDir()

	tightSrc := `module tight_loop_bench

fn sum_loop(n: Int) -> Int {
    let mut i = 1
    let mut acc = 0
    while i <= n {
        acc = acc + i * 3 - (i % 7)
        i = i + 1
    }
    return acc
}

println(sum_loop(50000))
`
	tightFile := filepath.Join(tmp, "tight_loop.noe")
	if err := os.WriteFile(tightFile, []byte(tightSrc), 0o644); err != nil {
		b.Fatalf("write tight_loop.noe: %v", err)
	}

	targets := []struct {
		name string
		path string
	}{
		{"tight_loop", tightFile},
		{"collatz", filepath.Join(root, "examples", "01_collatz_sieve.noe")},
		{"kepler", filepath.Join(root, "examples", "04_kepler_symplectic.noe")},
		{"ramsey_r33", filepath.Join(root, "examples", "06_ramsey_r33_rup.noe")},
		{"ns2d", filepath.Join(root, "examples", "11_navier_stokes_2d_vortex.noe")},
	}

	for _, target := range targets {
		target := target
		for _, engine := range []string{"tree", "vm"} {
			engine := engine
			b.Run(target.name+"/"+engine, func(b *testing.B) {
				if _, err := os.Stat(target.path); err != nil {
					b.Skipf("benchmark target not present yet: %s", target.path)
				}
				benchCLIWithEngine(b, bin, root, target.path, engine)
			})
		}
	}

	for _, workers := range []int{1, 4} {
		workers := workers
		parFile := filepath.Join(tmp, fmt.Sprintf("par_bench_w%d.noe", workers))
		if err := os.WriteFile(parFile, []byte(parBenchSource(workers)), 0o644); err != nil {
			b.Fatalf("write %s: %v", parFile, err)
		}
		for _, engine := range []string{"tree", "vm"} {
			engine := engine
			b.Run(fmt.Sprintf("par_collatz_w%d/%s", workers, engine), func(b *testing.B) {
				benchCLIWithEngine(b, bin, root, parFile, engine)
			})
		}
	}
}
