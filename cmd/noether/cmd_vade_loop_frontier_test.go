package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

func TestVADELoopFrontierCLI(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean binary not found in PATH; skipping live CLI loop-frontier test")
	}

	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"loop-frontier",
			"--subject=" + subjectRoot,
			"--collatz-bits=16",
			"--verify-lean=true",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("loop-frontier --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.LoopFrontierReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal loop-frontier json: %v\nstdout:\n%s", err, out)
	}
	if !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty || !rep.GrowOriginalUntouched {
		t.Fatalf("invariant failure: gates=%v honesty=%v untouched=%v",
			rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty, rep.GrowOriginalUntouched)
	}
	if !rep.GoldbachSubstrateVerified || !rep.TwinPrimeSubstrateVerified ||
		!rep.LegendreSubstrateVerified || !rep.SophieGermainSubstrateVerified {
		t.Fatalf("substrate frontier failure: goldbach=%v twin=%v legendre=%v sophie=%v",
			rep.GoldbachSubstrateVerified, rep.TwinPrimeSubstrateVerified,
			rep.LegendreSubstrateVerified, rep.SophieGermainSubstrateVerified)
	}
	if rep.ErdosStrausDeepTower == nil || rep.ErdosStrausDeepTower.Density <= 0.999 || !rep.ErdosStrausDeepTower.LeanVerified {
		t.Fatalf("unexpected ErdosStrausDeepTower: %+v", rep.ErdosStrausDeepTower)
	}
	if rep.CollatzBits16 == nil || rep.CollatzBits16.ContractingCount != 63422 || rep.CollatzBits16.Modulus != 65536 {
		t.Fatalf("unexpected CollatzBits16: %+v", rep.CollatzBits16)
	}
	if len(rep.ExportedLoopFiles) != 5 {
		t.Fatalf("expected 5 exported loop files, got %d", len(rep.ExportedLoopFiles))
	}
	for _, k := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard", "goldbach", "twin_primes", "legendre"} {
		if rep.OpenConjectureStatuses[k] != "OPEN_UNSOLVED" {
			t.Fatalf("unexpected status for %q: %q", k, rep.OpenConjectureStatuses[k])
		}
	}
	if _, err := os.Stat(rep.GrowDashboardPath); err != nil {
		t.Fatalf("missing dashboard html: %v", err)
	}
	if _, err := os.Stat(rep.ManifestPath); err != nil {
		t.Fatalf("missing manifest json: %v", err)
	}
	if _, err := os.Stat(rep.ReportMDPath); err != nil {
		t.Fatalf("missing report md: %v", err)
	}
}

func TestVADELoopFrontierInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"loop-frontier", "--collatz-bits=0"}); code != 2 {
		t.Fatalf("loop-frontier --collatz-bits=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"loop-frontier", "--collatz-bits=17"}); code != 2 {
		t.Fatalf("loop-frontier --collatz-bits=17 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"loop-frontier", "--primes=notanumber"}); code != 2 {
		t.Fatalf("loop-frontier --primes=notanumber exit=%d, want 2", code)
	}

	origStderr := os.Stderr
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	_ = w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = io.Copy(&buf, r)
	_ = r.Close()
	if code != 0 || !strings.Contains(buf.String(), "loop-frontier") {
		t.Fatalf("expected loop-frontier in vade help output (code=%d)", code)
	}
}
