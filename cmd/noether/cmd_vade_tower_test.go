package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

func TestVADEPrimeTowerLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"prime-tower",
			"--subject=" + subjectRoot,
			"--collatz-bits=15",
			"--verify-lean=true",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("prime-tower --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.MultiFrontierTowerReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal prime-tower json: %v\nstdout:\n%s", err, out)
	}
	if !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty || !rep.GrowOriginalUntouched {
		t.Fatalf("invariant failure: gates=%v honesty=%v untouched=%v",
			rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty, rep.GrowOriginalUntouched)
	}
	if !rep.BealSubstrateVerified || !rep.OddPerfectSubstrateVerified || !rep.BrocardSubstrateVerified {
		t.Fatalf("substrate frontier verification failure: beal=%v odd_perfect=%v brocard=%v",
			rep.BealSubstrateVerified, rep.OddPerfectSubstrateVerified, rep.BrocardSubstrateVerified)
	}
	if rep.ErdosStrausTower == nil || rep.ErdosStrausTower.Density <= 0.998 || !rep.ErdosStrausTower.LeanVerified {
		t.Fatalf("unexpected ErdosStrausTower: %+v", rep.ErdosStrausTower)
	}
	if rep.CollatzBits15 == nil || rep.CollatzBits15.ContractingCount != 31473 || rep.CollatzBits15.Modulus != 32768 {
		t.Fatalf("unexpected CollatzBits15: %+v", rep.CollatzBits15)
	}
	for _, k := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard"} {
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

func TestVADEPrimeTowerInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"prime-tower", "--collatz-bits=0"}); code != 2 {
		t.Fatalf("prime-tower --collatz-bits=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"prime-tower", "--collatz-bits=17"}); code != 2 {
		t.Fatalf("prime-tower --collatz-bits=17 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"prime-tower", "--primes=notanumber"}); code != 2 {
		t.Fatalf("prime-tower --primes=notanumber exit=%d, want 2", code)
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
	if code != 0 || !strings.Contains(buf.String(), "prime-tower") {
		t.Fatalf("expected prime-tower in vade help output (code=%d)", code)
	}
}
