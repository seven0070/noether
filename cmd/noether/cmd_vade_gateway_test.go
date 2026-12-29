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

func TestVADEChamberGatewayPhase4DemoCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"chamber-gateway",
			"--run-phase4-demo",
			"--subject=" + subjectRoot,
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("chamber-gateway --run-phase4-demo --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.ChamberPhase4DemoReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal chamber-gateway json: %v\nstdout:\n%s", err, out)
	}
	if rep.Phase != string(vade.ChamberPhaseLiveNoether) {
		t.Fatalf("phase=%q, want %q", rep.Phase, vade.ChamberPhaseLiveNoether)
	}
	if !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty || !rep.SubjectUntouched {
		t.Fatalf("safety invariant failure: all_gates=%v honesty=%v untouched=%v",
			rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty, rep.SubjectUntouched)
	}
	if rep.EdictsCount != 6 || !rep.UnauthBlocked401 || !rep.PublishApprovalBlocked403 {
		t.Fatalf("gateway security gates failed: edicts=%d 401=%v 403=%v",
			rep.EdictsCount, rep.UnauthBlocked401, rep.PublishApprovalBlocked403)
	}
	if !rep.FermatMersenneVerified || !rep.SorryTrapRejected || !rep.LedgerIntact || !rep.TamperCheckDetected {
		t.Fatalf("specialist/ledger invariant failed: fermat=%v sorry=%v intact=%v tamper=%v",
			rep.FermatMersenneVerified, rep.SorryTrapRejected, rep.LedgerIntact, rep.TamperCheckDetected)
	}
	for _, k := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard", "goldbach", "twin_primes", "legendre", "fermat_primes", "mersenne_primes"} {
		if rep.OpenConjectureStatuses[k] != "OPEN_UNSOLVED" {
			t.Fatalf("unexpected status for %q: %q", k, rep.OpenConjectureStatuses[k])
		}
	}
	if _, err := os.Stat(filepath.Join(outDir, "chamber_phase4_report.json")); err != nil {
		t.Fatalf("expected chamber_phase4_report.json: %v", err)
	}
	if _, err := os.Stat(filepath.Join(outDir, "chamber_phase4_snapshot.json")); err != nil {
		t.Fatalf("expected chamber_phase4_snapshot.json: %v", err)
	}
}

func TestVADEChamberGatewayHelpAndFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"chamber-gateway", "--timeout=0"}); code != 2 {
		t.Fatalf("chamber-gateway --timeout=0 exit=%d, want 2", code)
	}

	origStderr := os.Stderr
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stderr = w
	helpCode := cmdVADE([]string{"help"})
	_ = w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = io.Copy(&buf, r)
	_ = r.Close()
	if helpCode != 0 || !strings.Contains(buf.String(), "chamber-gateway") {
		t.Fatalf("expected chamber-gateway in vade help output (code=%d)", helpCode)
	}
}
