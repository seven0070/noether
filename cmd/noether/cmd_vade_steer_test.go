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

func TestVADESteerFrontierLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"steer-frontier",
			"--subject=" + subjectRoot,
			"--collatz-bits=13",
			"--verify-lean=true",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("steer-frontier --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.FrontierSteerReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal steer-frontier json: %v\nstdout:\n%s", err, out)
	}
	if !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty || !rep.GrowOriginalUntouched {
		t.Fatalf("invariant failure: gates=%v honesty=%v untouched=%v",
			rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty, rep.GrowOriginalUntouched)
	}
	if rep.ErdosStrausExtended == nil || rep.ErdosStrausExtended.CoveredCount != 4024056 || rep.ErdosStrausExtended.ExtendedModulus != 4037880 {
		t.Fatalf("unexpected ErdosStrausExtended: %+v", rep.ErdosStrausExtended)
	}
	if rep.CollatzExtended == nil || rep.CollatzExtended.ContractingCount != 7825 || rep.CollatzExtended.Modulus != 8192 {
		t.Fatalf("unexpected CollatzExtended: %+v", rep.CollatzExtended)
	}
	if rep.OpenConjectureStatuses["erdos_straus"] != "OPEN_UNSOLVED" || rep.OpenConjectureStatuses["collatz"] != "OPEN_UNSOLVED" {
		t.Fatalf("unexpected statuses: %v", rep.OpenConjectureStatuses)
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

func TestVADESteerFrontierInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"steer-frontier", "--collatz-bits=0"}); code != 2 {
		t.Fatalf("steer-frontier --collatz-bits=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"steer-frontier", "--collatz-bits=17"}); code != 2 {
		t.Fatalf("steer-frontier --collatz-bits=17 exit=%d, want 2", code)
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
	if code != 0 || !strings.Contains(buf.String(), "steer-frontier") {
		t.Fatalf("expected steer-frontier in vade help output (code=%d)", code)
	}
}
