package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"noether/internal/vade"
)

func captureStdoutForVADECoveringTest(t *testing.T, fn func() int) (int, string) {
	t.Helper()
	origStdout := os.Stdout
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stdout = w

	code := fn()

	_ = w.Close()
	os.Stdout = origStdout

	var buf bytes.Buffer
	if _, err := io.Copy(&buf, r); err != nil {
		t.Fatalf("read captured stdout: %v", err)
	}
	_ = r.Close()
	return code, buf.String()
}

func TestVADELeanCoveringAllLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"lean-covering",
			"--target=all",
			"--es-modulus=840",
			"--collatz-bits=10",
			"--verify-lean=true",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-covering --target=all --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.CoveringCampaignReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-covering json: %v\nstdout:\n%s", err, out)
	}

	if !rep.AllSoundnessGatesPassed {
		t.Fatal("AllSoundnessGatesPassed = false, want true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("OpenConjectureHonesty = false, want true")
	}
	if rep.ErdosStraus == nil || rep.Collatz == nil {
		t.Fatalf("expected both ErdosStraus and Collatz reports, got es=%v col=%v", rep.ErdosStraus, rep.Collatz)
	}
	if rep.ErdosStraus.CoveredCount != 834 || rep.ErdosStraus.TotalClasses != 840 {
		t.Fatalf("ErdosStraus = %d/%d, want 834/840", rep.ErdosStraus.CoveredCount, rep.ErdosStraus.TotalClasses)
	}
	wantUncovered := []int{1, 121, 169, 289, 361, 529}
	if !reflect.DeepEqual(rep.ErdosStraus.UncoveredResidues, wantUncovered) {
		t.Fatalf("UncoveredResidues = %v, want %v", rep.ErdosStraus.UncoveredResidues, wantUncovered)
	}
	if !rep.ErdosStraus.LeanVerified || !rep.ErdosStraus.SoundnessGatePassed || rep.ErdosStraus.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("unexpected ErdosStraus verification/status: %+v", rep.ErdosStraus)
	}
	if rep.Collatz.Bits != 10 || rep.Collatz.Modulus != 1024 || rep.Collatz.DensityGain <= 0 {
		t.Fatalf("unexpected Collatz metrics: %+v", rep.Collatz)
	}
	if !rep.Collatz.LeanVerified || !rep.Collatz.SoundnessGatePassed || rep.Collatz.ConjectureStatus != "OPEN_UNSOLVED" {
		t.Fatalf("unexpected Collatz verification/status: %+v", rep.Collatz)
	}
	if _, err := os.Stat(filepath.Join(outDir, "covering_manifest.json")); err != nil {
		t.Fatalf("expected covering_manifest.json: %v", err)
	}
	if _, err := os.Stat(filepath.Join(outDir, "covering_report.md")); err != nil {
		t.Fatalf("expected covering_report.md: %v", err)
	}
}

func TestVADELeanCoveringInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"lean-covering", "--target=bogus"}); code != 2 {
		t.Fatalf("lean-covering --target=bogus exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-covering", "--es-modulus=1"}); code != 2 {
		t.Fatalf("lean-covering --es-modulus=1 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-covering", "--collatz-bits=13"}); code != 2 {
		t.Fatalf("lean-covering --collatz-bits=13 exit=%d, want 2", code)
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
	if code != 0 || !strings.Contains(buf.String(), "lean-covering") {
		t.Fatalf("expected lean-covering in vade help output (code=%d)", code)
	}
}
