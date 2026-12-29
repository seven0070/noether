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

func TestVADEDiscoverFrontierNoLeanAndHelpCLI(t *testing.T) {
	// Verify vade help lists discover-frontier.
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
	helpOut := buf.String()
	if helpCode != 0 || !strings.Contains(helpOut, "discover-frontier") {
		t.Fatalf("expected discover-frontier in vade help (code=%d)", helpCode)
	}

	outDir := t.TempDir()
	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"discover-frontier",
			"--seed=42",
			"--max-runs=12",
			"--max-wall=60",
			"--verify-lean=false",
			"--out=" + outDir,
			"--lake-dir=",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("discover-frontier --verify-lean=false --json exit=%d, want 0\nstdout:\n%s", code, out)
	}
	var rep vade.FrontierDiscoveryReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal frontier report: %v\nstdout:\n%s", err, out)
	}
	if rep.Runs != 12 || rep.FalsePromotions != 0 || rep.AdversarialBlocked < 2 {
		t.Fatalf("unexpected non-Lean report metrics: runs=%d false_promotions=%d adv_blocked=%d",
			rep.Runs, rep.FalsePromotions, rep.AdversarialBlocked)
	}
	if rep.Tower30 == nil || rep.Tower30.ModulusDigits != 57 || rep.Tower30.Density <= 0.9995 {
		t.Fatalf("unexpected Tower30 metrics: %+v", rep.Tower30)
	}
	if !rep.ReplayAllOK || rep.LedgerMerkleRoot == "" {
		t.Fatalf("expected ReplayAllOK=true and non-empty merkle root, got replay=%t merkle=%q",
			rep.ReplayAllOK, rep.LedgerMerkleRoot)
	}
	if !rep.OpenConjectureHonesty || len(rep.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected OpenConjectureHonesty=true with 12 conjectures, got %t (%d)",
			rep.OpenConjectureHonesty, len(rep.OpenConjectureStatuses))
	}
	for k, v := range rep.OpenConjectureStatuses {
		if v != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", k, v)
		}
	}
}

func TestVADEDiscoverFrontierLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	lakeDir := ""
	if wd, err := os.Getwd(); err == nil {
		cand := filepath.Join(wd, "..", "..", "substrate")
		if info, serr := os.Stat(cand); serr == nil && info.IsDir() {
			lakeDir = cand
		}
	}

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"discover-frontier",
			"--seed=42",
			"--max-runs=12",
			"--max-wall=120",
			"--verify-lean=true",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("discover-frontier --verify-lean=true --json exit=%d, want 0\nstdout:\n%s", code, out)
	}
	var rep vade.FrontierDiscoveryReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal live frontier report: %v\nstdout:\n%s", err, out)
	}
	if rep.Tower30 == nil || !rep.Tower30.LeanVerified || !rep.Tower30.SoundnessGatePassed {
		t.Fatalf("expected Tower30 LeanVerified & SoundnessGatePassed, got %+v", rep.Tower30)
	}
	if rep.FalsePromotions != 0 || rep.AdversarialBlocked < 1 {
		t.Fatalf("expected FalsePromotions=0 AdversarialBlocked>=1, got %d / %d",
			rep.FalsePromotions, rep.AdversarialBlocked)
	}
	if rep.Verdicts[string(vade.DiscoveryVerdictProved)] < 2 {
		t.Fatalf("expected PROVED >= 2, got verdicts=%v", rep.Verdicts)
	}
	if !rep.ReplayAllOK || !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty {
		t.Fatalf("expected ReplayAllOK & AllSoundnessGatesPassed & OpenConjectureHonesty, got %t / %t / %t",
			rep.ReplayAllOK, rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	}
}
