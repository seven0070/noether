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

func TestVADEGrandUnifyLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"grand-unify",
			"--subject=" + subjectRoot,
			"--out=" + outDir,
			"--verify-lean=true",
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("grand-unify --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.GrandUnifyReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal grand-unify json: %v\nstdout:\n%s", err, out)
	}
	if rep.FrontiersCovered != 12 || rep.FrontiersTotal != 12 {
		t.Fatalf("frontiers = %d/%d, want 12/12", rep.FrontiersCovered, rep.FrontiersTotal)
	}
	if !rep.SubstrateSmokePassed || !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty || !rep.GrowOriginalUntouched {
		t.Fatalf("core invariants failed: smoke=%v all_gates=%v honesty=%v untouched=%v",
			rep.SubstrateSmokePassed, rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty, rep.GrowOriginalUntouched)
	}
	if rep.ChamberPhase != string(vade.ChamberPhaseLiveNoether) ||
		!rep.ChamberUnauthBlocked401 || !rep.ChamberPublishBlocked403 ||
		!rep.ChamberLedgerIntact || !rep.ChamberTamperDetected {
		t.Fatalf("chamber phase 4 invariants failed: phase=%q 401=%v 403=%v intact=%v tamper=%v",
			rep.ChamberPhase, rep.ChamberUnauthBlocked401, rep.ChamberPublishBlocked403,
			rep.ChamberLedgerIntact, rep.ChamberTamperDetected)
	}
	if rep.BloodPruningClass != "heuristic" {
		t.Fatalf("BloodPruningClass = %q, want heuristic", rep.BloodPruningClass)
	}
	if len(rep.LoopExportedFiles) != 5 {
		t.Fatalf("LoopExportedFiles = %d, want 5", len(rep.LoopExportedFiles))
	}
	for _, id := range []string{
		"collatz", "erdos_straus", "goldbach", "legendre",
		"twin_primes", "odd_perfect", "brocard", "beal",
		"bunyakovsky_sq1", "sophie_germain", "mersenne_primes", "fermat_composites",
	} {
		if rep.OpenConjectureStatuses[id] != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", id, rep.OpenConjectureStatuses[id])
		}
	}
	if _, err := os.Stat(filepath.Join(outDir, "grand_unify_dashboard.html")); err != nil {
		t.Fatalf("expected grand_unify_dashboard.html: %v", err)
	}
	if _, err := os.Stat(filepath.Join(outDir, "grand_unify_manifest.json")); err != nil {
		t.Fatalf("expected grand_unify_manifest.json: %v", err)
	}
}

func TestVADEGrandUnifyHelpAndFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"grand-unify", "--timeout=0"}); code != 2 {
		t.Fatalf("grand-unify --timeout=0 exit=%d, want 2", code)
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
	if helpCode != 0 || !strings.Contains(buf.String(), "grand-unify") {
		t.Fatalf("expected grand-unify in vade help output (code=%d)", helpCode)
	}
}
