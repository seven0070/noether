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

func TestVADEDiscoverGateAdversarialAndHelpCLI(t *testing.T) {
	// Missing mode flag should return exit code 2.
	if code := cmdVADE([]string{"discover-gate"}); code != 2 {
		t.Fatalf("discover-gate without mode exit=%d, want 2", code)
	}

	// Verify vade help lists both discover-gate and discover-auto.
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
	if helpCode != 0 || !strings.Contains(helpOut, "discover-gate") || !strings.Contains(helpOut, "discover-auto") {
		t.Fatalf("expected discover-gate and discover-auto in vade help (code=%d)", helpCode)
	}

	// Run --demo-adversarial --json (works both with and without Lean).
	outDir := t.TempDir()
	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"discover-gate",
			"--demo-adversarial",
			"--out=" + outDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("discover-gate --demo-adversarial --json exit=%d, want 0\nstdout:\n%s", code, out)
	}
	var rep vade.DiscoveryAdversarialReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal adversarial report: %v\nstdout:\n%s", err, out)
	}
	if rep.FalsePromotions != 0 || rep.AdversarialTotal != 7 || rep.AdversarialRejected != 7 || !rep.AllPassed {
		t.Fatalf("adversarial demo invariants failed: %+v", rep)
	}
}

func TestVADEDiscoverGateProblemAndReplayCLI(t *testing.T) {
	dir := t.TempDir()
	probPath := filepath.Join(dir, "bounded.json")
	probJSON := `{"id":"cli-bounded-1","kind":"bounded_exhaustive_search","lane":"core","statement":"forall x, y in 0..10: x+y == y+x"}`
	if err := os.WriteFile(probPath, []byte(probJSON), 0o644); err != nil {
		t.Fatalf("write problem json: %v", err)
	}
	storeDir := filepath.Join(dir, "store")

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"discover-gate",
			"--problem=" + probPath,
			"--out=" + storeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("discover-gate --problem exit=%d, want 0\nstdout:\n%s", code, out)
	}
	var rec vade.VerificationReceipt
	if err := json.Unmarshal([]byte(out), &rec); err != nil {
		t.Fatalf("unmarshal receipt: %v\nstdout:\n%s", err, out)
	}
	if rec.Verdict != vade.DiscoveryVerdictCertified || !rec.Promoted {
		t.Fatalf("expected CERTIFIED+promoted, got %+v", rec)
	}

	// Replay stored run cold.
	code2, out2 := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"discover-gate",
			"--replay=" + rec.RunID,
			"--store=" + storeDir,
			"--json",
		})
	})
	if code2 != 0 {
		t.Fatalf("discover-gate --replay exit=%d, want 0\nstdout:\n%s", code2, out2)
	}
	var replay vade.DiscoveryReplayReport
	if err := json.Unmarshal([]byte(out2), &replay); err != nil {
		t.Fatalf("unmarshal replay report: %v\nstdout:\n%s", err, out2)
	}
	if !replay.AllOK || !replay.VerdictMatch || replay.ReplayedVerdict != vade.DiscoveryVerdictCertified {
		t.Fatalf("replay invariants failed: %+v", replay)
	}
}

func TestVADEDiscoverAutoLiveLeanCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"discover-auto",
			"--seed=42",
			"--max-runs=12",
			"--max-wall=120",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("discover-auto --json exit=%d, want 0\nstdout:\n%s", code, out)
	}
	var rep vade.AutonomousSessionReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal autonomous report: %v\nstdout:\n%s", err, out)
	}
	if rep.Runs != 12 || rep.FalsePromotions != 0 {
		t.Fatalf("expected runs=12 false_promotions=0, got runs=%d false_promotions=%d", rep.Runs, rep.FalsePromotions)
	}
	if rep.Verdicts[string(vade.DiscoveryVerdictProved)] < 1 {
		t.Fatalf("expected PROVED >= 1, got verdicts=%v", rep.Verdicts)
	}
	if rep.Verdicts[string(vade.DiscoveryVerdictCertified)] < 1 {
		t.Fatalf("expected CERTIFIED >= 1, got verdicts=%v", rep.Verdicts)
	}
	if rep.Verdicts[string(vade.DiscoveryVerdictRefuted)] < 1 {
		t.Fatalf("expected REFUTED >= 1, got verdicts=%v", rep.Verdicts)
	}
}
