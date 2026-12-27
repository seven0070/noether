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

func captureStdoutForVADEDistTest(t *testing.T, fn func() int) (int, string) {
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

func TestVADELeanDistDemoClusterCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADEDistTest(t, func() int {
		return cmdVADE([]string{
			"lean-dist",
			"--demo-cluster",
			"--simulate-faults",
			"--lease-ms=150",
			"--workers=3",
			"--out=" + outDir,
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-dist --demo-cluster --simulate-faults --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.DistRunReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-dist json: %v\nstdout:\n%s", err, out)
	}
	if rep.TotalJobs != 6 {
		t.Fatalf("TotalJobs = %d, want 6", rep.TotalJobs)
	}
	if rep.DeduplicatedSubmits != 2 {
		t.Fatalf("DeduplicatedSubmits = %d, want 2", rep.DeduplicatedSubmits)
	}
	if rep.VerifiedProved != 5 {
		t.Fatalf("VerifiedProved = %d, want 5", rep.VerifiedProved)
	}
	if rep.VerifiedRefuted != 1 {
		t.Fatalf("VerifiedRefuted = %d, want 1", rep.VerifiedRefuted)
	}
	if rep.FailedJobs != 0 {
		t.Fatalf("FailedJobs = %d, want 0", rep.FailedJobs)
	}
	if rep.ReclaimedLeases < 1 {
		t.Fatalf("ReclaimedLeases = %d, want >= 1", rep.ReclaimedLeases)
	}
	if rep.DuplicateDeliveriesIgnored < 1 {
		t.Fatalf("DuplicateDeliveriesIgnored = %d, want >= 1", rep.DuplicateDeliveriesIgnored)
	}
	if rep.IndependentKernelAudits != 6 {
		t.Fatalf("IndependentKernelAudits = %d, want 6", rep.IndependentKernelAudits)
	}
	if !rep.QueueChainValid {
		t.Fatalf("QueueChainValid = false, want true")
	}

	reportPath := filepath.Join(outDir, "dist_run_report.json")
	if _, err := os.Stat(reportPath); err != nil {
		t.Fatalf("expected dist_run_report.json on disk: %v", err)
	}
	events, valid, err := vade.VerifyDistQueueChain(filepath.Join(outDir, "dist_queue.jsonl"))
	if err != nil || !valid || len(events) == 0 {
		t.Fatalf("expected valid dist_queue.jsonl on disk, got valid=%v len=%d err=%v", valid, len(events), err)
	}

	// Verify human-readable table mode also succeeds.
	textDir := t.TempDir()
	codeText, textOut := captureStdoutForVADEDistTest(t, func() int {
		return cmdVADE([]string{
			"lean-dist",
			"--demo-cluster",
			"--workers=3",
			"--out=" + textDir,
			"--lean-bin=" + leanBin,
		})
	})
	if codeText != 0 {
		t.Fatalf("lean-dist text mode exit=%d, want 0\nstdout:\n%s", codeText, textOut)
	}
	if !strings.Contains(textOut, "JOB | STATUS | ATTEMPTS | KERNEL | AXIOMS | WORKER") ||
		!strings.Contains(textOut, "Fault Tolerance:") {
		t.Fatalf("expected job table and fault-tolerance summary in text output:\n%s", textOut)
	}
}

func TestVADELeanDistInvalidFlagsCLI(t *testing.T) {
	if code := cmdVADE([]string{"lean-dist", "--workers=0"}); code != 2 {
		t.Fatalf("lean-dist --workers=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-dist", "--lease-ms=0"}); code != 2 {
		t.Fatalf("lean-dist --lease-ms=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-dist", "--max-retries=0"}); code != 2 {
		t.Fatalf("lean-dist --max-retries=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-dist", "--max-calls=0"}); code != 2 {
		t.Fatalf("lean-dist --max-calls=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"lean-dist", "--max-nodes=0"}); code != 2 {
		t.Fatalf("lean-dist --max-nodes=0 exit=%d, want 2", code)
	}
}
