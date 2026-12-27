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

func captureStdoutForVADECompressTest(t *testing.T, fn func() int) (int, string) {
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

func TestVADELeanCompressDemoHeldOutCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	outDir := t.TempDir()

	code, out := captureStdoutForVADECompressTest(t, func() int {
		return cmdVADE([]string{
			"lean-compress",
			"--demo-heldout",
			"--out=" + outDir,
			"--min-utility=0.0",
			"--max-promoted=8",
			"--lean-bin=" + leanBin,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("lean-compress --demo-heldout --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.CompressionReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal lean-compress json: %v\nstdout:\n%s", err, out)
	}
	if rep.DAGHash == "" || rep.DAGNodeCount == 0 {
		t.Fatalf("expected non-empty DAGHash and DAGNodeCount > 0, got %+v", rep)
	}
	if rep.PromotedCount <= 0 {
		t.Fatalf("expected PromotedCount > 0, got %d", rep.PromotedCount)
	}
	if rep.HeldOutProofSizeDelta <= 0 {
		t.Fatalf("expected HeldOutProofSizeDelta > 0, got baseline=%d compressed=%d delta=%d",
			rep.HeldOutBaselineProofBytes, rep.HeldOutCompressedProofBytes, rep.HeldOutProofSizeDelta)
	}

	// Verify valid JSON report on disk.
	reportPath := filepath.Join(outDir, "compression_report.json")
	raw, err := os.ReadFile(reportPath)
	if err != nil {
		t.Fatalf("read compression_report.json: %v", err)
	}
	var diskRep vade.CompressionReport
	if err := json.Unmarshal(raw, &diskRep); err != nil {
		t.Fatalf("unmarshal disk compression_report.json: %v", err)
	}
	if diskRep.PromotedCount != rep.PromotedCount || diskRep.HeldOutProofSizeDelta != rep.HeldOutProofSizeDelta {
		t.Fatalf("disk report mismatch: disk=%+v stdout=%+v", diskRep, rep)
	}
	if _, err := os.Stat(filepath.Join(outDir, "compressed_library.jsonl")); err != nil {
		t.Fatalf("expected compressed_library.jsonl on disk: %v", err)
	}

	// Verify human-readable text output mode also succeeds.
	textDir := t.TempDir()
	codeText, textOut := captureStdoutForVADECompressTest(t, func() int {
		return cmdVADE([]string{
			"lean-compress",
			"--demo-heldout",
			"--out=" + textDir,
			"--lean-bin=" + leanBin,
		})
	})
	if codeText != 0 {
		t.Fatalf("lean-compress text mode exit=%d, want 0", codeText)
	}
	if !strings.Contains(textOut, "DAG Hash:") || !strings.Contains(textOut, "Held-Out Eval:") {
		t.Fatalf("expected summary fields in text output:\n%s", textOut)
	}
}

func TestVADELeanCompressMissingFlagsCLI(t *testing.T) {
	code := cmdVADE([]string{"lean-compress"})
	if code != 2 {
		t.Fatalf("lean-compress without --demo-heldout or --trajectories exit=%d, want 2", code)
	}
}
