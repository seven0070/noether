package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCmdVADEEvalProposerHelpAndValidation(t *testing.T) {
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = buf.ReadFrom(r)
	if code != 0 || !strings.Contains(buf.String(), "eval-proposer") {
		t.Fatalf("expected eval-proposer in usage, code=%d", code)
	}

	if code := cmdVADE([]string{"eval-proposer", "--mode=bogus"}); code != 2 {
		t.Fatalf("expected exit 2 for bogus mode, got %d", code)
	}
	if code := cmdVADE([]string{"eval-proposer", "--max-rounds=0"}); code != 2 {
		t.Fatalf("expected exit 2 for max-rounds=0, got %d", code)
	}
}

func TestCmdVADEEvalProposerReplayLiveLean(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "eval_out")

	origStdout := os.Stdout
	r, w, _ := os.Pipe()
	os.Stdout = w
	code := cmdVADE([]string{
		"eval-proposer",
		"--mode=replay",
		"--home=" + home,
		"--out=" + outDir,
		"--lean-bin=" + leanBin,
		"--lake-dir=../../substrate",
		"--json",
	})
	w.Close()
	os.Stdout = origStdout
	var buf bytes.Buffer
	_, _ = buf.ReadFrom(r)
	if code != 0 {
		t.Fatalf("eval-proposer replay failed with %d: %s", code, buf.String())
	}
	var rep struct {
		ProvenanceLabel     string  `json:"provenance_label"`
		PassAt1Rate         float64 `json:"pass_at_1_rate"`
		PassAtKRate         float64 `json:"pass_at_k_rate"`
		AdversarialKillRate float64 `json:"adversarial_kill_rate"`
		CompoundingDepth    int     `json:"compounding_depth"`
		OpenConjectureHon   bool    `json:"open_conjecture_honesty"`
	}
	if err := json.Unmarshal(buf.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v (%s)", err, buf.String())
	}
	if rep.ProvenanceLabel != "REPLAYED_TRANSCRIPT" || rep.PassAt1Rate != 0.75 || rep.PassAtKRate != 1.0 || rep.AdversarialKillRate != 1.0 || rep.CompoundingDepth != 3 || !rep.OpenConjectureHon {
		t.Fatalf("unexpected CLI eval report: %+v", rep)
	}
	if _, err := os.Stat(filepath.Join(outDir, "eval-proposer-report.json")); err != nil {
		t.Fatalf("expected eval-proposer-report.json: %v", err)
	}
}
