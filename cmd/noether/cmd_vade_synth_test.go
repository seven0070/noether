package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCmdVADEFrontierSynthHelpOfflineAndValidation(t *testing.T) {
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = buf.ReadFrom(r)
	if code != 0 || !strings.Contains(buf.String(), "frontier-synth") {
		t.Fatalf("expected frontier-synth in usage, code=%d", code)
	}

	if code := cmdVADE([]string{"frontier-synth", "--es-count=0"}); code != 2 {
		t.Fatalf("expected exit 2 for es-count=0, got %d", code)
	}
	if code := cmdVADE([]string{"frontier-synth", "--collatz-max-k=1"}); code != 2 {
		t.Fatalf("expected exit 2 for collatz-max-k=1, got %d", code)
	}

	// Offline run (--verify-lean=false) exercises synthesizers + exact big.Rat + ledger.
	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "synth_out")
	origStdout := os.Stdout
	ro, wo, _ := os.Pipe()
	os.Stdout = wo
	code = cmdVADE([]string{
		"frontier-synth",
		"--es-min-prime=137",
		"--es-count=2",
		"--collatz-max-k=5",
		"--verify-lean=false",
		"--home=" + home,
		"--out=" + outDir,
		"--json",
	})
	wo.Close()
	os.Stdout = origStdout
	var outBuf bytes.Buffer
	_, _ = outBuf.ReadFrom(ro)
	if code != 0 {
		t.Fatalf("frontier-synth offline failed with %d: %s", code, outBuf.String())
	}
	if !strings.Contains(outBuf.String(), `"open_conjecture_honesty": true`) {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED in report: %s", outBuf.String())
	}
	if _, err := os.Stat(filepath.Join(outDir, "frontier-synth-report.json")); err != nil {
		t.Fatalf("expected frontier-synth-report.json: %v", err)
	}
}

func TestCmdVADEFrontierSynthLiveLean(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "synth_live")

	origStdout := os.Stdout
	ro, wo, _ := os.Pipe()
	os.Stdout = wo
	code := cmdVADE([]string{
		"frontier-synth",
		"--es-min-prime=137",
		"--es-count=2",
		"--collatz-max-k=5",
		"--verify-lean=true",
		"--home=" + home,
		"--out=" + outDir,
		"--lean-bin=" + leanBin,
		"--lake-dir=../../substrate",
		"--json",
	})
	wo.Close()
	os.Stdout = origStdout
	var outBuf bytes.Buffer
	_, _ = outBuf.ReadFrom(ro)
	if code != 0 {
		t.Fatalf("frontier-synth live Lean failed with %d: %s", code, outBuf.String())
	}
	var rep struct {
		LedgerEntry struct {
			ESTowerCombined struct {
				CoveredPct float64 `json:"covered_pct"`
			} `json:"es_tower_combined"`
			NonStandardAxioms     int  `json:"non_standard_axioms"`
			OpenConjectureHonesty bool `json:"open_conjecture_honesty"`
		} `json:"ledger_entry"`
	}
	if err := json.Unmarshal(outBuf.Bytes(), &rep); err != nil {
		t.Fatalf("decode report: %v (%s)", err, outBuf.String())
	}
	if rep.LedgerEntry.ESTowerCombined.CoveredPct <= 99.953764 || rep.LedgerEntry.NonStandardAxioms != 0 || !rep.LedgerEntry.OpenConjectureHonesty {
		t.Fatalf("unexpected live frontier-synth report: %+v", rep)
	}
}
