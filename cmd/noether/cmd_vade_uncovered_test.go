package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCmdVADEUncoveredHelpAndSubcommands(t *testing.T) {
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	w.Close()
	os.Stderr = origStderr
	var buf bytes.Buffer
	_, _ = buf.ReadFrom(r)
	if code != 0 {
		t.Fatalf("expected help exit 0, got %d", code)
	}
	usage := buf.String()
	for _, cmd := range []string{"ingest", "beam-search", "lib-branch", "chamber-ui", "uncovered-demo", "unify-loop"} {
		if !strings.Contains(usage, cmd) {
			t.Fatalf("expected usage to mention %q", cmd)
		}
	}

	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "uncovered")

	// Test beam-search offline (exact poly gate, zero Lean needed).
	origStdout := os.Stdout
	ro, wo, _ := os.Pipe()
	os.Stdout = wo
	code = cmdVADE([]string{"beam-search", "--gate=poly", "--home=" + home, "--json"})
	wo.Close()
	os.Stdout = origStdout
	var bsBuf bytes.Buffer
	_, _ = bsBuf.ReadFrom(ro)
	if code != 0 {
		t.Fatalf("beam-search --gate=poly failed with %d: %s", code, bsBuf.String())
	}
	var bsRep struct {
		Tried      int     `json:"tried"`
		Kept       int     `json:"kept"`
		Killed     int     `json:"killed"`
		KillRate   float64 `json:"kill_rate"`
		ChainDepth int     `json:"chain_depth"`
	}
	if err := json.Unmarshal(bsBuf.Bytes(), &bsRep); err != nil {
		t.Fatalf("decode beam-search output: %v (%s)", err, bsBuf.String())
	}
	if bsRep.Tried != 12 || bsRep.Kept != 4 || bsRep.Killed != 8 || bsRep.ChainDepth != 4 {
		t.Fatalf("unexpected beam-search stats: %+v", bsRep)
	}

	// Test lib-branch status & verify (zero Lean needed).
	if code := cmdVADE([]string{"lib-branch", "--action=init", "--home=" + home, "--json"}); code != 0 {
		t.Fatalf("lib-branch init failed: %d", code)
	}

	// Test ingest allowlist rejection (offline, fail-closed).
	if code := cmdVADE([]string{"ingest", "--url=https://evil.example.com", "--kind=web", "--home=" + home}); code == 0 {
		t.Fatal("expected non-allowlisted ingest to fail")
	}

	// Test uncovered-demo offline across all 5 pillars (without forcing Lean).
	ro2, wo2, _ := os.Pipe()
	os.Stdout = wo2
	code = cmdVADE([]string{"uncovered-demo", "--home=" + home, "--out=" + outDir, "--use-lean=false", "--json"})
	wo2.Close()
	os.Stdout = origStdout
	var udBuf bytes.Buffer
	_, _ = udBuf.ReadFrom(ro2)
	if code != 0 {
		t.Fatalf("uncovered-demo failed: %d %s", code, udBuf.String())
	}
	if _, err := os.Stat(filepath.Join(outDir, "uncovered-report.json")); err != nil {
		t.Fatalf("expected uncovered-report.json: %v", err)
	}
	if !strings.Contains(udBuf.String(), `"open_conjecture_honesty": true`) {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED honesty in uncovered-demo report: %s", udBuf.String())
	}

	// Test unify-loop offline.
	unifyOut := filepath.Join(t.TempDir(), "unify_loop")
	if code := cmdVADE([]string{"unify-loop", "--home=" + home, "--out=" + unifyOut, "--use-lean=false", "--json"}); code != 0 {
		t.Fatalf("unify-loop --use-lean=false failed: %d", code)
	}
	if _, err := os.Stat(filepath.Join(unifyOut, "unify-loop-report.json")); err != nil {
		t.Fatalf("expected unify-loop-report.json: %v", err)
	}
}

func TestCmdVADEBeamSearchLeanGate(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	home := t.TempDir()
	code := cmdVADE([]string{"beam-search", "--gate=lean", "--goals=chain1,chain2", "--home=" + home, "--lean-bin=" + leanBin, "--json"})
	if code != 0 {
		t.Fatalf("beam-search --gate=lean failed: %d", code)
	}
}
