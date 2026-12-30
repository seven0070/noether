package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"testing"
)

func TestCmdVADEMathBenchCLI(t *testing.T) {
	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "mb_out")

	// Capture stdout from mathbench-sync --offline --verify-lean=false --json
	origStdout := os.Stdout
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Stdout = w
	rc := cmdVADE([]string{
		"mathbench-sync",
		"--offline",
		"--verify-lean=false",
		"--home=" + home,
		"--out=" + outDir,
		"--json",
	})
	_ = w.Close()
	os.Stdout = origStdout
	if rc != 0 {
		t.Fatalf("mathbench-sync returned %d", rc)
	}
	var rep map[string]any
	if err := json.NewDecoder(r).Decode(&rep); err != nil {
		t.Fatalf("decode mathbench-sync JSON: %v", err)
	}
	_ = r.Close()
	if rep["source_mode"] != "OFFLINE_FIXTURE" || rep["open_conjecture_honesty"] != true {
		t.Fatalf("unexpected mathbench-sync output: %+v", rep)
	}

	// Capture stdout from mathbench-session --action=leaderboard --json
	r2, w2, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	os.Stdout = w2
	rc = cmdVADE([]string{
		"mathbench-session",
		"--action=leaderboard",
		"--home=" + home,
		"--json",
	})
	_ = w2.Close()
	os.Stdout = origStdout
	if rc != 0 {
		t.Fatalf("mathbench-session leaderboard returned %d", rc)
	}
	var lb map[string]any
	if err := json.NewDecoder(r2).Decode(&lb); err != nil {
		t.Fatalf("decode mathbench-session leaderboard JSON: %v", err)
	}
	_ = r2.Close()
	if lb["chain_ok"] != true {
		t.Fatalf("expected chain_ok=true, got %+v", lb)
	}
}
