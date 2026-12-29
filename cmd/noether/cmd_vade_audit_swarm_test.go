package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"noether/internal/vade"
)

func TestCmdVADELibAuditAndSwarmRunOffline(t *testing.T) {
	// 1. Verify both subcommands appear in vade help.
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	w.Close()
	os.Stderr = origStderr
	var helpBuf bytes.Buffer
	_, _ = helpBuf.ReadFrom(r)
	if code != 0 || !strings.Contains(helpBuf.String(), "lib-audit") || !strings.Contains(helpBuf.String(), "swarm-run") {
		t.Fatalf("expected lib-audit and swarm-run in usage, code=%d", code)
	}

	// 2. Flag validation checks.
	if code := cmdVADE([]string{"lib-audit"}); code != 2 {
		t.Fatalf("expected exit 2 for empty lib-audit, got %d", code)
	}
	if code := cmdVADE([]string{"swarm-run", "--workers=0"}); code != 2 {
		t.Fatalf("expected exit 2 for workers=0, got %d", code)
	}
	if code := cmdVADE([]string{"swarm-run", "--collatz-max-k=1"}); code != 2 {
		t.Fatalf("expected exit 2 for collatz-max-k=1, got %d", code)
	}

	// 3. Offline swarm-run --verify-lean=false.
	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "swarm_out")
	origStdout := os.Stdout
	ro, wo, _ := os.Pipe()
	os.Stdout = wo
	code = cmdVADE([]string{
		"swarm-run",
		"--workers=3",
		"--es-min-prime=137",
		"--es-count=2",
		"--collatz-max-k=4",
		"--verify-lean=false",
		"--home=" + home,
		"--out=" + outDir,
		"--json",
	})
	wo.Close()
	os.Stdout = origStdout
	var swBuf bytes.Buffer
	_, _ = swBuf.ReadFrom(ro)
	if code != 0 {
		t.Fatalf("swarm-run offline failed with %d: %s", code, swBuf.String())
	}
	var swRep vade.SwarmRunReport
	if err := json.Unmarshal(swBuf.Bytes(), &swRep); err != nil {
		t.Fatalf("decode swarm report: %v (%s)", err, swBuf.String())
	}
	if swRep.MergedItems != 5 || swRep.FailedItems != 0 || !swRep.OpenConjectureHonesty {
		t.Fatalf("unexpected swarm report: %+v", swRep)
	}

	// 4. Standalone lib-audit --lock using a baseline lock file.
	lock, err := vade.BuildBaselineReleaseLock("../../substrate", "")
	if err != nil {
		t.Fatalf("BuildBaselineReleaseLock: %v", err)
	}
	lockPath := filepath.Join(t.TempDir(), "library.lock.json")
	if err := vade.WriteLibraryReleaseLock(lock, lockPath); err != nil {
		t.Fatalf("WriteLibraryReleaseLock: %v", err)
	}
	ro2, wo2, _ := os.Pipe()
	os.Stdout = wo2
	code = cmdVADE([]string{
		"lib-audit",
		"--lock=" + lockPath,
		"--lake-dir=../../substrate",
		"--verify-lean=false",
		"--json",
	})
	wo2.Close()
	os.Stdout = origStdout
	var auBuf bytes.Buffer
	_, _ = auBuf.ReadFrom(ro2)
	if code != 0 {
		t.Fatalf("lib-audit --lock failed with %d: %s", code, auBuf.String())
	}
	if !strings.Contains(auBuf.String(), `"verified": true`) || !strings.Contains(auBuf.String(), `"open_conjecture_honesty": true`) {
		t.Fatalf("unexpected lib-audit output: %s", auBuf.String())
	}
}
