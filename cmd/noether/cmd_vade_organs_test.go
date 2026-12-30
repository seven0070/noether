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

func TestCmdVADEOrgansCLI(t *testing.T) {
	// 1. Help lists lean-goal, inbox, organs-sync.
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	w.Close()
	os.Stderr = origStderr
	var helpBuf bytes.Buffer
	_, _ = helpBuf.ReadFrom(r)
	for _, cmd := range []string{"lean-goal", "inbox", "organs-sync"} {
		if code != 0 || !strings.Contains(helpBuf.String(), cmd) {
			t.Fatalf("expected %s in usage, code=%d", cmd, code)
		}
	}

	// 2. Validation checks.
	if code := cmdVADE([]string{"lean-goal"}); code != 2 {
		t.Fatalf("expected exit 2 for empty lean-goal, got %d", code)
	}
	if code := cmdVADE([]string{"inbox", "--action=bogus"}); code != 2 {
		t.Fatalf("expected exit 2 for bogus inbox action, got %d", code)
	}

	// 3. premise --dump JSONL.
	origStdout := os.Stdout
	dumpPath := filepath.Join(t.TempDir(), "dump.jsonl")
	ro, wo, _ := os.Pipe()
	os.Stdout = wo
	code = cmdVADE([]string{"premise", "--dump=" + dumpPath, "--lake-dir=../../substrate", "--json"})
	wo.Close()
	os.Stdout = origStdout
	var dumpBuf bytes.Buffer
	_, _ = dumpBuf.ReadFrom(ro)
	if code != 0 || !strings.Contains(dumpBuf.String(), `"ok": true`) {
		t.Fatalf("premise --dump failed code=%d out=%s", code, dumpBuf.String())
	}

	// 4. inbox --action=sync.
	home := t.TempDir()
	ro2, wo2, _ := os.Pipe()
	os.Stdout = wo2
	code = cmdVADE([]string{"inbox", "--action=sync", "--home=" + home, "--json"})
	wo2.Close()
	os.Stdout = origStdout
	var inBuf bytes.Buffer
	_, _ = inBuf.ReadFrom(ro2)
	if code != 0 || !strings.Contains(inBuf.String(), `"EXTERNAL_UNVERIFIED"`) {
		t.Fatalf("inbox sync failed code=%d out=%s", code, inBuf.String())
	}

	// 5. organs-sync --offline --verify-lean=false.
	outDir := filepath.Join(t.TempDir(), "organs_out")
	ro3, wo3, _ := os.Pipe()
	os.Stdout = wo3
	code = cmdVADE([]string{
		"organs-sync",
		"--offline",
		"--verify-lean=false",
		"--dump-premises=" + dumpPath,
		"--home=" + home,
		"--out=" + outDir,
		"--lake-dir=../../substrate",
		"--json",
	})
	wo3.Close()
	os.Stdout = origStdout
	var orgBuf bytes.Buffer
	_, _ = orgBuf.ReadFrom(ro3)
	if code != 0 {
		t.Fatalf("organs-sync offline failed code=%d out=%s", code, orgBuf.String())
	}
	var rep vade.OrgansSyncReport
	if err := json.Unmarshal(orgBuf.Bytes(), &rep); err != nil {
		t.Fatalf("decode organs-sync report: %v (%s)", err, orgBuf.String())
	}
	if rep.ParityClosedCount != 4 || !rep.OpenConjectureHonesty || rep.PremiseDumpCount < 150 {
		t.Fatalf("unexpected organs-sync report: %+v", rep)
	}
}
