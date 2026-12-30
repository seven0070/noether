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

func TestCmdVADEConsoleSyncAndPremiseOffline(t *testing.T) {
	// 1. Check vade help lists both console-sync and premise.
	origStderr := os.Stderr
	r, w, _ := os.Pipe()
	os.Stderr = w
	code := cmdVADE([]string{"help"})
	w.Close()
	os.Stderr = origStderr
	var helpBuf bytes.Buffer
	_, _ = helpBuf.ReadFrom(r)
	if code != 0 || !strings.Contains(helpBuf.String(), "console-sync") || !strings.Contains(helpBuf.String(), "premise") {
		t.Fatalf("expected console-sync and premise in usage, code=%d", code)
	}

	// 2. Flag validation checks.
	if code := cmdVADE([]string{"console-sync", "--max-concepts=0"}); code != 2 {
		t.Fatalf("expected exit 2 for max-concepts=0, got %d", code)
	}
	if code := cmdVADE([]string{"premise"}); code != 2 {
		t.Fatalf("expected exit 2 for empty premise query, got %d", code)
	}

	// 3. Offline console-sync (--offline --verify-lean=false).
	home := t.TempDir()
	outDir := filepath.Join(t.TempDir(), "console_out")
	origStdout := os.Stdout
	ro, wo, _ := os.Pipe()
	os.Stdout = wo
	code = cmdVADE([]string{
		"console-sync",
		"--offline",
		"--verify-lean=false",
		"--home=" + home,
		"--out=" + outDir,
		"--lake-dir=../../substrate",
		"--json",
	})
	wo.Close()
	os.Stdout = origStdout
	var syncBuf bytes.Buffer
	_, _ = syncBuf.ReadFrom(ro)
	if code != 0 {
		t.Fatalf("console-sync offline failed with %d: %s", code, syncBuf.String())
	}
	var rep vade.ConsoleSyncReport
	if err := json.Unmarshal(syncBuf.Bytes(), &rep); err != nil {
		t.Fatalf("decode console-sync report: %v (%s)", err, syncBuf.String())
	}
	if rep.QuarantinedCount != 7 || rep.NormalizedCount != 7 || !rep.OpenConjectureHonesty {
		t.Fatalf("unexpected console-sync report: %+v", rep)
	}

	// 4. Local BM25 premise search over pinned substrate/.
	ro2, wo2, _ := os.Pipe()
	os.Stdout = wo2
	code = cmdVADE([]string{
		"premise",
		"--q=mordell mod1 family",
		"--limit=5",
		"--lake-dir=../../substrate",
		"--json",
	})
	wo2.Close()
	os.Stdout = origStdout
	var pmBuf bytes.Buffer
	_, _ = pmBuf.ReadFrom(ro2)
	if code != 0 {
		t.Fatalf("premise search failed with %d: %s", code, pmBuf.String())
	}
	var pmRes vade.PremiseSearchResult
	if err := json.Unmarshal(pmBuf.Bytes(), &pmRes); err != nil {
		t.Fatalf("decode premise result: %v (%s)", err, pmBuf.String())
	}
	if !pmRes.OK || pmRes.Method != "bm25_fields" || len(pmRes.Results) == 0 || pmRes.Results[0].Name != "erdos_straus_mordell_mod1_family" {
		t.Fatalf("unexpected premise search output: %+v", pmRes)
	}
}
