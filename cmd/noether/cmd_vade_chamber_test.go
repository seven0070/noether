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

func TestVADETimeChamberLiveCLI(t *testing.T) {
	leanBin := findLeanForCLITest(t)
	lakeDir := findSubstrateDirForPilotCLITest(t)
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"time-chamber",
			"--subject=" + subjectRoot,
			"--out=" + outDir,
			"--verify-lean=true",
			"--lean-bin=" + leanBin,
			"--lake-dir=" + lakeDir,
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("time-chamber --verify-lean --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.TimeChamberReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal time-chamber json: %v\nstdout:\n%s", err, out)
	}
	if rep.Phase != string(vade.ChamberPhaseLedgerGated) {
		t.Fatalf("phase=%q, want %q", rep.Phase, vade.ChamberPhaseLedgerGated)
	}
	if len(rep.GuildReports) != 5 {
		t.Fatalf("guild_reports=%d, want 5", len(rep.GuildReports))
	}
	if rep.PromotedCount < 4 {
		t.Fatalf("promoted_count=%d, want >= 4", rep.PromotedCount)
	}
	if rep.RejectedCount < 1 {
		t.Fatalf("rejected_count=%d, want >= 1", rep.RejectedCount)
	}
	if !rep.LedgerIntact || !rep.TamperCheckDetected {
		t.Fatalf("ledger check failed: intact=%v tamper_detected=%v", rep.LedgerIntact, rep.TamperCheckDetected)
	}
	if !rep.SubjectUntouched || !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty {
		t.Fatalf("safety invariant failure: untouched=%v all_gates=%v honesty=%v",
			rep.SubjectUntouched, rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	}
	for _, k := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard", "goldbach", "twin_primes", "legendre"} {
		if rep.OpenConjectureStatuses[k] != "OPEN_UNSOLVED" {
			t.Fatalf("unexpected status for %q: %q", k, rep.OpenConjectureStatuses[k])
		}
	}

	snapPath := filepath.Join(outDir, "chamber_snapshot.json")
	snapData, err := os.ReadFile(snapPath)
	if err != nil {
		t.Fatalf("read chamber_snapshot.json: %v", err)
	}
	var snap vade.ChamberSnapshotEnvelope
	if err := json.Unmarshal(snapData, &snap); err != nil {
		t.Fatalf("parse chamber_snapshot.json: %v", err)
	}
	if !snap.Ledger.Intact || snap.Ledger.Entries < 5 || snap.ChecksumSHA256 == "" {
		t.Fatalf("unexpected snapshot envelope: intact=%v entries=%d checksum=%q",
			snap.Ledger.Intact, snap.Ledger.Entries, snap.ChecksumSHA256)
	}

	ledgerPath := filepath.Join(outDir, "neuro_civ_ledger_export.json")
	ledgerData, err := os.ReadFile(ledgerPath)
	if err != nil {
		t.Fatalf("read neuro_civ_ledger_export.json: %v", err)
	}
	var ledgerExport map[string]any
	if err := json.Unmarshal(ledgerData, &ledgerExport); err != nil {
		t.Fatalf("parse neuro_civ_ledger_export.json: %v", err)
	}
	if ledgerExport["schema"] != "neuro-civ-export-v1" {
		t.Fatalf("ledger export schema=%v, want neuro-civ-export-v1", ledgerExport["schema"])
	}
}

func TestVADETimeChamberShadowAndHelpCLI(t *testing.T) {
	subjectRoot := filepath.Join("..", "..")
	outDir := t.TempDir()

	code, out := captureStdoutForVADECoveringTest(t, func() int {
		return cmdVADE([]string{
			"time-chamber",
			"--subject=" + subjectRoot,
			"--out=" + outDir,
			"--verify-lean=false",
			"--shadow=true",
			"--json",
		})
	})
	if code != 0 {
		t.Fatalf("time-chamber --verify-lean=false --shadow=true --json exit=%d, want 0\nstdout:\n%s", code, out)
	}

	var rep vade.TimeChamberReport
	if err := json.Unmarshal([]byte(out), &rep); err != nil {
		t.Fatalf("unmarshal shadow time-chamber json: %v\nstdout:\n%s", err, out)
	}
	if rep.Phase != string(vade.ChamberPhaseShadow) {
		t.Fatalf("shadow phase=%q, want %q", rep.Phase, vade.ChamberPhaseShadow)
	}
	if len(rep.GuildReports) != 5 {
		t.Fatalf("shadow guild_reports=%d, want 5", len(rep.GuildReports))
	}
	if !rep.LedgerIntact || !rep.TamperCheckDetected || !rep.SubjectUntouched || !rep.OpenConjectureHonesty {
		t.Fatalf("shadow invariant failure: intact=%v tamper=%v untouched=%v honesty=%v",
			rep.LedgerIntact, rep.TamperCheckDetected, rep.SubjectUntouched, rep.OpenConjectureHonesty)
	}

	if code := cmdVADE([]string{"time-chamber", "--time-dilation=0"}); code != 2 {
		t.Fatalf("time-chamber --time-dilation=0 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"time-chamber", "--inside-days=-1"}); code != 2 {
		t.Fatalf("time-chamber --inside-days=-1 exit=%d, want 2", code)
	}
	if code := cmdVADE([]string{"time-chamber", "--timeout=0"}); code != 2 {
		t.Fatalf("time-chamber --timeout=0 exit=%d, want 2", code)
	}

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
	if helpCode != 0 || !strings.Contains(buf.String(), "time-chamber") {
		t.Fatalf("expected time-chamber in vade help output (code=%d)", helpCode)
	}
}
