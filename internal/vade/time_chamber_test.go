package vade

import (
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestTimeChamberLedgerAndTamper(t *testing.T) {
	// Empty chain is intact with genesis head hash.
	intact, head, err := VerifyChamberLedgerChain(nil)
	if err != nil || !intact || head != strings.Repeat("0", 64) {
		t.Fatalf("empty chain = (%t, %q, %v), want (true, genesis, nil)", intact, head, err)
	}

	e0 := ChamberLedgerEntry{
		Seq:       0,
		InsideDay: 0,
		Type:      "chamber_init",
		Data:      map[string]any{"domain": "Whole Mathematics", "seed": float64(2026)},
		PrevHash:  strings.Repeat("0", 64),
	}
	e0.Hash = ComputeChamberLedgerHash(e0)

	e1 := ChamberLedgerEntry{
		Seq:         1,
		InsideDay:   5,
		Type:        "guild_task_packet",
		Data:        map[string]any{"task_id": "tc-proof-001", "status": "PASSED"},
		PrevHash:    e0.Hash,
		ParentAHash: e0.Hash,
	}
	e1.Hash = ComputeChamberLedgerHash(e1)

	e2 := ChamberLedgerEntry{
		Seq:         2,
		InsideDay:   10,
		Type:        "guild_task_packet",
		Data:        map[string]any{"task_id": "tc-nt-001", "status": "PASSED"},
		PrevHash:    e1.Hash,
		ParentAHash: e0.Hash,
		ParentBHash: e1.Hash,
	}
	e2.Hash = ComputeChamberLedgerHash(e2)

	chain := []ChamberLedgerEntry{e0, e1, e2}
	intact, head, err = VerifyChamberLedgerChain(chain)
	if err != nil || !intact || head != e2.Hash {
		t.Fatalf("valid chain = (%t, %q, %v), want (true, %q, nil)", intact, head, err, e2.Hash)
	}

	// Deterministic hash check.
	if got := ComputeChamberLedgerHash(e1); got != e1.Hash {
		t.Fatalf("non-deterministic hash: got %q, want %q", got, e1.Hash)
	}

	// Tamper data in middle entry -> must fail verification.
	tampered := []ChamberLedgerEntry{e0, e1, e2}
	tampered[1].Data = map[string]any{"task_id": "tc-proof-001", "status": "TAMPERED"}
	if ok, _, err := VerifyChamberLedgerChain(tampered); ok || err == nil {
		t.Fatalf("expected tamper detection on modified data, got ok=%t err=%v", ok, err)
	}

	// Break prev_hash link -> must fail verification.
	brokenLink := []ChamberLedgerEntry{e0, e1, e2}
	brokenLink[2].PrevHash = strings.Repeat("a", 64)
	if ok, _, err := VerifyChamberLedgerChain(brokenLink); ok || err == nil {
		t.Fatalf("expected tamper detection on broken prev_hash, got ok=%t err=%v", ok, err)
	}

	// Break sequential seq -> must fail verification.
	badSeq := []ChamberLedgerEntry{e0, e1, e2}
	badSeq[2].Seq = 99
	if ok, _, err := VerifyChamberLedgerChain(badSeq); ok || err == nil {
		t.Fatalf("expected tamper detection on bad seq, got ok=%t err=%v", ok, err)
	}
}

func TestTimeChamberSnapshotRoundTrip(t *testing.T) {
	tmp := t.TempDir()
	snapPath := filepath.Join(tmp, "noether-chamber-snapshot-day-0.json")

	genesis := ChamberLedgerEntry{
		Seq:       0,
		InsideDay: 0,
		Type:      "snapshot_genesis",
		Data:      map[string]any{"note": "day-0 baseline"},
		PrevHash:  strings.Repeat("0", 64),
	}
	genesis.Hash = ComputeChamberLedgerHash(genesis)

	env := &ChamberSnapshotEnvelope{
		Snapshot: ChamberSnapshotBody{
			Version:  1,
			Seed:     2026,
			RNGState: 123456789,
			Chamber: map[string]any{
				"settings": DefaultTimeChamberSettings(),
				"profile":  DefaultTimeChamberProfile(),
			},
			Civ: map[string]any{
				"name": "Noether Test Civ",
			},
			Ledger: []ChamberLedgerEntry{genesis},
		},
	}

	sum, err := ExportChamberSnapshot(env, snapPath)
	if err != nil {
		t.Fatalf("ExportChamberSnapshot failed: %v", err)
	}
	if len(sum) != 64 {
		t.Fatalf("expected 64-char sha256 checksum, got %q", sum)
	}

	loaded, err := ImportChamberSnapshot(snapPath)
	if err != nil {
		t.Fatalf("ImportChamberSnapshot failed: %v", err)
	}
	if loaded.ChecksumSHA256 != sum {
		t.Fatalf("checksum mismatch: got %q, want %q", loaded.ChecksumSHA256, sum)
	}
	if !loaded.Ledger.Intact || loaded.Ledger.Entries != 1 || loaded.Ledger.HeadHash != genesis.Hash {
		t.Fatalf("unexpected ledger summary: %+v", loaded.Ledger)
	}
	if loaded.Snapshot.Seed != 2026 || loaded.Snapshot.Version != 1 {
		t.Fatalf("unexpected snapshot metadata: version=%d seed=%d", loaded.Snapshot.Version, loaded.Snapshot.Seed)
	}

	// Verify checksum mismatch is strictly rejected.
	raw, err := os.ReadFile(snapPath)
	if err != nil {
		t.Fatalf("read snapshot: %v", err)
	}
	var parsed map[string]any
	if err := json.Unmarshal(raw, &parsed); err != nil {
		t.Fatalf("unmarshal snapshot: %v", err)
	}
	parsed["checksum_sha256"] = strings.Repeat("f", 64)
	badBytes, err := json.MarshalIndent(parsed, "", "  ")
	if err != nil {
		t.Fatalf("marshal bad snapshot: %v", err)
	}
	badPath := filepath.Join(tmp, "bad_checksum.json")
	if err := os.WriteFile(badPath, badBytes, 0o644); err != nil {
		t.Fatalf("write bad snapshot: %v", err)
	}
	if _, err := ImportChamberSnapshot(badPath); err == nil {
		t.Fatal("expected ImportChamberSnapshot to reject mismatched checksum_sha256")
	}
}

func TestTimeChamberGuildShadowNoLean(t *testing.T) {
	subjectDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(subjectDir, "sample.txt"), []byte("immutable subject\n"), 0o644); err != nil {
		t.Fatalf("seed subject dir: %v", err)
	}
	outDir := t.TempDir()

	// First create a day-0 snapshot to confirm inheritance and ledger appending.
	seedSnap := filepath.Join(outDir, "day0.json")
	g := ChamberLedgerEntry{
		Seq:       0,
		InsideDay: 0,
		Type:      "chamber_init",
		Data:      map[string]any{"seed": float64(2026)},
		PrevHash:  strings.Repeat("0", 64),
	}
	g.Hash = ComputeChamberLedgerHash(g)
	if _, err := ExportChamberSnapshot(&ChamberSnapshotEnvelope{
		Snapshot: ChamberSnapshotBody{
			Version: 1,
			Seed:    2026,
			Chamber: map[string]any{"profile": DefaultTimeChamberProfile()},
			Civ:     map[string]any{"name": "Shadow Guild"},
			Ledger:  []ChamberLedgerEntry{g},
		},
	}, seedSnap); err != nil {
		t.Fatalf("export seed snapshot: %v", err)
	}

	rep, err := RunTimeChamberGuild(context.Background(), TimeChamberOptions{
		SubjectRoot:  subjectDir,
		SnapshotIn:   seedSnap,
		OutDir:       outDir,
		Domain:       "Whole Mathematics",
		TimeDilation: 365,
		InsideDays:   30,
		Seed:         2026,
		VerifyLean:   false,
		Shadow:       true,
	})
	if err != nil {
		t.Fatalf("RunTimeChamberGuild (shadow) failed: %v", err)
	}
	if rep.Phase != string(ChamberPhaseShadow) {
		t.Fatalf("Phase = %q, want %q", rep.Phase, ChamberPhaseShadow)
	}
	if len(rep.GuildReports) != 5 {
		t.Fatalf("len(GuildReports) = %d, want 5", len(rep.GuildReports))
	}
	for _, gr := range rep.GuildReports {
		if gr.GateStatus != "PASSED" {
			t.Fatalf("guild %q gate failed: %s (%s)", gr.Profession, gr.GateStatus, gr.Summary)
		}
	}
	if rep.RejectedCount < 1 {
		t.Fatalf("expected sorry trap rejection (RejectedCount >= 1), got %d", rep.RejectedCount)
	}
	if !rep.LedgerIntact || !rep.TamperCheckDetected {
		t.Fatalf("ledger flags invalid: intact=%t tamper_detected=%t", rep.LedgerIntact, rep.TamperCheckDetected)
	}
	// Inherited 1 entry + 6 task packets + 1 round summary = 8 entries.
	if rep.LedgerEntries != 8 {
		t.Fatalf("LedgerEntries = %d, want 8", rep.LedgerEntries)
	}
	if !rep.SubjectUntouched {
		t.Fatal("expected SubjectUntouched == true")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatal("expected AllSoundnessGatesPassed == true in shadow mode")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("expected OpenConjectureHonesty == true")
	}
	for _, name := range []string{"erdos_straus", "collatz", "beal", "odd_perfect", "brocard", "goldbach", "twin_primes", "legendre"} {
		if rep.OpenConjectureStatuses[name] != "OPEN_UNSOLVED" {
			t.Fatalf("conjecture %q status = %q, want OPEN_UNSOLVED", name, rep.OpenConjectureStatuses[name])
		}
	}
	// Verify all exported artifacts exist and neuro_civ_ledger_export.json has schema neuro-civ-export-v1.
	for _, p := range []string{rep.SnapshotOutPath, rep.LedgerExportPath, rep.ReportJSONPath, rep.ReportMDPath} {
		if p == "" {
			t.Fatal("expected non-empty exported artifact path")
		}
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("exported artifact %q missing: %v", p, err)
		}
	}
	exportRaw, err := os.ReadFile(rep.LedgerExportPath)
	if err != nil {
		t.Fatalf("read ledger export: %v", err)
	}
	var exportObj map[string]any
	if err := json.Unmarshal(exportRaw, &exportObj); err != nil {
		t.Fatalf("unmarshal ledger export: %v", err)
	}
	if exportObj["schema"] != "neuro-civ-export-v1" {
		t.Fatalf("ledger export schema = %v, want neuro-civ-export-v1", exportObj["schema"])
	}
	if _, err := ImportChamberSnapshot(rep.SnapshotOutPath); err != nil {
		t.Fatalf("exported snapshot failed re-import: %v", err)
	}
}

func TestTimeChamberGuildLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skipf("lean not found in PATH; skipping live Lean 4.37.1 Phase 3 test: %v", err)
	}

	repoRoot := filepath.Clean(filepath.Join("..", ".."))
	lakeDir := filepath.Join(repoRoot, "substrate")
	if info, statErr := os.Stat(lakeDir); statErr != nil || !info.IsDir() {
		lakeDir = ""
	}
	outDir := t.TempDir()

	rep, err := RunTimeChamberGuild(context.Background(), TimeChamberOptions{
		SubjectRoot:  repoRoot,
		OutDir:       outDir,
		Domain:       "Whole Mathematics",
		TimeDilation: 365,
		InsideDays:   30,
		Seed:         2026,
		VerifyLean:   true,
		Shadow:       false,
		LeanBin:      leanBin,
		LakeDir:      lakeDir,
	})
	if err != nil {
		t.Fatalf("RunTimeChamberGuild (live Lean) failed: %v", err)
	}
	if rep.Phase != string(ChamberPhaseLedgerGated) {
		t.Fatalf("Phase = %q, want %q", rep.Phase, ChamberPhaseLedgerGated)
	}
	if len(rep.GuildReports) != 5 {
		t.Fatalf("len(GuildReports) = %d, want 5", len(rep.GuildReports))
	}
	if rep.PromotedCount < 4 {
		t.Fatalf("PromotedCount = %d, want >= 4", rep.PromotedCount)
	}
	if rep.RejectedCount < 1 {
		t.Fatalf("RejectedCount = %d, want >= 1", rep.RejectedCount)
	}
	if lakeDir != "" && !rep.SubstrateSmokePassed {
		t.Fatalf("expected SubstrateSmokePassed == true when substrate/ exists")
	}
	if !rep.LedgerIntact || !rep.TamperCheckDetected {
		t.Fatalf("ledger flags invalid: intact=%t tamper_detected=%t", rep.LedgerIntact, rep.TamperCheckDetected)
	}
	if !rep.SubjectUntouched {
		t.Fatal("expected SubjectUntouched == true")
	}
	if !rep.AllSoundnessGatesPassed {
		t.Fatal("expected AllSoundnessGatesPassed == true")
	}
	if !rep.OpenConjectureHonesty {
		t.Fatal("expected OpenConjectureHonesty == true")
	}
}
