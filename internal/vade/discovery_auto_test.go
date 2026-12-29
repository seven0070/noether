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

func TestDiscoveryAutoDeterministicSessionAndUCB(t *testing.T) {
	ctx := context.Background()
	nonLeanFamilies := []string{
		"bounded_forall_exists",
		"identity_polynomial",
		"counterexample_hunt",
		"sat_random",
		"sat_pigeonhole",
	}

	dir1 := t.TempDir()
	cfg1 := DefaultAutonomousDiscoveryConfig(dir1)
	cfg1.Seed = 42
	cfg1.Families = nonLeanFamilies
	cfg1.MaxRuns = 16
	cfg1.MaxWallSeconds = 60

	rep1, err := RunAutonomousDiscovery(ctx, cfg1)
	if err != nil {
		t.Fatalf("RunAutonomousDiscovery #1 failed: %v", err)
	}
	if rep1.Runs != 16 {
		t.Fatalf("runs = %d, want 16", rep1.Runs)
	}
	if rep1.State != "completed" {
		t.Fatalf("state = %q, want completed", rep1.State)
	}
	if rep1.FalsePromotions != 0 {
		t.Fatalf("false_promotions = %d, want 0", rep1.FalsePromotions)
	}
	if rep1.Verdicts[string(DiscoveryVerdictCertified)] < 1 {
		t.Fatalf("expected CERTIFIED >= 1, got verdicts=%v", rep1.Verdicts)
	}
	if rep1.Verdicts[string(DiscoveryVerdictRefuted)] < 1 {
		t.Fatalf("expected REFUTED >= 1, got verdicts=%v", rep1.Verdicts)
	}
	if rep1.Verdicts[string(DiscoveryVerdictUnknown)] < 1 {
		t.Fatalf("expected UNKNOWN >= 1, got verdicts=%v", rep1.Verdicts)
	}

	// Verify UCB1 deprioritizes low-yield counterexample_hunt without treating UNKNOWN as falsity.
	ceStats := rep1.FamilyStats["counterexample_hunt"]
	if ceStats.Pulls == 0 || ceStats.Rate != 0 {
		t.Fatalf("expected counterexample_hunt pulls>0 and rate=0, got %+v", ceStats)
	}
	if ceStats.Verdicts[string(DiscoveryVerdictRefuted)] != 0 {
		t.Fatalf("counterexample_hunt UNKNOWN must not be treated as REFUTED: %+v", ceStats)
	}
	bfStats := rep1.FamilyStats["bounded_forall_exists"]
	if ceStats.Pulls >= bfStats.Pulls {
		t.Fatalf("expected UCB1 to deprioritize counterexample_hunt (%d pulls) below bounded_forall_exists (%d pulls)",
			ceStats.Pulls, bfStats.Pulls)
	}

	// Verify Merkle root and output files.
	if !strings.HasPrefix(rep1.LedgerMerkleRoot, "sha256:") || len(rep1.LedgerMerkleRoot) != 71 {
		t.Fatalf("invalid ledger_merkle_root: %q", rep1.LedgerMerkleRoot)
	}
	if _, err := os.Stat(rep1.ReportPath); err != nil {
		t.Fatalf("missing session-report.json: %v", err)
	}
	sumBytes, err := os.ReadFile(rep1.SummaryPath)
	if err != nil {
		t.Fatalf("missing session-summary.txt: %v", err)
	}
	if !strings.Contains(string(sumBytes), "Noether Discovery autonomous session") ||
		!strings.Contains(string(sumBytes), "ledger_merkle_root="+rep1.LedgerMerkleRoot) {
		t.Fatalf("unexpected session-summary.txt content:\n%s", string(sumBytes))
	}

	// Determinism check: identical seed in a fresh directory produces identical verdicts and pulls.
	dir2 := t.TempDir()
	cfg2 := DefaultAutonomousDiscoveryConfig(dir2)
	cfg2.Seed = 42
	cfg2.Families = nonLeanFamilies
	cfg2.MaxRuns = 16
	cfg2.MaxWallSeconds = 60
	rep2, err := RunAutonomousDiscovery(ctx, cfg2)
	if err != nil {
		t.Fatalf("RunAutonomousDiscovery #2 failed: %v", err)
	}
	for _, fam := range nonLeanFamilies {
		if rep1.FamilyStats[fam].Pulls != rep2.FamilyStats[fam].Pulls {
			t.Fatalf("nondeterministic pulls for %s: %d vs %d", fam, rep1.FamilyStats[fam].Pulls, rep2.FamilyStats[fam].Pulls)
		}
	}
}

func TestDiscoveryAutoStopFileAndResumeDedup(t *testing.T) {
	ctx := context.Background()

	// Uncapped guardrail test: must refuse when MaxRuns<=0, MaxWallSeconds<=0, and StopFile=="".
	uncapped := AutonomousDiscoveryConfig{
		StateDir: t.TempDir(),
	}
	if _, err := RunAutonomousDiscovery(ctx, uncapped); err == nil {
		t.Fatalf("expected uncapped session to be refused")
	}

	dir := t.TempDir()
	stopPath := filepath.Join(dir, "STOP")
	fams := []string{"bounded_forall_exists", "identity_polynomial", "sat_random"}

	// Phase 1: run 4 cycles.
	cfg := DefaultAutonomousDiscoveryConfig(dir)
	cfg.Families = fams
	cfg.MaxRuns = 4
	cfg.StopFile = stopPath
	rep1, err := RunAutonomousDiscovery(ctx, cfg)
	if err != nil {
		t.Fatalf("phase 1 failed: %v", err)
	}
	if rep1.Runs != 4 || rep1.State != "completed" {
		t.Fatalf("phase 1 unexpected: runs=%d state=%q", rep1.Runs, rep1.State)
	}

	// Phase 2: create STOP file and attempt to run up to 8 -> must stop immediately at 4.
	if err := os.WriteFile(stopPath, []byte("stop\n"), 0o644); err != nil {
		t.Fatalf("write STOP file: %v", err)
	}
	cfg.MaxRuns = 8
	rep2, err := RunAutonomousDiscovery(ctx, cfg)
	if err != nil {
		t.Fatalf("phase 2 failed: %v", err)
	}
	if rep2.State != "stopped" || rep2.StopReason != "stop_file" || rep2.Runs != 4 {
		t.Fatalf("expected immediate stop_file halt at 4 runs, got state=%q reason=%q runs=%d",
			rep2.State, rep2.StopReason, rep2.Runs)
	}

	// Phase 3: remove STOP file, add a duplicate inbox problem matching run 1, and resume to 8.
	if err := os.Remove(stopPath); err != nil {
		t.Fatalf("remove STOP file: %v", err)
	}
	inboxDir := filepath.Join(dir, "inbox")
	if err := os.MkdirAll(inboxDir, 0o755); err != nil {
		t.Fatalf("mkdir inbox: %v", err)
	}
	store, err := OpenDiscoveryStore(cfg.StoreDir)
	if err != nil {
		t.Fatalf("open store: %v", err)
	}
	receipts, err := store.LoadReceipts()
	if err != nil || len(receipts) == 0 {
		t.Fatalf("expected committed receipts, err=%v len=%d", err, len(receipts))
	}
	firstFrozen, err := store.LoadFrozenProblem(receipts[0].RunID)
	if err != nil {
		t.Fatalf("load first frozen problem: %v", err)
	}
	dupBytes, _ := json.Marshal(firstFrozen.Spec)
	if err := os.WriteFile(filepath.Join(inboxDir, "01-dup.json"), dupBytes, 0o644); err != nil {
		t.Fatalf("write dup inbox spec: %v", err)
	}
	cfg.InboxDir = inboxDir
	rep3, err := RunAutonomousDiscovery(ctx, cfg)
	if err != nil {
		t.Fatalf("phase 3 resume failed: %v", err)
	}
	if rep3.Runs != 8 || rep3.FalsePromotions != 0 {
		t.Fatalf("phase 3 unexpected: runs=%d false_promotions=%d", rep3.Runs, rep3.FalsePromotions)
	}
	if rep3.DedupSkips < 1 {
		t.Fatalf("expected DedupSkips >= 1 from duplicate inbox spec, got %d", rep3.DedupSkips)
	}
	finalReceipts, err := store.LoadReceipts()
	if err != nil {
		t.Fatalf("load final receipts: %v", err)
	}
	if len(finalReceipts) != 8 {
		t.Fatalf("expected exactly 8 committed receipts without duplicates, got %d", len(finalReceipts))
	}
}

func TestDiscoveryAutoCorruptCheckpointQuarantine(t *testing.T) {
	ctx := context.Background()
	dir := t.TempDir()
	fams := []string{"bounded_forall_exists", "identity_polynomial", "sat_pigeonhole"}

	cfg := DefaultAutonomousDiscoveryConfig(dir)
	cfg.Families = fams
	cfg.MaxRuns = 4
	if _, err := RunAutonomousDiscovery(ctx, cfg); err != nil {
		t.Fatalf("initial run failed: %v", err)
	}

	// Corrupt checkpoint.json on disk.
	cpPath := filepath.Join(dir, "checkpoint.json")
	if err := os.WriteFile(cpPath, []byte("{corrupt-json"), 0o644); err != nil {
		t.Fatalf("corrupt checkpoint write: %v", err)
	}

	// Resume to 8 runs -> must quarantine corrupt checkpoint and rebuild from store receipts.
	cfg.MaxRuns = 8
	rep, err := RunAutonomousDiscovery(ctx, cfg)
	if err != nil {
		t.Fatalf("resume after corrupt checkpoint failed: %v", err)
	}
	if rep.CorruptCheckpointsQuarantined != 1 {
		t.Fatalf("CorruptCheckpointsQuarantined = %d, want 1", rep.CorruptCheckpointsQuarantined)
	}
	if rep.Runs != 8 || rep.FalsePromotions != 0 {
		t.Fatalf("unexpected rebuilt report: runs=%d false_promotions=%d", rep.Runs, rep.FalsePromotions)
	}

	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("readdir state_dir: %v", err)
	}
	foundQuarantine := false
	for _, e := range entries {
		if strings.HasPrefix(e.Name(), "checkpoint.corrupt.") && strings.HasSuffix(e.Name(), ".json") {
			foundQuarantine = true
			break
		}
	}
	if !foundQuarantine {
		t.Fatalf("expected quarantined checkpoint.corrupt.*.json file in %s", dir)
	}
}

func TestDiscoveryAutoConfigLoadAndInboxAlias(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "autonomous-config.json")
	raw := `{
  "schema": "noether.autonomous-config/v1",
  "seed": 7,
  "families": ["identity_polynomial", "bounded_forall_exists"],
  "inbox_dir": null,
  "per_run_budget": {"wall_seconds": 15, "tactic_steps": 20000},
  "max_runs": 4,
  "max_wall_seconds": 60,
  "checkpoint_interval": 1,
  "state_dir": ".noether-autonomous",
  "session_id": "test-session"
}`
	if err := os.WriteFile(cfgPath, []byte(raw), 0o644); err != nil {
		t.Fatalf("write config: %v", err)
	}
	cfg, err := LoadAutonomousDiscoveryConfig(cfgPath)
	if err != nil {
		t.Fatalf("LoadAutonomousDiscoveryConfig failed: %v", err)
	}
	if cfg.Seed != 7 || cfg.MaxRuns != 4 || cfg.SessionID != "test-session" {
		t.Fatalf("unexpected loaded config: %+v", cfg)
	}

	// Verify alias kind identity_search works via EvaluateDiscoveryProblem.
	spec := DiscoveryProblemSpec{
		ID:        "alias-id-1",
		Kind:      "identity_search",
		Lane:      "core",
		Statement: json.RawMessage(`"(x+1)^2 = x^2+2*x+1"`),
		Parameters: map[string]any{
			"lhs": "(x+1)**2",
			"rhs": "x**2+2*x+1",
		},
	}
	rec, err := EvaluateDiscoveryProblem(context.Background(), spec, filepath.Join(dir, "store"), "lean")
	if err != nil {
		t.Fatalf("EvaluateDiscoveryProblem failed: %v", err)
	}
	if rec.Verdict != DiscoveryVerdictCertified || !rec.Promoted {
		t.Fatalf("expected CERTIFIED+promoted for identity_search alias, got %+v", rec)
	}
}

func TestDiscoveryAutoLiveLeanSessionAndReplay(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not found on PATH; skipping live-Lean autonomous discovery test")
	}

	ctx := context.Background()
	dir := t.TempDir()
	cfg := DefaultAutonomousDiscoveryConfig(dir)
	cfg.Seed = 42
	cfg.MaxRuns = 16
	cfg.MaxWallSeconds = 120
	cfg.LeanBin = leanBin

	rep, err := RunAutonomousDiscovery(ctx, cfg)
	if err != nil {
		t.Fatalf("RunAutonomousDiscovery live Lean failed: %v", err)
	}
	if rep.Runs != 16 {
		t.Fatalf("runs = %d, want 16", rep.Runs)
	}
	if rep.FalsePromotions != 0 {
		t.Fatalf("false_promotions = %d, want 0", rep.FalsePromotions)
	}
	if rep.Verdicts[string(DiscoveryVerdictProved)] < 1 {
		t.Fatalf("expected PROVED >= 1 with live Lean, got verdicts=%v", rep.Verdicts)
	}
	if rep.Verdicts[string(DiscoveryVerdictCertified)] < 1 {
		t.Fatalf("expected CERTIFIED >= 1, got verdicts=%v", rep.Verdicts)
	}
	if rep.Verdicts[string(DiscoveryVerdictRefuted)] < 1 {
		t.Fatalf("expected REFUTED >= 1, got verdicts=%v", rep.Verdicts)
	}
	if len(rep.ProvedRunIDs) == 0 {
		t.Fatalf("expected at least one ProvedRunID for replay")
	}

	replay, err := ReplayDiscoveryRun(ctx, rep.StoreDir, rep.ProvedRunIDs[0], leanBin)
	if err != nil {
		t.Fatalf("ReplayDiscoveryRun(%s) failed: %v", rep.ProvedRunIDs[0], err)
	}
	if !replay.AllOK || !replay.VerdictMatch || replay.ReplayedVerdict != DiscoveryVerdictProved {
		t.Fatalf("replay of PROVED run failed: %+v", replay)
	}
}
