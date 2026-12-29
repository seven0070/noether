package vade

import (
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const (
	vlTestHelperASource = `namespace NoetherLib.HelperA

theorem helper_a_sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  match n % 4, hlt with
  | 0, _ => left; decide
  | 1, _ => right; decide
  | 2, _ => left; decide
  | 3, _ => right; decide

end NoetherLib.HelperA
`

	vlTestDependentBSource = `import NoetherLib.HelperA

namespace NoetherLib.DependentB

theorem dependent_b_sum_two_sq (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  have ha := NoetherLib.HelperA.helper_a_sq_mod4 a
  have hb := NoetherLib.HelperA.helper_a_sq_mod4 b
  omega

end NoetherLib.DependentB
`

	vlTestStagedOnlySource = `namespace NoetherLib.StagedOnly

theorem staged_only_add_zero (n : Nat) : n + 0 = n := by
  omega

end NoetherLib.StagedOnly
`
)

func TestVerifiedLibraryResolveNoetherHome(t *testing.T) {
	t.Setenv("NOETHER_HOME", "/tmp/env-noether-home")

	if got := ResolveNoetherHome("/tmp/override-home"); got != "/tmp/override-home" {
		t.Fatalf("override home: got %q, want /tmp/override-home", got)
	}
	if got := ResolveNoetherHome(""); got != "/tmp/env-noether-home" {
		t.Fatalf("env home: got %q, want /tmp/env-noether-home", got)
	}
	if got := VerifiedLibraryRoot("/tmp/override-home"); got != filepath.Join("/tmp/override-home", "library") {
		t.Fatalf("library root: got %q", got)
	}

	t.Setenv("NOETHER_HOME", "")
	fallback := ResolveNoetherHome("")
	if !strings.HasSuffix(fallback, ".noether") {
		t.Fatalf("default home %q does not end with .noether", fallback)
	}
}

func TestVerifiedLibraryValidationAndPurity(t *testing.T) {
	home := t.TempDir()
	ctx := context.Background()

	// Invalid module names (including path traversal).
	badNames := []string{"", "lowerCase", "../Escape", "Sub.Mod", "Bad/Name", "123Mod"}
	for _, name := range badNames {
		_, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
			Name:   name,
			Source: vlTestStagedOnlySource,
		}, LibraryPromoteOptions{LeanBin: "nonexistent-lean-bin"})
		if err == nil {
			t.Fatalf("expected invalid module name %q to be rejected", name)
		}
	}

	// Forbidden Lean tokens must be rejected before invoking Lean.
	forbiddenSnippets := []struct {
		label string
		src   string
	}{
		{"sorry", "theorem t : True := by sorry\n"},
		{"sorryAx", "theorem t : True := sorryAx True false\n"},
		{"admit", "theorem t : True := by admit\n"},
		{"native_decide", "theorem t : 1 = 1 := by native_decide\n"},
		{"ofReduceBool", "theorem t : True := ofReduceBool\n"},
		{"trustCompiler", "theorem t : True := trustCompiler\n"},
		{"axiom", "axiom bad_ax : False\ntheorem t : True := trivial\n"},
		{"partial", "partial def loop (n : Nat) : Nat := loop n\n"},
		{"unsafe", "unsafe def bad : Nat := 0\n"},
		{"extern", "@[extern \"c_fn\"] def bad : Nat := 0\n"},
		{"implemented_by", "@[implemented_by id] def bad (x : Nat) : Nat := x\n"},
		{"macro", "macro \"foo\" : term => `(0)\ntheorem t : True := trivial\n"},
		{"elab", "elab \"foo\" : term => pure default\ntheorem t : True := trivial\n"},
		{"syntax", "syntax \"foo\" : term\ntheorem t : True := trivial\n"},
		{"set_option", "set_option maxHeartbeats 1000\ntheorem t : True := trivial\n"},
		{"#exit", "#exit\ntheorem t : True := trivial\n"},
	}
	for _, tc := range forbiddenSnippets {
		_, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
			Name:   "BadMod",
			Source: tc.src,
		}, LibraryPromoteOptions{LeanBin: "nonexistent-lean-bin"})
		if err == nil {
			t.Fatalf("expected forbidden construct %q to be rejected", tc.label)
		}
	}

	// Untrusted imports must be rejected.
	badImports := []string{
		"import Mathlib\ntheorem t : True := trivial\n",
		"import Init.System.IO\ntheorem t : True := trivial\n",
		"import Lean\ntheorem t : True := trivial\n",
		"import NoetherLib../Evil\ntheorem t : True := trivial\n",
	}
	for _, src := range badImports {
		_, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
			Name:   "BadImportMod",
			Source: src,
		}, LibraryPromoteOptions{LeanBin: "nonexistent-lean-bin"})
		if err == nil {
			t.Fatalf("expected untrusted import in %q to be rejected", src)
		}
	}

	// Trusted imports (NoetherLib.<Mod> and NoetherSubstrate.<Mod>) pass static purity scan.
	if _, deps, err := vlValidateModuleSource("import NoetherLib.HelperA\nimport NoetherSubstrate.BealAndOddPerfect\ntheorem ok : True := trivial\n"); err != nil {
		t.Fatalf("expected trusted imports to pass validation: %v", err)
	} else if len(deps) != 1 || deps[0] != "HelperA" {
		t.Fatalf("unexpected NoetherLib deps: %v", deps)
	}

	// Cycle detection in topological sort fails closed.
	if _, err := vlTopoSortModules(map[string][]string{
		"ModA": {"ModB"},
		"ModB": {"ModA"},
	}); err == nil {
		t.Fatalf("expected cyclic NoetherLib dependency to fail closed")
	}

	// Missing Lean binary fails cleanly with lean_not_available.
	_, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
		Name:   "StagedOnly",
		Source: vlTestStagedOnlySource,
	}, LibraryPromoteOptions{LeanBin: "definitely-missing-lean-binary-xyz"})
	if err == nil || !strings.Contains(err.Error(), "lean_not_available") {
		t.Fatalf("expected lean_not_available error, got: %v", err)
	}
}

func TestVerifiedLibraryLedgerChainAndTamperDetection(t *testing.T) {
	home := t.TempDir()
	libRoot := VerifiedLibraryRoot(home)
	if err := os.MkdirAll(libRoot, 0o755); err != nil {
		t.Fatal(err)
	}

	// Uninitialized library is intact with 0 ledger entries.
	st, err := VerifyActiveLibrary(home)
	if err != nil {
		t.Fatalf("uninitialized VerifyActiveLibrary failed: %v", err)
	}
	if st.Initialized || !st.Intact || !st.LedgerIntact || st.LedgerEntries != 0 {
		t.Fatalf("unexpected uninitialized status: %+v", st)
	}

	// Append two chained entries.
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:      "PROMOTE",
		LibraryHash: strings.Repeat("a", 64),
		ParentHash:  "",
		Timestamp:   time.Now().UTC().Format(time.RFC3339),
	}); err != nil {
		t.Fatalf("append entry 1: %v", err)
	}
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:      "PROMOTE",
		LibraryHash: strings.Repeat("b", 64),
		ParentHash:  strings.Repeat("a", 64),
		Timestamp:   time.Now().UTC().Format(time.RFC3339),
	}); err != nil {
		t.Fatalf("append entry 2: %v", err)
	}

	count, intact, head, err := vlVerifyLedger(libRoot)
	if err != nil || !intact || count != 2 || head == "" {
		t.Fatalf("expected intact 2-entry ledger, got count=%d intact=%t head=%q err=%v", count, intact, head, err)
	}

	// Tamper a byte in ledger.jsonl -> must fail closed!
	ledgerPath := filepath.Join(libRoot, "ledger.jsonl")
	raw, err := os.ReadFile(ledgerPath)
	if err != nil {
		t.Fatal(err)
	}
	tampered := strings.Replace(string(raw), "PROMOTE", "ROLLBACK", 1)
	if err := os.WriteFile(ledgerPath, []byte(tampered), 0o644); err != nil {
		t.Fatal(err)
	}

	_, intact, _, err = vlVerifyLedger(libRoot)
	if err == nil || intact {
		t.Fatalf("expected tampered ledger to fail closed, got intact=%t err=%v", intact, err)
	}
	st, err = VerifyActiveLibrary(home)
	if err == nil || st.Intact || st.LedgerIntact {
		t.Fatalf("expected VerifyActiveLibrary to fail closed on tampered ledger, got status=%+v err=%v", st, err)
	}
}

func TestVerifiedLibraryReleaseLockOpenConjectureSeparation(t *testing.T) {
	lock, err := BuildBaselineReleaseLock("", "nonexistent-lean")
	if err != nil {
		t.Fatalf("BuildBaselineReleaseLock failed: %v", err)
	}
	if lock.Schema != vlLockSchema {
		t.Fatalf("unexpected schema %q", lock.Schema)
	}
	if len(lock.OpenConjectureStatuses) != 12 {
		t.Fatalf("expected 12 open conjectures, got %d", len(lock.OpenConjectureStatuses))
	}
	for id, status := range lock.OpenConjectureStatuses {
		if status != guOpenUnsolvedStatus {
			t.Fatalf("conjecture %q has status %q, want %q", id, status, guOpenUnsolvedStatus)
		}
	}
	if err := VerifyLibraryReleaseLock(lock); err != nil {
		t.Fatalf("VerifyLibraryReleaseLock failed: %v", err)
	}

	outPath := filepath.Join(t.TempDir(), "library.lock.json")
	if err := WriteLibraryReleaseLock(lock, outPath); err != nil {
		t.Fatalf("WriteLibraryReleaseLock failed: %v", err)
	}
	raw, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatal(err)
	}
	var parsed LibraryReleaseLock
	if err := json.Unmarshal(raw, &parsed); err != nil {
		t.Fatalf("parse written release lock: %v", err)
	}
	if err := VerifyLibraryReleaseLock(&parsed); err != nil {
		t.Fatalf("VerifyLibraryReleaseLock on parsed file failed: %v", err)
	}

	// Mutating any open conjecture away from OPEN_UNSOLVED must fail verification.
	parsed.OpenConjectureStatuses["collatz"] = "SOLVED"
	if err := VerifyLibraryReleaseLock(&parsed); err == nil {
		t.Fatalf("expected VerifyLibraryReleaseLock to reject non-OPEN_UNSOLVED status")
	}
}

func TestVerifiedLibraryPromoteCompoundTamperRollbackLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skipf("lean binary not available in PATH; skipping live-Lean verified library test: %v", err)
	}

	ctx := context.Background()
	home := t.TempDir()
	opts := LibraryPromoteOptions{
		LeanBin: leanBin,
		Timeout: 90 * time.Second,
	}

	// 1. Promote HelperA (helper_a_sq_mod4).
	resA, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
		Name:       "HelperA",
		Source:     vlTestHelperASource,
		ReceiptRef: "rcpt-helper-a",
		Domain:     "number_theory",
	}, opts)
	if err != nil {
		t.Fatalf("promote HelperA failed: %v", err)
	}
	if !resA.Promoted || !resA.Activated || resA.ApprovalRequired {
		t.Fatalf("unexpected HelperA promote result: %+v", resA)
	}
	if resA.LibraryHash == "" || resA.ParentHash != "" {
		t.Fatalf("unexpected hashes for HelperA: hash=%q parent=%q", resA.LibraryHash, resA.ParentHash)
	}
	hashA := resA.LibraryHash

	// Verify human approval gate stages without activating.
	stagedOpts := opts
	stagedOpts.RequireHumanApproval = true
	stagedOpts.HumanApproved = false
	resStaged, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
		Name:       "StagedOnly",
		Source:     vlTestStagedOnlySource,
		ReceiptRef: "rcpt-staged-only",
		Domain:     "number_theory",
	}, stagedOpts)
	if err != nil {
		t.Fatalf("staged promote failed: %v", err)
	}
	if !resStaged.Promoted || resStaged.Activated || !resStaged.ApprovalRequired {
		t.Fatalf("expected staged-only approval-gated result, got: %+v", resStaged)
	}
	stAfterStage, err := VerifyActiveLibrary(home)
	if err != nil || !stAfterStage.Intact || stAfterStage.ActiveLibraryHash != hashA {
		t.Fatalf("active library should remain hashA after unapproved stage, got %+v err=%v", stAfterStage, err)
	}

	// 2. Promote DependentB importing NoetherLib.HelperA and proving dependent_b_sum_two_sq.
	resB, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
		Name:       "DependentB",
		Source:     vlTestDependentBSource,
		ReceiptRef: "rcpt-dependent-b",
		Domain:     "number_theory",
	}, opts)
	if err != nil {
		t.Fatalf("promote DependentB failed: %v", err)
	}
	if !resB.Promoted || !resB.Activated {
		t.Fatalf("unexpected DependentB promote result: %+v", resB)
	}
	if resB.ParentHash != hashA || resB.LibraryHash == "" || resB.LibraryHash == hashA {
		t.Fatalf("expected DependentB parent=%q and distinct hash, got hash=%q parent=%q", hashA, resB.LibraryHash, resB.ParentHash)
	}
	hashB := resB.LibraryHash

	// 3. Verify active library (Intact == true, ModuleCount == 2, ParentHash == hashA).
	stB, err := VerifyActiveLibrary(home)
	if err != nil {
		t.Fatalf("VerifyActiveLibrary after DependentB failed: %v", err)
	}
	if !stB.Initialized || !stB.Intact || !stB.LedgerIntact {
		t.Fatalf("expected intact active library, got: %+v", stB)
	}
	if stB.ActiveLibraryHash != hashB || stB.ParentHash != hashA || stB.ModuleCount != 2 {
		t.Fatalf("unexpected active library state: %+v", stB)
	}

	// 4. Tamper DependentB.lean inside versions/<hashB>/ -> VerifyActiveLibrary MUST FAIL CLOSED!
	depBPath := filepath.Join(VerifiedLibraryRoot(home), "versions", hashB, "NoetherLib", "DependentB.lean")
	if err := os.Chmod(depBPath, 0o644); err != nil {
		t.Fatalf("chmod DependentB.lean for tamper test: %v", err)
	}
	origBytes, err := os.ReadFile(depBPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(depBPath, append(origBytes, []byte("\n-- tampered\n")...), 0o644); err != nil {
		t.Fatal(err)
	}

	stTampered, err := VerifyActiveLibrary(home)
	if err == nil || stTampered.Intact {
		t.Fatalf("expected VerifyActiveLibrary to FAIL CLOSED on tampered DependentB.lean, got status=%+v err=%v", stTampered, err)
	}
	if _, lerr := ExportLibraryReleaseLock(home, ""); lerr == nil {
		t.Fatalf("expected ExportLibraryReleaseLock to fail closed on tampered active library")
	}

	// 5. Rollback to <hashA> -> succeeds and restores Intact == true with ActiveLibraryHash == hashA!
	stRolled, err := RollbackVerifiedLibrary(home, hashA)
	if err != nil {
		t.Fatalf("RollbackVerifiedLibrary to hashA failed: %v", err)
	}
	if !stRolled.Intact || !stRolled.LedgerIntact || stRolled.ActiveLibraryHash != hashA || stRolled.ModuleCount != 1 {
		t.Fatalf("unexpected rolled-back status: %+v", stRolled)
	}
	stAfterRollback, err := VerifyActiveLibrary(home)
	if err != nil || !stAfterRollback.Intact || stAfterRollback.ActiveLibraryHash != hashA {
		t.Fatalf("VerifyActiveLibrary after rollback failed: %+v err=%v", stAfterRollback, err)
	}

	// 6. Export library.lock.json and confirm RunGrandUnifiedCampaign reports ActiveLibraryHash == hashA.
	lockPath := filepath.Join(t.TempDir(), "library.lock.json")
	lock, err := ExportLibraryReleaseLock(home, lockPath)
	if err != nil {
		t.Fatalf("ExportLibraryReleaseLock after rollback failed: %v", err)
	}
	if lock.ActiveLibraryHash != hashA {
		t.Fatalf("lock active_library_hash=%q, want %q", lock.ActiveLibraryHash, hashA)
	}
	if err := VerifyLibraryReleaseLock(lock); err != nil {
		t.Fatalf("VerifyLibraryReleaseLock failed: %v", err)
	}

	subjDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(subjDir, "sample.txt"), []byte("immutable-subject\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	guOut := t.TempDir()
	guRep, err := RunGrandUnifiedCampaign(ctx, GrandUnifyOptions{
		SubjectRoot: subjDir,
		OutDir:      guOut,
		LibraryHome: home,
		VerifyLean:  false,
	})
	if err != nil {
		t.Fatalf("RunGrandUnifiedCampaign failed: %v", err)
	}
	if guRep.ActiveLibraryHash != hashA || guRep.ActiveLibraryModules != 1 || !guRep.ActiveLibraryIntact {
		t.Fatalf("unexpected grand-unify library fields: hash=%q mods=%d intact=%t",
			guRep.ActiveLibraryHash, guRep.ActiveLibraryModules, guRep.ActiveLibraryIntact)
	}
	dashBytes, err := os.ReadFile(guRep.DashboardHTMLPath)
	if err != nil {
		t.Fatalf("read dashboard html: %v", err)
	}
	if !strings.Contains(string(dashBytes), guShortHash(hashA)) {
		t.Fatalf("dashboard HTML missing active library short hash %q", guShortHash(hashA))
	}
}
