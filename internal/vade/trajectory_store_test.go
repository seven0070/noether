package vade

import (
	"bufio"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
)

func TestTrajectoryStoreHashChainAndTamper(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "traj", "trajectories.jsonl")

	store, err := OpenTrajectoryStore(path)
	if err != nil {
		t.Fatalf("OpenTrajectoryStore(new) failed: %v", err)
	}
	if store.Path() != path {
		t.Fatalf("Path()=%q, want %q", store.Path(), path)
	}
	if !store.ChainValid() {
		t.Fatal("empty store should have valid chain")
	}

	e1, err := store.Append(TrajectoryEntry{
		RecordType:  TrajRecordSearchStart,
		SearchID:    "s1",
		GoalName:    "thm_add_comm",
		Statement:   "∀ a b : Nat, a + b = b + a",
		ToolchainID: "lean4-core-test",
	})
	if err != nil {
		t.Fatalf("Append(e1) failed: %v", err)
	}
	if e1.Seq != 1 || e1.PrevHash != genesisHash || e1.EntryHash == "" {
		t.Fatalf("unexpected e1 chain fields: seq=%d prev=%q hash=%q", e1.Seq, e1.PrevHash, e1.EntryHash)
	}

	e2, err := store.Append(TrajectoryEntry{
		RecordType:     TrajRecordLemmaVerified,
		SearchID:       "s1",
		NodeID:         "n1",
		NodeKind:       "OR",
		GoalName:       "thm_add_comm",
		Statement:      "∀ a b : Nat, a + b = b + a",
		ProofBody:      "intro a b; omega",
		VerifiedByLean: true,
		Axioms:         "'thm_add_comm' does not depend on any axioms",
		ToolchainID:    "lean4-core-test",
	})
	if err != nil {
		t.Fatalf("Append(e2) failed: %v", err)
	}
	if e2.Seq != 2 || e2.PrevHash != e1.EntryHash || e2.EntryHash == "" {
		t.Fatalf("unexpected e2 chain linkage: seq=%d prev=%q want %q", e2.Seq, e2.PrevHash, e1.EntryHash)
	}
	if !store.ChainValid() {
		t.Fatal("store.ChainValid() should be true after valid appends")
	}

	// Reload from disk and verify hash chain.
	loaded, valid, err := LoadTrajectoryEntries(path)
	if err != nil {
		t.Fatalf("LoadTrajectoryEntries failed: %v", err)
	}
	if !valid || len(loaded) != 2 {
		t.Fatalf("expected valid=true len=2, got valid=%t len=%d", valid, len(loaded))
	}
	reopened, err := OpenTrajectoryStore(path)
	if err != nil {
		t.Fatalf("OpenTrajectoryStore(reopen) failed: %v", err)
	}
	if !reopened.ChainValid() || len(reopened.Entries()) != 2 {
		t.Fatalf("reopened store invalid or wrong count: valid=%t len=%d", reopened.ChainValid(), len(reopened.Entries()))
	}

	// 1-byte tamper test: flip a single byte in the persisted JSONL payload.
	raw, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read trajectory file: %v", err)
	}
	idx := strings.Index(string(raw), "thm_add_comm")
	if idx < 0 {
		t.Fatal("expected thm_add_comm in trajectory file")
	}
	tampered := append([]byte(nil), raw...)
	tampered[idx] = 'T' // 1-byte flip: 't' -> 'T'
	if err := os.WriteFile(path, tampered, 0o644); err != nil {
		t.Fatalf("write tampered file: %v", err)
	}

	_, validAfterTamper, err := LoadTrajectoryEntries(path)
	if err != nil {
		t.Fatalf("LoadTrajectoryEntries(tampered) unexpected parse err: %v", err)
	}
	if validAfterTamper {
		t.Fatal("expected validAfterTamper == false after 1-byte tamper")
	}
	if _, err := OpenTrajectoryStore(path); err == nil {
		t.Fatal("expected OpenTrajectoryStore to reject tampered hash chain")
	}
}

func TestTrajectoryStoreContentAddressedCache(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "cache_traj.jsonl")

	k1 := ComputeProofCacheKey("∀ n : Nat, n = n", "pre1", "intro n\nrfl")
	k2 := ComputeProofCacheKey("∀ n : Nat, n = n\r\n", "pre1", "intro n\r\nrfl")
	k3 := ComputeProofCacheKey("∀ n : Nat, n = n", "pre2", "intro n\nrfl")
	if k1 != k2 {
		t.Fatalf("expected normalized cache keys to match: %q != %q", k1, k2)
	}
	if k1 == k3 {
		t.Fatal("expected different preamble hashes to yield different cache keys")
	}

	store, err := OpenTrajectoryStore(path)
	if err != nil {
		t.Fatalf("OpenTrajectoryStore: %v", err)
	}
	if _, ok := store.LookupCache(k1); ok {
		t.Fatal("expected cache miss on empty store")
	}

	_, err = store.Append(TrajectoryEntry{
		RecordType:     TrajRecordTacticAttempt,
		SearchID:       "s-cache",
		GoalName:       "thm_rfl",
		Statement:      "∀ n : Nat, n = n",
		ProofBody:      "intro n\nrfl",
		CacheKey:       k1,
		VerifiedByLean: true,
		Axioms:         "'thm_rfl' does not depend on any axioms",
		ElapsedMs:      42,
	})
	if err != nil {
		t.Fatalf("Append: %v", err)
	}

	// Hit in memory.
	got, ok := store.LookupCache(k1)
	if !ok || !got.VerifiedByLean || got.ElapsedMs != 42 {
		t.Fatalf("unexpected in-memory cache lookup: ok=%t got=%+v", ok, got)
	}

	// Hit across store reload.
	reopened, err := OpenTrajectoryStore(path)
	if err != nil {
		t.Fatalf("reopen: %v", err)
	}
	got2, ok := reopened.LookupCache(k1)
	if !ok || !got2.VerifiedByLean || got2.Axioms != "'thm_rfl' does not depend on any axioms" {
		t.Fatalf("unexpected reloaded cache lookup: ok=%t got=%+v", ok, got2)
	}

	// Concurrent append + lookup safety under -race.
	var wg sync.WaitGroup
	for w := 0; w < 4; w++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			for i := 0; i < 5; i++ {
				_, _ = reopened.LookupCache(k1)
				_, aerr := reopened.Append(TrajectoryEntry{
					RecordType: TrajRecordNodeExpanded,
					SearchID:   "s-race",
					WorkerID:   worker,
					Depth:      i,
				})
				if aerr != nil {
					t.Errorf("concurrent Append failed: %v", aerr)
				}
			}
		}(w)
	}
	wg.Wait()
	if !reopened.ChainValid() {
		t.Fatal("chain invalid after concurrent appends")
	}
}

func TestTrajectoryStoreExportRLVRTrajectories(t *testing.T) {
	dir := t.TempDir()
	storePath := filepath.Join(dir, "rlvr_store.jsonl")
	exportPath := filepath.Join(dir, "exports", "rlvr.jsonl")

	store, err := OpenTrajectoryStore(storePath)
	if err != nil {
		t.Fatalf("OpenTrajectoryStore: %v", err)
	}

	records := []TrajectoryEntry{
		{
			RecordType:  TrajRecordSearchStart,
			SearchID:    "s-rlvr",
			GoalName:    "g1",
			ToolchainID: "lean4-core-abc",
		},
		{
			RecordType:     TrajRecordTacticAttempt,
			SearchID:       "s-rlvr",
			GoalName:       "g1",
			Statement:      "∀ n : Nat, n + 0 = n",
			ProofBody:      "sorry",
			VerifiedByLean: false,
			ErrorMsg:       "forbidden token",
			ElapsedMs:      5,
			ToolchainID:    "lean4-core-abc",
		},
		{
			RecordType:      TrajRecordCertifiedRefutation,
			SearchID:        "s-rlvr",
			GoalName:        "g_false",
			Statement:       "∀ n : Nat, n = 0",
			ProofBody:       "counterexample n=1",
			PruningClass:    PruningCertified,
			EpistemicStatus: "REFUTED",
			ElapsedMs:       12,
			ToolchainID:     "lean4-core-abc",
		},
		{
			RecordType:      TrajRecordLemmaVerified,
			SearchID:        "s-rlvr",
			GoalName:        "g1",
			Statement:       "∀ n : Nat, n + 0 = n",
			ProofBody:       "intro n; omega",
			VerifiedByLean:  true,
			EpistemicStatus: "PROVED",
			Axioms:          "'g1' does not depend on any axioms",
			AuxLemmas:       []string{"noether_even_mod2"},
			ElapsedMs:       30,
			ToolchainID:     "lean4-core-abc",
		},
		{
			RecordType:  TrajRecordSearchComplete,
			SearchID:    "s-rlvr",
			GoalName:    "g1",
			ToolchainID: "lean4-core-abc",
		},
	}
	for _, r := range records {
		if _, err := store.Append(r); err != nil {
			t.Fatalf("Append(%s): %v", r.RecordType, err)
		}
	}

	n, err := store.ExportRLVRTrajectories(exportPath)
	if err != nil {
		t.Fatalf("ExportRLVRTrajectories: %v", err)
	}
	if n != 3 {
		t.Fatalf("expected 3 exported RLVR rows, got %d", n)
	}

	f, err := os.Open(exportPath)
	if err != nil {
		t.Fatalf("open exported RLVR file: %v", err)
	}
	defer f.Close()

	var rows []RLVRTrajectoryRow
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		var row RLVRTrajectoryRow
		if err := json.Unmarshal(sc.Bytes(), &row); err != nil {
			t.Fatalf("unmarshal RLVR row: %v", err)
		}
		rows = append(rows, row)
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("scan RLVR file: %v", err)
	}
	if len(rows) != 3 {
		t.Fatalf("expected 3 parsed rows, got %d", len(rows))
	}

	// Row 0: FAILED -> 0.0
	if rows[0].Verdict != "FAILED" || rows[0].Reward != 0.0 {
		t.Fatalf("row[0] want FAILED/0.0, got %+v", rows[0])
	}
	// Row 1: REFUTED -> 0.5
	if rows[1].Verdict != "REFUTED" || rows[1].Reward != 0.5 {
		t.Fatalf("row[1] want REFUTED/0.5, got %+v", rows[1])
	}
	// Row 2: PROVED -> 1.0
	if rows[2].Verdict != "PROVED" || rows[2].Reward != 1.0 || len(rows[2].AuxLemmas) != 1 {
		t.Fatalf("row[2] want PROVED/1.0 with 1 aux lemma, got %+v", rows[2])
	}
}

func TestSoundnessGatePositiveAndSixFailureModes(t *testing.T) {
	dir := t.TempDir()
	leanPath := filepath.Join(dir, "thm_ok.lean")
	if err := os.WriteFile(leanPath, []byte("theorem thm_ok : ∀ n : Nat, n = n := by\n  intro n\n  rfl\n"), 0o644); err != nil {
		t.Fatalf("write clean .lean file: %v", err)
	}

	store, err := OpenTrajectoryStore(filepath.Join(dir, "gate_traj.jsonl"))
	if err != nil {
		t.Fatalf("OpenTrajectoryStore: %v", err)
	}
	if _, err := store.Append(TrajectoryEntry{
		RecordType:      TrajRecordLemmaVerified,
		SearchID:        "s-gate",
		GoalName:        "thm_ok",
		VerifiedByLean:  true,
		EpistemicStatus: "PROVED",
		ToolchainID:     "lean4-core-pinned",
	}); err != nil {
		t.Fatalf("Append: %v", err)
	}

	goodOut := &LeanProofOutcome{
		Name:            "thm_ok",
		Statement:       "∀ n : Nat, n = n",
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		Axioms:          "'thm_ok' depends on axioms: [propext, Classical.choice, Quot.sound]",
		LeanPath:        leanPath,
	}
	goodBody := "intro n\nrfl"
	goodTC := "lean4-core-pinned"

	// Positive case: all 6 checks pass.
	pos := ValidateSoundnessGate(goodOut, goodBody, goodTC, store)
	if !pos.Passed || !pos.ToolchainPinned || !pos.KernelVerified || !pos.AntiCheatClean ||
		!pos.AxiomsAudited || !pos.StandaloneRebuild || !pos.TrajectoryLogged {
		t.Fatalf("expected all 6 soundness gate checks to pass, got %+v", pos)
	}
	if len(pos.FailureReasons) != 0 {
		t.Fatalf("expected 0 failure reasons, got %v", pos.FailureReasons)
	}

	// Failure mode 1: missing toolchainID.
	r1 := ValidateSoundnessGate(goodOut, goodBody, "", store)
	if r1.Passed || r1.ToolchainPinned || len(r1.FailureReasons) == 0 {
		t.Fatalf("expected failure on missing toolchainID, got %+v", r1)
	}

	// Failure mode 2: unverified outcome.
	unverified := *goodOut
	unverified.VerifiedByLean = false
	r2 := ValidateSoundnessGate(&unverified, goodBody, goodTC, store)
	if r2.Passed || r2.KernelVerified || len(r2.FailureReasons) == 0 {
		t.Fatalf("expected failure on unverified outcome, got %+v", r2)
	}

	// Failure mode 3: anti-cheat sorry in proof body.
	r3 := ValidateSoundnessGate(goodOut, "intro n\nsorry", goodTC, store)
	if r3.Passed || r3.AntiCheatClean || len(r3.FailureReasons) == 0 {
		t.Fatalf("expected failure on sorry proof body, got %+v", r3)
	}

	// Failure mode 4: bad axiom (sorryAx / Lean.ofReduceBool).
	badAx := *goodOut
	badAx.Axioms = "'thm_ok' depends on axioms: [propext, sorryAx]"
	r4 := ValidateSoundnessGate(&badAx, goodBody, goodTC, store)
	if r4.Passed || r4.AxiomsAudited || len(r4.FailureReasons) == 0 {
		t.Fatalf("expected failure on bad axiom, got %+v", r4)
	}

	// Failure mode 4b: mismatched symbol name in axiom audit must be rejected.
	mismatchAx := *goodOut
	mismatchAx.Axioms = "'other_thm' does not depend on any axioms"
	r4b := ValidateSoundnessGate(&mismatchAx, goodBody, goodTC, store)
	if r4b.Passed || r4b.AxiomsAudited || len(r4b.FailureReasons) == 0 {
		t.Fatalf("expected failure on mismatched symbol axiom output, got %+v", r4b)
	}

	// Positive 4c: namespace-qualified matching symbol must still be accepted.
	qualAx := *goodOut
	qualAx.Axioms = "'Noether.thm_ok' does not depend on any axioms"
	r4c := ValidateSoundnessGate(&qualAx, goodBody, goodTC, store)
	if !r4c.Passed || !r4c.AxiomsAudited || len(r4c.FailureReasons) != 0 {
		t.Fatalf("expected qualified symbol axiom output to pass, got %+v", r4c)
	}

	// Failure mode 5: missing .lean file.
	missingFile := *goodOut
	missingFile.LeanPath = filepath.Join(dir, "does_not_exist.lean")
	r5 := ValidateSoundnessGate(&missingFile, goodBody, goodTC, store)
	if r5.Passed || r5.StandaloneRebuild || len(r5.FailureReasons) == 0 {
		t.Fatalf("expected failure on missing .lean file, got %+v", r5)
	}

	// Failure mode 6: empty trajectory store.
	emptyStore, err := OpenTrajectoryStore(filepath.Join(dir, "empty_traj.jsonl"))
	if err != nil {
		t.Fatalf("OpenTrajectoryStore(empty): %v", err)
	}
	r6 := ValidateSoundnessGate(goodOut, goodBody, goodTC, emptyStore)
	if r6.Passed || r6.TrajectoryLogged || len(r6.FailureReasons) == 0 {
		t.Fatalf("expected failure on empty trajectory store, got %+v", r6)
	}
}
