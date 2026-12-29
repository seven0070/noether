package vade

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sync"
	"testing"
)

func TestBranchDAGMergeConflictDeletionGCAndTamper(t *testing.T) {
	home := t.TempDir()
	dag, err := InitBranchDAG(home)
	if err != nil {
		t.Fatalf("InitBranchDAG: %v", err)
	}
	base, err := dag.CommitBranchSnapshot(map[string]string{
		"add_zero": "n+0=n",
		"old_lem":  "remove me",
	}, nil, "main", "base")
	if err != nil {
		t.Fatalf("commit base: %v", err)
	}
	if err := dag.SetCurrent(base); err != nil {
		t.Fatalf("SetCurrent: %v", err)
	}
	if _, err := dag.ForkBranch("side", "", "main"); err != nil {
		t.Fatalf("ForkBranch: %v", err)
	}

	// Clean disjoint + deletion merge.
	oursH, err := dag.CommitBranchSnapshot(map[string]string{
		"add_zero": "n+0=n",
		"left_lem": "left",
	}, []string{base}, "main", "ours deletes old_lem, adds left_lem")
	if err != nil {
		t.Fatalf("commit ours: %v", err)
	}
	theirsH, err := dag.CommitBranchSnapshot(map[string]string{
		"add_zero":  "n+0=n",
		"old_lem":   "remove me",
		"right_lem": "right",
	}, []string{base}, "side", "theirs adds right_lem")
	if err != nil {
		t.Fatalf("commit theirs: %v", err)
	}
	if dag.FindMergeBase(oursH, theirsH) != base {
		t.Fatalf("FindMergeBase mismatch")
	}
	res, err := dag.ThreeWayMerge(oursH, theirsH, "main", nil)
	if err != nil || !res.Merged || len(res.Conflicts) != 0 {
		t.Fatalf("expected clean 3-way merge, got %+v err=%v", res, err)
	}
	mergedSnap, _ := dag.GetSnapshot(res.Hash)
	if _, stillOld := mergedSnap["old_lem"]; stillOld || mergedSnap["left_lem"] != "left" || mergedSnap["right_lem"] != "right" {
		t.Fatalf("unexpected merged snapshot: %+v", mergedSnap)
	}

	// Conflict MUST NOT silently overwrite.
	cBase := res.Hash
	cOurs, _ := dag.CommitBranchSnapshot(map[string]string{"add_zero": "v_ours"}, []string{cBase}, "main", "ours edit")
	cTheirs, _ := dag.CommitBranchSnapshot(map[string]string{"add_zero": "v_theirs"}, []string{cBase}, "side", "theirs edit")
	cRes, err := dag.ThreeWayMerge(cOurs, cTheirs, "main", nil)
	if err != nil || cRes.Merged || len(cRes.Conflicts) != 1 || cRes.Conflicts[0].Lemma != "add_zero" {
		t.Fatalf("expected conflict on add_zero, got %+v err=%v", cRes, err)
	}

	// GC dry-run then apply preserves current, branch heads, and pinned.
	pinned, _ := dag.CommitBranchSnapshot(map[string]string{"pinned": "keep"}, nil, "", "pin")
	if err := dag.PinVersion(pinned, true); err != nil {
		t.Fatalf("PinVersion: %v", err)
	}
	t1, _ := dag.CommitBranchSnapshot(map[string]string{"junk": "1"}, nil, "", "junk1")
	t2, _ := dag.CommitBranchSnapshot(map[string]string{"junk": "2"}, nil, "", "junk2")
	dry := dag.PlanBranchGC(0)
	if !dry.DryRun || len(dry.Deletable) < 2 {
		t.Fatalf("expected dry-run deletable >= 2, got %+v", dry)
	}
	applied, err := dag.ApplyBranchGC(0)
	if err != nil || applied.DryRun {
		t.Fatalf("ApplyBranchGC failed: %+v err=%v", applied, err)
	}
	if _, err := dag.GetSnapshot(t1); err == nil {
		t.Fatal("expected t1 deleted by GC")
	}
	if _, err := dag.GetSnapshot(t2); err == nil {
		t.Fatal("expected t2 deleted by GC")
	}
	if _, err := dag.GetSnapshot(pinned); err != nil {
		t.Fatalf("pinned snapshot must survive GC: %v", err)
	}
	if vr := dag.VerifyBranchDAG(false); !vr.OK {
		t.Fatalf("DAG integrity check failed after GC: %+v", vr)
	}

	// Tamper detection.
	snapPath := filepath.Join(dag.Root(), "snapshots", pinned, "snapshot.json")
	if err := os.WriteFile(snapPath, []byte(`{"pinned":"TAMPERED"}`), 0o644); err != nil {
		t.Fatalf("tamper write: %v", err)
	}
	if vr := dag.VerifyBranchDAG(false); vr.OK || len(vr.BadHash) == 0 {
		t.Fatalf("expected tamper detection failure, got %+v", vr)
	}
}

func TestOptionalAutoGitAndConjectureRegistry(t *testing.T) {
	// Default OFF.
	off := OptionalAutoGitCommit(t.TempDir(), map[string]any{"ok": true}, false, "test")
	if off.Status != "disabled" || off.Committed {
		t.Fatalf("expected disabled when enabled=false, got %+v", off)
	}
	// Enabled in a temporary git repo.
	repo := t.TempDir()
	initCmd := exec.Command("git", "init", repo)
	if out, err := initCmd.CombinedOutput(); err != nil {
		t.Fatalf("git init failed: %s %v", out, err)
	}
	_ = exec.Command("git", "-C", repo, "config", "user.email", "test@noether.invalid").Run()
	_ = exec.Command("git", "-C", repo, "config", "user.name", "Noether Test").Run()

	on := OptionalAutoGitCommit(repo, map[string]any{"v": "40"}, true, "lock update")
	if on.Status != "committed" || !on.Committed || on.SHA == "" {
		t.Fatalf("expected committed in temp repo, got %+v", on)
	}
	again := OptionalAutoGitCommit(repo, map[string]any{"v": "40"}, true, "no change")
	if again.Status != "no_change" || again.Committed {
		t.Fatalf("expected no_change, got %+v", again)
	}

	// ConjectureRegistry: all 12 stay OPEN_UNSOLVED forever.
	reg := NewConjectureRegistry()
	if !reg.AllOpenUnsolved() || len(reg.StatusMap()) != 12 {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED")
	}
	rec, status, err := reg.RecordFiniteScreen("collatz", 1_000_000, true, "screen ok")
	if err != nil || status != "OPEN_UNSOLVED" || rec.Label != FiniteEvidenceOnlyLabel {
		t.Fatalf("unexpected finite screen result: rec=%+v status=%q err=%v", rec, status, err)
	}
	if !reg.AllOpenUnsolved() {
		t.Fatal("finite screen must never change conjecture status")
	}
}

func TestBranchDAGConcurrencyStress8x25(t *testing.T) {
	home := t.TempDir()
	dag, err := InitBranchDAG(home)
	if err != nil {
		t.Fatalf("InitBranchDAG: %v", err)
	}
	baseSnap := map[string]string{"base_lemma": "n+0=n"}
	base, err := dag.CommitBranchSnapshot(baseSnap, nil, "main", "base")
	if err != nil {
		t.Fatalf("commit base: %v", err)
	}
	const writers = 8
	const perWriter = 25
	heads := make([]string, writers)
	var wg sync.WaitGroup
	errs := make(chan error, writers)
	for w := 0; w < writers; w++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			snap := map[string]string{"base_lemma": "n+0=n", "shared_lemma": fmt.Sprintf("writer-%d", id)}
			for i := 0; i < perWriter; i++ {
				snap[fmt.Sprintf("lemma_w%d_%d", id, i)] = fmt.Sprintf("stmt-%d-%d", id, i)
			}
			branch := fmt.Sprintf("writer-%d", id)
			if _, err := dag.ForkBranch(branch, base, ""); err != nil {
				errs <- err
				return
			}
			h, err := dag.CommitBranchSnapshot(snap, []string{base}, branch, branch)
			if err != nil {
				errs <- err
				return
			}
			heads[id] = h
		}(w)
	}
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatalf("concurrent writer error: %v", err)
	}

	clean, conflicted := 0, 0
	for w := 0; w < writers; w++ {
		ours := dag.Head("main")
		res, err := dag.ThreeWayMerge(ours, heads[w], "main", nil)
		if err != nil {
			t.Fatalf("merge writer %d: %v", w, err)
		}
		if res.Merged {
			clean++
		} else {
			conflicted++
			if len(res.Conflicts) != 1 || res.Conflicts[0].Lemma != "shared_lemma" {
				t.Fatalf("expected sole conflict on shared_lemma, got %+v", res.Conflicts)
			}
			// Resolve keeping main's value so all unique lemmas land with 0 lost updates.
			resolved := map[string]string{"shared_lemma": res.Conflicts[0].Ours}
			retry, err := dag.ThreeWayMerge(ours, heads[w], "main", resolved)
			if err != nil || !retry.Merged {
				t.Fatalf("resolved retry failed: %+v err=%v", retry, err)
			}
		}
	}
	if clean != 1 || conflicted != 7 {
		t.Fatalf("expected 1 clean + 7 conflicts, got clean=%d conflicted=%d", clean, conflicted)
	}
	final, _ := dag.GetSnapshot(dag.Head("main"))
	if len(final) != writers*perWriter+2 {
		t.Fatalf("expected %d lemmas (0 lost updates), got %d", writers*perWriter+2, len(final))
	}
	if vr := dag.VerifyBranchDAG(true); !vr.OK {
		t.Fatalf("DAG integrity check failed: %+v", vr)
	}
}

func TestBranchDAGScale1200LemmasAndGC(t *testing.T) {
	home := t.TempDir()
	dag, err := InitBranchDAG(home)
	if err != nil {
		t.Fatalf("InitBranchDAG: %v", err)
	}
	big := make(map[string]string, 1200)
	for i := 0; i < 1200; i++ {
		big[fmt.Sprintf("lemma_%04d", i)] = fmt.Sprintf("forall n, n + %d = %d + n", i, i)
	}
	base, err := dag.CommitBranchSnapshot(big, nil, "main", "big base")
	if err != nil {
		t.Fatalf("commit 1200: %v", err)
	}
	_ = dag.SetCurrent(base)
	if hits := SearchSnapshotLemmas(big, "lemma_11"); len(hits) != 100 {
		t.Fatalf("expected 100 search hits for lemma_11, got %d", len(hits))
	}
	a := make(map[string]string, len(big))
	b := make(map[string]string, len(big))
	for k, v := range big {
		a[k] = v
		b[k] = v
	}
	for i := 0; i < 10; i++ {
		a[fmt.Sprintf("lemma_%04d", i)] = fmt.Sprintf("A %d", i)
		b[fmt.Sprintf("lemma_%04d", 100+i)] = fmt.Sprintf("B %d", i)
	}
	ha, _ := dag.CommitBranchSnapshot(a, []string{base}, "scale-a", "a")
	hb, _ := dag.CommitBranchSnapshot(b, []string{base}, "scale-b", "b")
	mr, err := dag.ThreeWayMerge(ha, hb, "main", nil)
	if err != nil || !mr.Merged || len(mr.Lemmas) != 1200 {
		t.Fatalf("1200-lemma merge failed: merged=%v len=%d err=%v", mr.Merged, len(mr.Lemmas), err)
	}
	pinned, _ := dag.CommitBranchSnapshot(map[string]string{"pinned": "keep"}, nil, "", "pin")
	_ = dag.PinVersion(pinned, true)
	for i := 0; i < 6; i++ {
		_, _ = dag.CommitBranchSnapshot(map[string]string{fmt.Sprintf("throwaway_%d", i): "x"}, nil, "", "tmp")
	}
	gc, err := dag.ApplyBranchGC(0)
	if err != nil || len(gc.Deleted) != 6 {
		t.Fatalf("expected 6 throwaways GC'd, got %+v err=%v", gc, err)
	}
	if vr := dag.VerifyBranchDAG(false); !vr.OK {
		t.Fatalf("integrity failed after scale GC: %+v", vr)
	}
}

func TestKernelGatedThreeWayMergeCleanAndFailClosed(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 kernel-gated merge test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping kernel-gated merge test")
	}
	ctx := t.Context()
	home := t.TempDir()
	opts := LibraryPromoteOptions{LeanBin: leanBin, LakeDir: "../../substrate"}

	// Seed base active library with FrontierESMod101.
	seed, err := PromoteLibraryModule(ctx, home, LibraryModuleSpec{
		Name:   "FrontierESMod101",
		Source: FrontierESMod101Source(),
		Domain: "erdos_straus",
	}, opts)
	if err != nil || !seed.Promoted {
		t.Fatalf("seed promote failed: %v", err)
	}
	dag, err := InitBranchDAG(home)
	if err != nil {
		t.Fatalf("InitBranchDAG: %v", err)
	}
	baseHash, err := SyncVerifiedLibraryToDAG(home, dag, "main", "base")
	if err != nil {
		t.Fatalf("SyncVerifiedLibraryToDAG: %v", err)
	}
	baseSnap, _ := dag.GetSnapshot(baseHash)

	// 1. Bad merge with sorry MUST fail closed and preserve active library hash + main head.
	badSnap := map[string]string{}
	for k, v := range baseSnap {
		badSnap[k] = v
	}
	badSnap["BadMergeMod"] = "theorem bad : False := by sorry\n"
	badHash, _ := dag.CommitBranchSnapshot(badSnap, []string{baseHash}, "bad-branch", "bad")
	if _, err := KernelGatedThreeWayMerge(ctx, home, dag, baseHash, badHash, "main", nil, opts); err == nil {
		t.Fatal("expected kernel-gated merge to reject sorry module")
	}
	if got := InspectVerifiedLibrary(home).ActiveLibraryHash; got != seed.LibraryHash {
		t.Fatalf("active library changed after failed merge: got %s want %s", got, seed.LibraryHash)
	}
	if dag.Head("main") != baseHash {
		t.Fatalf("main branch advanced despite failed kernel-gated merge")
	}

	// 2. Clean merge with FrontierESMod109 MUST succeed and advance both active library + main.
	goodSnap := map[string]string{}
	for k, v := range baseSnap {
		goodSnap[k] = v
	}
	goodSnap["FrontierESMod109"] = FrontierESMod109Source()
	goodHash, _ := dag.CommitBranchSnapshot(goodSnap, []string{baseHash}, "good-branch", "good")
	res, err := KernelGatedThreeWayMerge(ctx, home, dag, baseHash, goodHash, "main", nil, opts)
	if err != nil || !res.DAGMerge.Merged || res.ActiveLibraryHash == seed.LibraryHash {
		t.Fatalf("clean kernel-gated merge failed: res=%+v err=%v", res, err)
	}
	if st := InspectVerifiedLibrary(home); st.ModuleCount != 2 || !st.Intact {
		t.Fatalf("expected 2 intact verified modules after merge, got %+v", st)
	}
}

