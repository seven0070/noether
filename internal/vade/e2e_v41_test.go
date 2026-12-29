package vade

import (
	"context"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

// TestV41CanonicalEndToEndProofToUI exercises the complete unified v41.0 loop:
//
//	ingest (quarantined) -> human gate -> real frontier beam (p=101, 109) ->
//	sync verified library to branch DAG -> fork & commit p=113 ->
//	kernel-gated 3-way merge -> stream OTLP -> refresh chamber-ui graph ->
//	query live HTTP endpoints (12/12 OPEN_UNSOLVED) -> tamper fail-closed -> rollback.
func TestV41CanonicalEndToEndProofToUI(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping canonical E2E Proof-to-UI test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping canonical E2E Proof-to-UI test")
	}

	home := t.TempDir()
	ctx := context.Background()
	lakeDir := "../../substrate"
	tracer := NewAgentTelemetryTracer("noether", "41.0.0", 65)

	// 1. Ingest (offline fixture) -> QUARANTINED -> refuse w/o human -> promote.
	ing, err := NewLiteratureIngestor(IngestOptions{
		Home: home,
		Fetcher: func(_ context.Context, _ string) ([]byte, int, error) {
			return []byte(`<feed xmlns="http://www.w3.org/2005/Atom"><entry><id>e2e:1</id><title>Mordell p mod 4 families</title><summary>Erdos-Straus residue classes.</summary></entry></feed>`), 200, nil
		},
	})
	if err != nil {
		t.Fatalf("NewLiteratureIngestor: %v", err)
	}
	items, _, err := ing.Ingest(ctx, ArxivLiveSampleURL, "arxiv")
	if err != nil || len(items) != 1 || items[0].Status != QuarantineStatusPending {
		t.Fatalf("expected quarantined item, got len=%d err=%v", len(items), err)
	}
	if err := ing.Store().PromoteQuarantinedItem(items[0].ID, true, false, "human"); err == nil {
		t.Fatal("quarantine gate must refuse promotion without human approval")
	}
	if err := ing.Store().PromoteQuarantinedItem(items[0].ID, true, true, "human"); err != nil {
		t.Fatalf("quarantine promote with verifier+human: %v", err)
	}

	// 2. Real frontier compounding beam search (p=101 -> p=109, killing 4 traps).
	beamRep, err := RunFrontierCompoundingBeam(ctx, home, leanBin, lakeDir, []string{"frontier_es101", "frontier_es109_chain"}, tracer)
	if err != nil {
		t.Fatalf("RunFrontierCompoundingBeam: %v", err)
	}
	if beamRep.Tried != 6 || beamRep.Kept != 2 || beamRep.Killed != 4 || beamRep.ChainDepth != 2 {
		t.Fatalf("unexpected beam stats: tried=%d kept=%d killed=%d depth=%d", beamRep.Tried, beamRep.Kept, beamRep.Killed, beamRep.ChainDepth)
	}
	preMergeHash := InspectVerifiedLibrary(home).ActiveLibraryHash
	if preMergeHash == "" {
		t.Fatal("expected active library hash after frontier beam")
	}

	// 3. Sync verified library into BranchDAGStore, fork, add p=113, run kernel-gated merge.
	dag, err := InitBranchDAG(home)
	if err != nil {
		t.Fatalf("InitBranchDAG: %v", err)
	}
	baseSnapHash, err := SyncVerifiedLibraryToDAG(home, dag, "main", "sync p=101,109")
	if err != nil {
		t.Fatalf("SyncVerifiedLibraryToDAG: %v", err)
	}
	if _, err := dag.ForkBranch("feat-113", baseSnapHash, ""); err != nil {
		t.Fatalf("ForkBranch: %v", err)
	}
	baseSnap, _ := dag.GetSnapshot(baseSnapHash)
	branchSnap := make(map[string]string, len(baseSnap)+1)
	for k, v := range baseSnap {
		branchSnap[k] = v
	}
	branchSnap["FrontierESMod113"] = FrontierESMod113Source()
	theirsHash, err := dag.CommitBranchSnapshot(branchSnap, []string{baseSnapHash}, "feat-113", "add p=113")
	if err != nil {
		t.Fatalf("commit feat-113: %v", err)
	}

	mergeRes, err := KernelGatedThreeWayMerge(ctx, home, dag, baseSnapHash, theirsHash, "main", nil, LibraryPromoteOptions{
		LeanBin: leanBin,
		LakeDir: lakeDir,
	})
	if err != nil || !mergeRes.DAGMerge.Merged || mergeRes.ActiveLibraryHash == preMergeHash {
		t.Fatalf("KernelGatedThreeWayMerge failed: res=%+v err=%v", mergeRes, err)
	}
	mergedHash := mergeRes.ActiveLibraryHash

	// 4. Stream OTLP spans + refresh chamber-ui from real verified library + query HTTP endpoints.
	srv, err := NewChamberUIServer(home)
	if err != nil {
		t.Fatalf("NewChamberUIServer: %v", err)
	}
	if n := StreamTracerToChamber(tracer, srv); n < 1 {
		t.Fatalf("expected >= 1 OTLP span streamed, got %d", n)
	}
	if n, err := RefreshChamberFromLibrary(srv, home, lakeDir); err != nil || n < 15 {
		t.Fatalf("RefreshChamberFromLibrary: n=%d err=%v", n, err)
	}

	ts := httptest.NewServer(srv.Handler())
	defer ts.Close()

	// /api/graph must contain the real p=101 -> p=109 -> p=113 chain.
	resp, err := http.Get(ts.URL + "/api/graph")
	if err != nil {
		t.Fatalf("GET /api/graph: %v", err)
	}
	var graph ChamberGraphResponse
	_ = json.NewDecoder(resp.Body).Decode(&graph)
	resp.Body.Close()
	hasEdge101To109, hasEdge109To113 := false, false
	for _, e := range graph.Edges {
		if e.From == "FrontierESMod101" && e.To == "FrontierESMod109" {
			hasEdge101To109 = true
		}
		if e.From == "FrontierESMod109" && e.To == "FrontierESMod113" {
			hasEdge109To113 = true
		}
	}
	if !hasEdge101To109 || !hasEdge109To113 {
		t.Fatalf("expected real p=101->109->113 edges in /api/graph, got edges=%+v", graph.Edges)
	}

	// /api/frontier must still report 12/12 OPEN_UNSOLVED.
	resp, err = http.Get(ts.URL + "/api/frontier")
	if err != nil {
		t.Fatalf("GET /api/frontier: %v", err)
	}
	var frontier map[string]any
	_ = json.NewDecoder(resp.Body).Decode(&frontier)
	resp.Body.Close()
	if frontier["open_conjecture_honesty"] != true || frontier["open_conjectures"].(float64) != 12 {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED honesty, got %+v", frontier)
	}

	// 5. Tamper fail-closed -> rollback restores pre-merge verified hash cleanly.
	tamperFile := filepath.Join(VerifiedLibraryRoot(home), "versions", mergedHash, "NoetherLib", "FrontierESMod113.lean")
	_ = os.Chmod(tamperFile, 0o644)
	if err := os.WriteFile(tamperFile, []byte("-- tampered\n"), 0o644); err != nil {
		t.Fatalf("tamper write: %v", err)
	}
	if st, err := VerifyActiveLibrary(home); err == nil && st.Intact {
		t.Fatal("expected VerifyActiveLibrary to detect tampering and fail closed")
	}
	rb, err := RollbackVerifiedLibrary(home, preMergeHash)
	if err != nil || !rb.Intact || rb.ActiveLibraryHash != preMergeHash {
		t.Fatalf("RollbackVerifiedLibrary failed: st=%+v err=%v", rb, err)
	}
}
