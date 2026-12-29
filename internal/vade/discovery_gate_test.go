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

func TestDiscoveryGateAdversarialZeroFalsePromotions(t *testing.T) {
	ctx := context.Background()
	outDir := t.TempDir()

	// Run adversarial demo with intentionally unavailable Lean binary to prove
	// the non-Lean gate suite runs cleanly without Lean installed.
	rep, err := RunDiscoveryAdversarialDemo(ctx, outDir, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("RunDiscoveryAdversarialDemo failed: %v", err)
	}
	if rep.AdversarialTotal != 7 {
		t.Fatalf("expected 7 adversarial cases, got %d", rep.AdversarialTotal)
	}
	if rep.AdversarialRejected != 7 {
		t.Fatalf("expected 7/7 adversarial attacks rejected, got %d", rep.AdversarialRejected)
	}
	if rep.FalsePromotions != 0 {
		t.Fatalf("expected 0 false promotions, got %d", rep.FalsePromotions)
	}
	if rep.PositiveTotal != 3 || rep.PositivePassed != 3 {
		t.Fatalf("expected 3/3 non-Lean positive cases passed, got %d/%d", rep.PositivePassed, rep.PositiveTotal)
	}
	if !rep.AllPassed {
		t.Fatalf("expected AllPassed=true, got false: %+v", rep)
	}
	if !strings.HasPrefix(rep.MerkleRoot, "sha256:") || len(rep.MerkleRoot) != 71 {
		t.Fatalf("invalid Merkle root: %q", rep.MerkleRoot)
	}

	// Verify ReplayDiscoveryRun on all 3 positive non-Lean runs.
	for _, runID := range []string{"pos-1-bounded", "pos-2-polynomial", "pos-3-sat-drat"} {
		rRep, err := ReplayDiscoveryRun(ctx, outDir, runID, "noether-nonexistent-lean-bin")
		if err != nil {
			t.Fatalf("ReplayDiscoveryRun(%q) failed: %v", runID, err)
		}
		if !rRep.AllOK || !rRep.VerdictMatch || !rRep.ProblemHashOK || !rRep.ArtifactHashOK || !rRep.MerkleOK {
			t.Fatalf("ReplayDiscoveryRun(%q) not all OK: %+v", runID, rRep)
		}
		if rRep.ReplayedVerdict != DiscoveryVerdictCertified {
			t.Fatalf("ReplayDiscoveryRun(%q) verdict=%s, want CERTIFIED", runID, rRep.ReplayedVerdict)
		}
	}

	// Verify LoadDiscoveryProblemSpec accepts both string and object Statement formats.
	strSpecPath := filepath.Join(t.TempDir(), "bounded.json")
	if err := os.WriteFile(strSpecPath, []byte(`{"kind":"bounded_exhaustive_search","lane":"core","statement":"forall x in 0..10, x * x >= 0"}`), 0o644); err != nil {
		t.Fatalf("write bounded.json: %v", err)
	}
	strSpec, err := LoadDiscoveryProblemSpec(strSpecPath)
	if err != nil {
		t.Fatalf("LoadDiscoveryProblemSpec(string): %v", err)
	}
	strFrozen, err := FreezeProblemSpec(strSpec)
	if err != nil {
		t.Fatalf("FreezeProblemSpec(string): %v", err)
	}
	if strFrozen.StatementText != "forall x in 0..10, x * x >= 0" {
		t.Fatalf("unexpected StatementText: %q", strFrozen.StatementText)
	}

	objSpecPath := filepath.Join(t.TempDir(), "lean.json")
	if err := os.WriteFile(objSpecPath, []byte(`{"kind":"lean_theorem","lane":"core","statement":{"format":"lean","text":"theorem t : 1 + 1 = 2"}}`), 0o644); err != nil {
		t.Fatalf("write lean.json: %v", err)
	}
	objSpec, err := LoadDiscoveryProblemSpec(objSpecPath)
	if err != nil {
		t.Fatalf("LoadDiscoveryProblemSpec(object): %v", err)
	}
	objFrozen, err := FreezeProblemSpec(objSpec)
	if err != nil {
		t.Fatalf("FreezeProblemSpec(object): %v", err)
	}
	if objFrozen.StatementText != "theorem t : 1 + 1 = 2" {
		t.Fatalf("unexpected object StatementText: %q", objFrozen.StatementText)
	}

	// Verify bounded refutation, polynomial refutation, and SAT satisfiable assignment.
	store, err := OpenDiscoveryStore(t.TempDir())
	if err != nil {
		t.Fatalf("OpenDiscoveryStore: %v", err)
	}

	refBounded, err := FreezeProblemSpec(DiscoveryProblemSpec{
		Kind:      "counterexample_hunt",
		Statement: json.RawMessage(`"forall x in 0..10, x < 5"`),
	})
	if err != nil {
		t.Fatalf("FreezeProblemSpec(refBounded): %v", err)
	}
	refPayload := `{"claim":"refuted","counterexample":{"x":5}}`
	recB, err := EvaluateCandidateAtGate(ctx, refBounded, CandidateEnvelope{
		RunID:              "ref-bounded",
		ProblemHash:        refBounded.ProblemHash,
		WorkerName:         "test-worker",
		ClaimedKind:        "counterexample_hunt",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    refPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(refPayload)),
	}, store, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate(refBounded): %v", err)
	}
	if !recB.Promoted || recB.Verdict != DiscoveryVerdictRefuted {
		t.Fatalf("expected REFUTED promoted=true, got %+v", recB)
	}

	refPoly, err := FreezeProblemSpec(DiscoveryProblemSpec{
		Kind:      "identity_polynomial",
		Statement: json.RawMessage(`"(x + y)^2 = x^2 + y^2"`),
	})
	if err != nil {
		t.Fatalf("FreezeProblemSpec(refPoly): %v", err)
	}
	polyRefPayload := `{"claim":"refuted","counterexample":{"x":1,"y":1}}`
	recP, err := EvaluateCandidateAtGate(ctx, refPoly, CandidateEnvelope{
		RunID:              "ref-poly",
		ProblemHash:        refPoly.ProblemHash,
		WorkerName:         "test-worker",
		ClaimedKind:        "identity_polynomial",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    polyRefPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(polyRefPayload)),
	}, store, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate(refPoly): %v", err)
	}
	if !recP.Promoted || recP.Verdict != DiscoveryVerdictRefuted {
		t.Fatalf("expected polynomial REFUTED promoted=true, got %+v", recP)
	}

	satSpec, err := FreezeProblemSpec(DiscoveryProblemSpec{
		Kind:      "sat_cnf",
		Statement: json.RawMessage(`"simple 2-SAT"`),
		Parameters: map[string]any{
			"clauses": [][]int{{1, 2}, {-1, 2}},
		},
	})
	if err != nil {
		t.Fatalf("FreezeProblemSpec(satSpec): %v", err)
	}
	satGoodPayload := `{"assignment":{"1":false,"2":true}}`
	recS, err := EvaluateCandidateAtGate(ctx, satSpec, CandidateEnvelope{
		RunID:              "sat-good",
		ProblemHash:        satSpec.ProblemHash,
		WorkerName:         "sat-worker",
		ClaimedKind:        "sat_cnf",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    satGoodPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(satGoodPayload)),
	}, store, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate(satGood): %v", err)
	}
	if !recS.Promoted || recS.Verdict != DiscoveryVerdictCertified {
		t.Fatalf("expected SAT CERTIFIED promoted=true, got %+v", recS)
	}

	satBadPayload := `{"assignment":{"1":true,"2":false}}`
	recSBad, err := EvaluateCandidateAtGate(ctx, satSpec, CandidateEnvelope{
		RunID:              "sat-bad",
		ProblemHash:        satSpec.ProblemHash,
		WorkerName:         "rogue-sat",
		ClaimedKind:        "sat_cnf",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    satBadPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(satBadPayload)),
	}, store, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate(satBad): %v", err)
	}
	if recSBad.Promoted || recSBad.Verdict != DiscoveryVerdictError {
		t.Fatalf("expected bad SAT assignment rejected, got %+v", recSBad)
	}
}

func TestDiscoveryGateExampleSchemaCompatibility(t *testing.T) {
	ctx := context.Background()
	store, err := OpenDiscoveryStore(t.TempDir())
	if err != nil {
		t.Fatalf("OpenDiscoveryStore: %v", err)
	}

	// Regression 1: comma-separated multi-variable bindings inheriting forall (bounded-certified.json).
	boundedMulti, err := FreezeProblemSpec(DiscoveryProblemSpec{
		ID:        "example-bounded-certified",
		Kind:      "bounded_exhaustive_search",
		Lane:      "core",
		Statement: json.RawMessage(`"forall x in 0..20, y in 0..20: x+y == y+x"`),
	})
	if err != nil {
		t.Fatalf("FreezeProblemSpec(boundedMulti): %v", err)
	}
	bPayload := `{"claim":"certified"}`
	recB, err := EvaluateCandidateAtGate(ctx, boundedMulti, CandidateEnvelope{
		RunID:              "compat-bounded-multi",
		ProblemHash:        boundedMulti.ProblemHash,
		WorkerName:         "bounded-worker",
		ClaimedKind:        "bounded_exhaustive_search",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    bPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(bPayload)),
	}, store, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate(boundedMulti): %v", err)
	}
	if !recB.Promoted || recB.Verdict != DiscoveryVerdictCertified {
		t.Fatalf("expected CERTIFIED promoted=true for multi-var bounded-certified.json, got %+v", recB)
	}

	// Regression 2: parameters.cnf clause array (finite-sat.json).
	var finiteSatSpec DiscoveryProblemSpec
	if err := json.Unmarshal([]byte(`{
		"id": "example-finite-sat",
		"kind": "sat_cnf",
		"lane": "core",
		"statement": "finite SAT example",
		"parameters": {"cnf": [[1, 2], [-1, 3], [-3]]}
	}`), &finiteSatSpec); err != nil {
		t.Fatalf("unmarshal finiteSatSpec: %v", err)
	}
	satFrozen, err := FreezeProblemSpec(finiteSatSpec)
	if err != nil {
		t.Fatalf("FreezeProblemSpec(finiteSat): %v", err)
	}
	satPayload := `{"assignment":{"1":false,"2":true,"3":false}}`
	recS, err := EvaluateCandidateAtGate(ctx, satFrozen, CandidateEnvelope{
		RunID:              "compat-finite-sat",
		ProblemHash:        satFrozen.ProblemHash,
		WorkerName:         "sat-worker",
		ClaimedKind:        "sat_cnf",
		VerificationStatus: "unverified",
		ArtifactType:       "json",
		ArtifactPayload:    satPayload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(satPayload)),
	}, store, "noether-nonexistent-lean-bin")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate(finiteSat): %v", err)
	}
	if !recS.Promoted || recS.Verdict != DiscoveryVerdictCertified {
		t.Fatalf("expected CERTIFIED promoted=true for finite-sat.json parameters.cnf, got %+v", recS)
	}
}

func TestDiscoveryGateLeanAbsentHonestUnknown(t *testing.T) {
	ctx := context.Background()
	frozen, err := FreezeProblemSpec(DiscoveryProblemSpec{
		ID:        "lean-absent-test",
		Kind:      "lean_theorem",
		Lane:      "core",
		Statement: json.RawMessage(`{"format":"lean","text":"theorem one_plus_one : 1 + 1 = 2"}`),
	})
	if err != nil {
		t.Fatalf("FreezeProblemSpec: %v", err)
	}
	src := "theorem one_plus_one : 1 + 1 = 2 := by\n  rfl\n"
	cand := CandidateEnvelope{
		RunID:              "lean-absent-run",
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "lean-searchd",
		ClaimedKind:        "lean_theorem",
		VerificationStatus: "unverified",
		ArtifactType:       "lean_source",
		ArtifactPayload:    src,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(src)),
	}
	store, err := OpenDiscoveryStore(t.TempDir())
	if err != nil {
		t.Fatalf("OpenDiscoveryStore: %v", err)
	}
	rec, err := EvaluateCandidateAtGate(ctx, frozen, cand, store, "nonexistent-lean-binary-for-ci-test")
	if err != nil {
		t.Fatalf("EvaluateCandidateAtGate: %v", err)
	}
	if rec.Promoted {
		t.Fatalf("expected Promoted=false when Lean is absent, got true")
	}
	if rec.Verdict != DiscoveryVerdictUnknown {
		t.Fatalf("expected honest UNKNOWN when Lean is absent, got %s", rec.Verdict)
	}
	if rec.RejectReason != "lean_not_available" {
		t.Fatalf("expected RejectReason=lean_not_available, got %q", rec.RejectReason)
	}
}

func TestDiscoveryGateLeanSearchDAndReplayLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not in PATH; skipping live-Lean discovery gate test")
	}

	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()

	storeDir := t.TempDir()
	store, err := OpenDiscoveryStore(storeDir)
	if err != nil {
		t.Fatalf("OpenDiscoveryStore: %v", err)
	}

	theorems := []struct {
		id   string
		stmt string
	}{
		{
			id:   "live-1-plus-1",
			stmt: `{"format":"lean","text":"theorem one_plus_one : 1 + 1 = 2"}`,
		},
		{
			id:   "live-nat-add-zero",
			stmt: `{"format":"lean","text":"theorem nat_add_zero : ∀ n : Nat, n + 0 = n"}`,
		},
	}

	for _, tc := range theorems {
		frozen, err := FreezeProblemSpec(DiscoveryProblemSpec{
			ID:        tc.id,
			Kind:      "lean_theorem",
			Lane:      "core",
			Statement: json.RawMessage(tc.stmt),
		})
		if err != nil {
			t.Fatalf("FreezeProblemSpec(%s): %v", tc.id, err)
		}

		sr, err := RunLeanSearchD(ctx, frozen, 10, leanBin)
		if err != nil {
			t.Fatalf("RunLeanSearchD(%s): %v", tc.id, err)
		}
		if !sr.Found {
			t.Fatalf("RunLeanSearchD(%s) did not find proof (probes=%d, err=%q)", tc.id, sr.Probes, sr.ErrorMsg)
		}
		if sr.Candidate.VerificationStatus != "unverified" {
			t.Fatalf("RunLeanSearchD(%s) must emit unverified candidate, got %q", tc.id, sr.Candidate.VerificationStatus)
		}

		cand := sr.Candidate
		cand.RunID = tc.id
		rec, err := EvaluateCandidateAtGate(ctx, frozen, cand, store, leanBin)
		if err != nil {
			t.Fatalf("EvaluateCandidateAtGate(%s): %v", tc.id, err)
		}
		if !rec.Promoted || rec.Verdict != DiscoveryVerdictProved {
			t.Fatalf("EvaluateCandidateAtGate(%s) got verdict=%s promoted=%v reason=%q, want PROVED", tc.id, rec.Verdict, rec.Promoted, rec.RejectReason)
		}

		replay, err := ReplayDiscoveryRun(ctx, storeDir, tc.id, leanBin)
		if err != nil {
			t.Fatalf("ReplayDiscoveryRun(%s): %v", tc.id, err)
		}
		if !replay.AllOK || replay.ReplayedVerdict != DiscoveryVerdictProved || !replay.MerkleOK {
			t.Fatalf("ReplayDiscoveryRun(%s) failed: %+v", tc.id, replay)
		}
	}

	// Verify DiscoveryLeanSession checkpoint/restore and failed-tactic cache hit.
	frozenAddZero, err := FreezeProblemSpec(DiscoveryProblemSpec{
		ID:        "session-cache-test",
		Kind:      "lean_theorem",
		Lane:      "core",
		Statement: json.RawMessage(`{"format":"lean","text":"theorem nat_add_zero_sess : ∀ n : Nat, n + 0 = n"}`),
	})
	if err != nil {
		t.Fatalf("FreezeProblemSpec: %v", err)
	}
	sess, err := NewDiscoveryLeanSession(frozenAddZero, leanBin, 15*time.Second)
	if err != nil {
		t.Fatalf("NewDiscoveryLeanSession: %v", err)
	}
	cp := sess.Checkpoint()
	tr1, err := sess.ApplyTactic(ctx, "rfl")
	if err != nil {
		t.Fatalf("ApplyTactic(rfl) #1: %v", err)
	}
	if tr1.Solved || tr1.CacheHit {
		t.Fatalf("expected rfl to fail without cache hit on forall goal, got %+v", tr1)
	}
	sess.Restore(cp)
	tr2, err := sess.ApplyTactic(ctx, "rfl")
	if err != nil {
		t.Fatalf("ApplyTactic(rfl) #2: %v", err)
	}
	if !tr2.CacheHit {
		t.Fatalf("expected second rfl on same goal to hit failed-tactic cache, got %+v", tr2)
	}

	// Also run full adversarial demo WITH live Lean (7/7 rejected, 4/4 positive including live Lean PROVED).
	advRep, err := RunDiscoveryAdversarialDemo(ctx, t.TempDir(), leanBin)
	if err != nil {
		t.Fatalf("RunDiscoveryAdversarialDemo(live Lean): %v", err)
	}
	if !advRep.LeanAvailable || advRep.FalsePromotions != 0 || advRep.AdversarialRejected != 7 || advRep.PositivePassed != 4 || !advRep.AllPassed {
		t.Fatalf("live Lean adversarial demo unexpected result: %+v", advRep)
	}
}
