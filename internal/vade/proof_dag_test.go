package vade

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func pdTestIndentProof(body string) string {
	lines := strings.Split(strings.TrimSpace(body), "\n")
	for i, l := range lines {
		lines[i] = "  " + l
	}
	return strings.Join(lines, "\n")
}

func TestProofDAGDeterministicHashAndDedup(t *testing.T) {
	lemmasA := []VerifiedLemma{
		{
			Name:      "step_a",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n > 5 → n > 2",
			ProofBody: "intro n h\nomega",
			Axioms:    "'step_a' depends on axioms: [propext, Classical.choice, Quot.sound]",
		},
		{
			Name:      "step_b",
			Domain:    "algebra",
			Statement: "∀ n : Nat, n > 2 → n > 0",
			ProofBody: "intro n h\nomega",
			Axioms:    "'step_b' depends on axioms: [propext, Classical.choice, Quot.sound]",
		},
		{
			Name:      "uses_step_a",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n > 10 → n > 2",
			ProofBody: "intro n h\nexact step_a n (by omega)",
			Axioms:    "'uses_step_a' depends on axioms: [propext, Classical.choice, Quot.sound]",
		},
	}

	entriesA := []TrajectoryEntry{
		{
			Seq:            1,
			RecordType:     TrajRecordLemmaVerified,
			SearchID:       "search-1",
			NodeID:         "root-and",
			NodeKind:       "AND",
			GoalName:       "step_a",
			Statement:      "forall n : Nat, n > 5 -> n > 2 -- comment\n",
			ProofBody:      "by\n  intro n h\n  omega\n",
			VerifiedByLean: true,
		},
		{
			Seq:            2,
			RecordType:     TrajRecordLemmaVerified,
			SearchID:       "search-1",
			NodeID:         "child-1",
			ParentID:       "root-and",
			NodeKind:       "OR",
			GoalName:       "step_b",
			Statement:      "∀ n : Nat, n > 2 → n > 0",
			ProofBody:      "intro n h\nomega",
			VerifiedByLean: true,
		},
		{
			Seq:            3,
			RecordType:     TrajRecordTacticAttempt,
			SearchID:       "search-1",
			NodeID:         "failed-1",
			GoalName:       "unverified_bad",
			Statement:      "∀ n : Nat, n = 0",
			ProofBody:      "omega",
			VerifiedByLean: false,
		},
	}

	// Reversed order of both slices.
	lemmasB := []VerifiedLemma{lemmasA[2], lemmasA[1], lemmasA[0]}
	entriesB := []TrajectoryEntry{entriesA[2], entriesA[1], entriesA[0]}

	dag1 := BuildCanonicalProofDAG(entriesA, lemmasA)
	dag2 := BuildCanonicalProofDAG(entriesB, lemmasB)

	if dag1.DAGHash == "" {
		t.Fatal("expected non-empty DAGHash")
	}
	if dag1.DAGHash != dag2.DAGHash {
		t.Fatalf("DAGHash not deterministic across input permutations:\n  dag1=%s\n  dag2=%s", dag1.DAGHash, dag2.DAGHash)
	}
	if len(dag1.Nodes) != 3 {
		t.Fatalf("expected 3 deduplicated verified nodes, got %d", len(dag1.Nodes))
	}
	if dag1.TotalProofBytes <= 0 || dag1.TotalProofBytes != dag2.TotalProofBytes {
		t.Fatalf("unexpected TotalProofBytes: dag1=%d dag2=%d", dag1.TotalProofBytes, dag2.TotalProofBytes)
	}

	edgeKinds := make(map[string]int)
	for _, e := range dag1.Edges {
		edgeKinds[e.Kind]++
	}
	if edgeKinds["uses_lemma"] < 1 {
		t.Fatalf("expected at least 1 uses_lemma edge, got %v", edgeKinds)
	}
	if edgeKinds["and_child"] < 1 {
		t.Fatalf("expected at least 1 and_child edge, got %v", edgeKinds)
	}
	if edgeKinds["implication_chain"] < 1 {
		t.Fatalf("expected at least 1 implication_chain edge, got %v", edgeKinds)
	}
}

func TestProofDAGMineRecurringSubproofs(t *testing.T) {
	lemmas := []VerifiedLemma{
		{
			Name:      "nt_lem1",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n + 1 > n",
			ProofBody: "intro n\nomega",
		},
		{
			Name:      "alg_lem1",
			Domain:    "algebra",
			Statement: "∀ n : Nat, n + 2 > n",
			ProofBody: "intro n\nomega",
		},
		{
			Name:      "comb_lem1",
			Domain:    "combinatorics",
			Statement: "∀ n : Nat, n + 3 > n",
			ProofBody: "intro n; omega",
		},
	}

	dag := BuildCanonicalProofDAG(nil, lemmas)
	rec := MineRecurringSubproofs(dag, 2)
	if len(rec) < 2 {
		t.Fatalf("expected at least 2 recurring subproofs (intro n, omega), got %d: %+v", len(rec), rec)
	}

	foundOmega := false
	for _, r := range rec {
		if r.CanonicalStep == "omega" {
			foundOmega = true
			if r.Occurrences != 3 {
				t.Fatalf("expected omega Occurrences=3, got %d", r.Occurrences)
			}
			if len(r.Domains) != 3 {
				t.Fatalf("expected omega across 3 domains, got %v", r.Domains)
			}
			if len(r.SourceNodes) != 3 {
				t.Fatalf("expected omega across 3 source nodes, got %v", r.SourceNodes)
			}
			if r.PatternHash == "" {
				t.Fatal("expected non-empty PatternHash")
			}
		}
	}
	if !foundOmega {
		t.Fatalf("expected 'omega' in recurring subproofs, got %+v", rec)
	}
}

func TestProofDAGMineImplicationChainsLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)

	lemmas := []VerifiedLemma{
		{
			Name:      "step_gt5_gt2",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n > 5 → n > 2",
			ProofBody: "intro n h\nomega",
		},
		{
			Name:      "step_gt2_gt0",
			Domain:    "algebra",
			Statement: "∀ m : Nat, m > 2 → m > 0",
			ProofBody: "intro m h\nomega",
		},
	}

	dag := BuildCanonicalProofDAG(nil, lemmas)
	cands := MineImplicationChains(dag)
	if len(cands) == 0 {
		t.Fatal("expected at least 1 composed implication-chain candidate")
	}

	var chosen *MinedLemmaCandidate
	for i := range cands {
		if cands[i].Operator == CompressOpComposeChain &&
			pdCanonicalizeStmt(cands[i].Statement) == pdCanonicalizeStmt("∀ n : Nat, n > 5 → n > 0") {
			chosen = &cands[i]
			break
		}
	}
	if chosen == nil {
		t.Fatalf("expected composed candidate for `∀ n : Nat, n > 5 → n > 0`, got %+v", cands)
	}
	if chosen.CrossDomainReuse != 2 {
		t.Fatalf("expected CrossDomainReuse=2, got %d", chosen.CrossDomainReuse)
	}

	leanSrc := fmt.Sprintf(`theorem %s : %s := by
%s

theorem %s : %s := by
%s

theorem %s : %s := by
%s
`,
		lemmas[0].Name, lemmas[0].Statement, pdTestIndentProof(lemmas[0].ProofBody),
		lemmas[1].Name, lemmas[1].Statement, pdTestIndentProof(lemmas[1].ProofBody),
		chosen.Name, chosen.Statement, pdTestIndentProof(chosen.ProofBody),
	)

	leanPath := filepath.Join(t.TempDir(), "chain_test.lean")
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o600); err != nil {
		t.Fatalf("write lean file: %v", err)
	}

	axiomLine, err := RunLeanCheck(leanBin, leanPath, chosen.Name)
	if err != nil {
		t.Fatalf("RunLeanCheck failed for composed chain %s:\n%s\nerr: %v", chosen.Name, leanSrc, err)
	}
	if _, err := VerifyLeanAxiomOutput(axiomLine, chosen.Name); err != nil {
		t.Fatalf("VerifyLeanAxiomOutput failed: %v (line=%q)", err, axiomLine)
	}
}

func TestProofDAGAntiUnifyStatementsLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)

	lemmas := []VerifiedLemma{
		{
			Name:      "mul_two_succ",
			Domain:    "algebra",
			Statement: "∀ n : Nat, 2 * (n + 1) = 2 * n + 2",
			ProofBody: "intro n\nomega",
		},
		{
			Name:      "mul_three_succ",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, 3 * (n + 1) = 3 * n + 3",
			ProofBody: "intro n\nomega",
		},
	}

	dag := BuildCanonicalProofDAG(nil, lemmas)
	cands := AntiUnifyStatements(dag)
	if len(cands) == 0 {
		t.Fatal("expected at least 1 anti-unified candidate")
	}

	wantStmt := "∀ (k n : Nat), k * (n + 1) = k * n + k"
	var chosen *MinedLemmaCandidate
	for i := range cands {
		if cands[i].Operator == CompressOpAntiUnify && cands[i].Statement == wantStmt {
			chosen = &cands[i]
			break
		}
	}
	if chosen == nil {
		t.Fatalf("expected anti-unified statement %q, got %+v", wantStmt, cands)
	}
	if chosen.CrossDomainReuse != 2 {
		t.Fatalf("expected CrossDomainReuse=2, got %d", chosen.CrossDomainReuse)
	}

	leanSrc := fmt.Sprintf("theorem %s : %s := by\n%s\n",
		chosen.Name, chosen.Statement, pdTestIndentProof(chosen.ProofBody))
	leanPath := filepath.Join(t.TempDir(), "antiunify_test.lean")
	if err := os.WriteFile(leanPath, []byte(leanSrc), 0o600); err != nil {
		t.Fatalf("write lean file: %v", err)
	}

	axiomLine, err := RunLeanCheck(leanBin, leanPath, chosen.Name)
	if err != nil {
		t.Fatalf("RunLeanCheck failed for anti-unified lemma %s:\n%s\nerr: %v", chosen.Name, leanSrc, err)
	}
	if _, err := VerifyLeanAxiomOutput(axiomLine, chosen.Name); err != nil {
		t.Fatalf("VerifyLeanAxiomOutput failed: %v (line=%q)", err, axiomLine)
	}
}

func TestProofDAGMinimizeAssumptionsLiveLean(t *testing.T) {
	leanBin := findLeanBinary(t)

	lemmas := []VerifiedLemma{
		{
			Name:      "redundant_hyp_thm",
			Domain:    "number_theory",
			Statement: "∀ n : Nat, n > 5 → n < 100 → n > 0",
			ProofBody: "intro n h1 h2\nomega",
		},
	}

	dag := BuildCanonicalProofDAG(nil, lemmas)
	cands := MinimizeAssumptions(dag)
	if len(cands) != 2 {
		t.Fatalf("expected 2 assumption-minimization candidates, got %d: %+v", len(cands), cands)
	}

	var passCount, failCount int
	tmpDir := t.TempDir()
	for i, cand := range cands {
		if cand.Operator != CompressOpMinimizeAssumptions {
			t.Fatalf("unexpected operator %q", cand.Operator)
		}
		leanSrc := fmt.Sprintf("theorem %s : %s := by\n%s\n",
			cand.Name, cand.Statement, pdTestIndentProof(cand.ProofBody))
		leanPath := filepath.Join(tmpDir, fmt.Sprintf("min_%d.lean", i))
		if err := os.WriteFile(leanPath, []byte(leanSrc), 0o600); err != nil {
			t.Fatalf("write lean file: %v", err)
		}
		axiomLine, err := RunLeanCheck(leanBin, leanPath, cand.Name)
		if err == nil {
			if _, axErr := VerifyLeanAxiomOutput(axiomLine, cand.Name); axErr != nil {
				t.Fatalf("VerifyLeanAxiomOutput failed for %s: %v", cand.Name, axErr)
			}
			passCount++
		} else {
			failCount++
		}
	}

	if passCount != 1 || failCount != 1 {
		t.Fatalf("expected exactly 1 passing (redundant hyp dropped) and 1 failing (needed hyp dropped) candidate, got pass=%d fail=%d", passCount, failCount)
	}
}
