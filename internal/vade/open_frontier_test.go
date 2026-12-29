package vade

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func ofTestFindLeanBin(t *testing.T) string {
	t.Helper()
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	if p, err := exec.LookPath("lean"); err == nil {
		return p
	}
	if home, err := os.UserHomeDir(); err == nil {
		cand := filepath.Join(home, ".elan", "bin", "lean")
		if _, statErr := os.Stat(cand); statErr == nil {
			return cand
		}
	}
	t.Skip("lean 4 binary not available on PATH")
	return ""
}

func ofTestVerifySubGoalsInLean(t *testing.T, leanBin string, subGoals []FrontierSubGoal) {
	t.Helper()
	if len(subGoals) == 0 {
		t.Fatal("expected non-empty subGoals to verify")
	}

	type checkEntry struct {
		thmName string
		sg      FrontierSubGoal
	}
	var entries []checkEntry
	var src strings.Builder

	for _, sg := range subGoals {
		if err := ValidateLeanIdent(sg.Name); err != nil {
			t.Fatalf("subgoal %q has invalid Lean ident: %v", sg.Name, err)
		}
		if err := ValidateLeanStatement(sg.Statement); err != nil {
			t.Fatalf("subgoal %q failed ValidateLeanStatement: %v", sg.Name, err)
		}
		if sg.ExpectRefuted {
			if err := VerifyCandidateProofBody(sg.RefutationTactic); err != nil {
				t.Fatalf("subgoal %q RefutationTactic failed anti-cheat: %v", sg.Name, err)
			}
			refName := "ref_" + sg.Name
			src.WriteString(renderLeanNegatedTheorem(refName, sg.Statement, sg.RefutationTactic))
			fmt.Fprintf(&src, "#print axioms %s\n\n", refName)
			entries = append(entries, checkEntry{thmName: refName, sg: sg})
		} else {
			if err := VerifyCandidateProofBody(sg.ProofBody); err != nil {
				t.Fatalf("subgoal %q ProofBody failed anti-cheat: %v", sg.Name, err)
			}
			src.WriteString(renderLeanTheorem(sg.Name, sg.Statement, sg.ProofBody))
			fmt.Fprintf(&src, "#print axioms %s\n\n", sg.Name)
			entries = append(entries, checkEntry{thmName: sg.Name, sg: sg})
		}
	}

	tmpDir := t.TempDir()
	leanFile := filepath.Join(tmpDir, "verify_open_frontier.lean")
	if err := os.WriteFile(leanFile, []byte(src.String()), 0o600); err != nil {
		t.Fatalf("write lean file: %v", err)
	}

	cmd := exec.Command(leanBin, leanFile)
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		t.Fatalf("lean verification failed: %v\n--- stdout ---\n%s\n--- stderr ---\n%s",
			err, stdout.String(), stderr.String())
	}

	rawLines := strings.Split(strings.TrimSpace(stdout.String()), "\n")
	var axiomLines []string
	for _, line := range rawLines {
		trimmed := strings.TrimSpace(line)
		if trimmed != "" {
			axiomLines = append(axiomLines, trimmed)
		}
	}
	if len(axiomLines) != len(entries) {
		t.Fatalf("expected %d axiom output lines, got %d:\n%s", len(entries), len(axiomLines), stdout.String())
	}
	for i, e := range entries {
		if _, err := VerifyLeanAxiomOutput(axiomLines[i], e.thmName); err != nil {
			t.Fatalf("subgoal %q (%s) failed axiom audit: %v (raw: %q)", e.sg.Name, e.thmName, err, axiomLines[i])
		}
	}
}

func TestOpenFrontierRegistryAndResolve(t *testing.T) {
	reg := OpenFrontierRegistry()
	if len(reg) != 12 {
		t.Fatalf("expected 12 open problems, got %d", len(reg))
	}

	seenIDs := make(map[string]bool)
	seenNames := make(map[string]bool)
	for _, prob := range reg {
		if prob.KnownStatus != "OPEN_UNSOLVED" {
			t.Fatalf("problem %q has KnownStatus=%q, want OPEN_UNSOLVED", prob.ID, prob.KnownStatus)
		}
		if seenIDs[prob.ID] {
			t.Fatalf("duplicate problem ID %q", prob.ID)
		}
		seenIDs[prob.ID] = true
		if seenNames[prob.Name] {
			t.Fatalf("duplicate problem Name %q", prob.Name)
		}
		seenNames[prob.Name] = true

		if err := ValidateLeanIdent(prob.Name); err != nil {
			t.Fatalf("problem %q invalid Lean ident %q: %v", prob.ID, prob.Name, err)
		}
		if err := ValidateLeanStatement(prob.Statement); err != nil {
			t.Fatalf("problem %q failed ValidateLeanStatement: %v", prob.ID, err)
		}

		byID, err := ResolveOpenProblem(prob.ID)
		if err != nil || byID.Name != prob.Name {
			t.Fatalf("ResolveOpenProblem(%q) = (%+v, %v), want %q", prob.ID, byID, err, prob.Name)
		}
		byName, err := ResolveOpenProblem(prob.Name)
		if err != nil || byName.ID != prob.ID {
			t.Fatalf("ResolveOpenProblem(%q) = (%+v, %v), want %q", prob.Name, byName, err, prob.ID)
		}
	}

	for _, want := range []string{
		"collatz", "goldbach", "legendre",
		"twin_primes", "odd_perfect", "brocard",
		"erdos_straus", "beal", "bunyakovsky_sq1",
		"sophie_germain", "mersenne_primes", "fermat_composites",
	} {
		if !seenIDs[want] {
			t.Fatalf("missing required open problem %q in registry", want)
		}
	}
	if _, err := ResolveOpenProblem("nonexistent_conjecture"); err == nil {
		t.Fatal("expected error resolving unknown open problem")
	}
	if _, err := ResolveOpenProblem(""); err == nil {
		t.Fatal("expected error resolving empty open problem id")
	}
}

func TestOpenFrontierEpistemicHonestyAndTypeCheck(t *testing.T) {
	reg := OpenFrontierRegistry()
	for _, prob := range reg {
		if hit, ok := SynthesizeSymbolicProof(prob.Statement); ok {
			t.Fatalf("epistemic violation: open problem %q falsely proved by SynthesizeSymbolicProof (%s)", prob.ID, hit.Engine)
		}
		if cex := HuntCounterexample(prob.Statement); cex.Found {
			t.Fatalf("epistemic violation: open problem %q falsely refuted by HuntCounterexample (%+v)", prob.ID, cex)
		}
	}

	leanBin := ofTestFindLeanBin(t)
	var src strings.Builder
	for _, prob := range reg {
		fmt.Fprintf(&src, "abbrev %s__typecheck : Prop :=\n", prob.Name)
		src.WriteString(indentLeanBlock(prob.Statement, "  "))
		src.WriteString("\n\n")
	}

	tmpDir := t.TempDir()
	leanFile := filepath.Join(tmpDir, "typecheck_open_problems.lean")
	if err := os.WriteFile(leanFile, []byte(src.String()), 0o600); err != nil {
		t.Fatalf("write typecheck file: %v", err)
	}
	cmd := exec.Command(leanBin, leanFile)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("open problem statements failed Lean 4.37.1 type-check: %v\n%s", err, string(out))
	}
}

func TestOpenFrontierCollatzTerrasDensityAndLiveLean(t *testing.T) {
	prob, err := ResolveOpenProblem("collatz")
	if err != nil {
		t.Fatalf("ResolveOpenProblem(collatz): %v", err)
	}

	alreadyLearned := make(map[string]bool)
	alreadyRefuted := make(map[string]bool)
	var allSubGoals []FrontierSubGoal
	var descentRules []FrontierSubGoal
	var finalObstructions []FrontierObstruction

	for round := 1; round <= 3; round++ {
		sgs, obs := GenerateFrontierRoundSubGoals(prob, round, 8, alreadyLearned, alreadyRefuted)
		if len(sgs) == 0 {
			t.Fatalf("collatz round %d produced 0 new sub-goals", round)
		}
		for _, sg := range sgs {
			if alreadyLearned[sg.Name] || alreadyRefuted[sg.Name] {
				t.Fatalf("collatz round %d repeated already-processed sub-goal %q", round, sg.Name)
			}
			if sg.ExpectRefuted {
				alreadyRefuted[sg.Name] = true
			} else {
				alreadyLearned[sg.Name] = true
				if sg.Kind == "congruence_descent" {
					descentRules = append(descentRules, sg)
				}
			}
			allSubGoals = append(allSubGoals, sg)
		}
		finalObstructions = obs
	}

	// Compute exact density of N covered by learned Terras mod-2^m rules at M = 256.
	const M = uint64(256)
	covered := 0
	for r := uint64(0); r < M; r++ {
		for _, rule := range descentRules {
			if r%rule.Modulus == rule.Residue {
				covered++
				break
			}
		}
	}
	density := float64(covered) / float64(M)
	if density <= 0.75 {
		t.Fatalf("expected Collatz Terras density > 0.75 at m=8, got %.4f (%d/%d)", density, covered, M)
	}
	if len(finalObstructions) != int(M)-covered {
		t.Fatalf("expected %d obstructions at mod %d, got %d", int(M)-covered, M, len(finalObstructions))
	}
	found27 := false
	for _, ob := range finalObstructions {
		if ob.Modulus == M && ob.Residue == 27 {
			found27 = true
			break
		}
	}
	if !found27 {
		t.Fatalf("expected classic obstruction residue 27 (mod 256) in final obstructions")
	}

	leanBin := ofTestFindLeanBin(t)
	ofTestVerifySubGoalsInLean(t, leanBin, allSubGoals)
}

func TestOpenFrontierGoldbachAndLegendreLiveLean(t *testing.T) {
	leanBin := ofTestFindLeanBin(t)

	for _, id := range []string{"goldbach", "legendre"} {
		t.Run(id, func(t *testing.T) {
			prob, err := ResolveOpenProblem(id)
			if err != nil {
				t.Fatalf("ResolveOpenProblem(%q): %v", id, err)
			}
			alreadyLearned := make(map[string]bool)
			alreadyRefuted := make(map[string]bool)
			var allSubGoals []FrontierSubGoal

			for round := 1; round <= 3; round++ {
				sgs, obs := GenerateFrontierRoundSubGoals(prob, round, 8, alreadyLearned, alreadyRefuted)
				if len(sgs) == 0 {
					t.Fatalf("%s round %d produced 0 new sub-goals", id, round)
				}
				if len(obs) == 0 {
					t.Fatalf("%s round %d produced 0 obstructions (open problem must remain open)", id, round)
				}
				for _, sg := range sgs {
					if alreadyLearned[sg.Name] || alreadyRefuted[sg.Name] {
						t.Fatalf("%s round %d repeated sub-goal %q", id, round, sg.Name)
					}
					if sg.ExpectRefuted {
						alreadyRefuted[sg.Name] = true
					} else {
						alreadyLearned[sg.Name] = true
					}
					allSubGoals = append(allSubGoals, sg)
				}
			}

			if len(alreadyRefuted) < 3 {
				t.Fatalf("%s expected at least 3 refuted false probes across 3 rounds, got %d", id, len(alreadyRefuted))
			}
			ofTestVerifySubGoalsInLean(t, leanBin, allSubGoals)
		})
	}
}
