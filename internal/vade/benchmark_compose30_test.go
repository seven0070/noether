package vade

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestCompose30SuiteIntegrityAndZeroOverlap(t *testing.T) {
	suite := Compose30Benchmark()
	if len(suite) != 30 {
		t.Fatalf("expected exactly 30 problems in Compose30Benchmark, got %d", len(suite))
	}

	// Collect all existing statements and names from Master50, Frontier30,
	// Apex40, Olympiad30, Frontier12, Int10, and NoetherPrelude.
	existingStmts := make(map[string]string)
	existingNames := make(map[string]string)
	addExisting := func(source, name, stmt string) {
		norm := normalizeStatementWhitespace(stmt)
		existingStmts[norm] = source + ":" + name
		existingNames[name] = source
	}
	for _, c := range Master50BenchmarkSuite() {
		addExisting("Master50", c.Conjecture.Name, c.Conjecture.Statement)
	}
	for _, c := range Frontier30Benchmark() {
		addExisting("Frontier30", c.Conjecture.Name, c.Conjecture.Statement)
	}
	for _, c := range Apex40Benchmark() {
		addExisting("Apex40", c.Conjecture.Name, c.Conjecture.Statement)
	}
	for _, c := range Olympiad30BenchmarkSuite() {
		addExisting("Olympiad30", c.Conjecture.Name, c.Conjecture.Statement)
	}
	for _, c := range FrontierBenchmarkSuite() {
		addExisting("Frontier12", c.Conjecture.Name, c.Conjecture.Statement)
	}
	for _, c := range IntBenchmarkSuite() {
		addExisting("Int10", c.Conjecture.Name, c.Conjecture.Statement)
	}
	for _, l := range NoetherPrelude() {
		addExisting("NoetherPrelude", l.Name, l.Statement)
	}

	wantDomains := map[string]int{
		"cross_domain_conj":       4,
		"descent_consequence":     4,
		"prime_div_lifting":       4,
		"comb_sum_chaining":       4,
		"fib_gcd_div_bridge":      4,
		"ineq_transitivity_chain": 4,
		"false_traps":             6,
	}

	gotDomains := make(map[string]int)
	seenNames := make(map[string]bool, len(suite))
	seenStmts := make(map[string]string, len(suite))
	trueCount := 0
	falseCount := 0

	for _, c := range suite {
		name := c.Conjecture.Name
		stmt := c.Conjecture.Statement
		dom := c.Conjecture.Domain

		if seenNames[name] {
			t.Fatalf("duplicate conjecture name %q in Compose30Benchmark", name)
		}
		seenNames[name] = true
		if src, dup := existingNames[name]; dup {
			t.Fatalf("Compose30 name %q collides with existing %s entry", name, src)
		}
		if err := ValidateLeanIdent(name); err != nil {
			t.Fatalf("invalid Lean identifier %q: %v", name, err)
		}
		if err := ValidateLeanStatement(stmt); err != nil {
			t.Fatalf("invalid Lean statement for %q: %v", name, err)
		}

		norm := normalizeStatementWhitespace(stmt)
		if prev, dup := seenStmts[norm]; dup {
			t.Fatalf("duplicate statement in Compose30Benchmark: %q and %q", prev, name)
		}
		seenStmts[norm] = name
		if src, dup := existingStmts[norm]; dup {
			t.Fatalf("Compose30 case %q overlaps existing statement in %s: %q", name, src, stmt)
		}

		gotDomains[dom]++
		if c.ExpectRefuted {
			falseCount++
			if dom != "false_traps" {
				t.Fatalf("expected ExpectRefuted case %q to have domain false_traps, got %q", name, dom)
			}
		} else {
			trueCount++
			if dom == "false_traps" {
				t.Fatalf("non-refuted case %q must not have domain false_traps", name)
			}
			// Sanity check: the counterexample engine must never falsely refute a true theorem.
			if cex := HuntCounterexample(stmt); cex.Found {
				t.Fatalf("true theorem %q was refuted by HuntCounterexample (%s): %q", name, cex.Summary, stmt)
			}
		}
	}

	if trueCount != 24 || falseCount != 6 {
		t.Fatalf("expected 24 true + 6 false_traps, got %d true + %d false_traps", trueCount, falseCount)
	}
	if len(gotDomains) != len(wantDomains) {
		t.Fatalf("expected %d domains, got %d (%v)", len(wantDomains), len(gotDomains), gotDomains)
	}
	for dom, want := range wantDomains {
		if gotDomains[dom] != want {
			t.Fatalf("domain %q: expected %d cases, got %d", dom, want, gotDomains[dom])
		}
	}
}

func TestCompose30AllStatementsTypeCheckInLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	suite := Compose30Benchmark()

	var body strings.Builder
	var allStmts strings.Builder
	for _, c := range suite {
		allStmts.WriteString(c.Conjecture.Statement)
		allStmts.WriteByte('\n')
		fmt.Fprintf(&body, "def _compose30_prop_%s : Prop := %s\n", c.Conjecture.Name, c.Conjecture.Statement)
	}

	// EnsureCoreDefsFor injects all required pure core Lean 4 definitions without Mathlib.
	// Using `def ... : Prop := ...` type-checks every proposition cleanly with zero sorry/axioms.
	src := EnsureCoreDefsFor(body.String(), allStmts.String())

	leanPath := filepath.Join(t.TempDir(), "compose30_typecheck.lean")
	if err := os.WriteFile(leanPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write typecheck file: %v", err)
	}

	cmd := exec.Command(leanBin, leanPath)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("Lean 4.37.1 failed to type-check Compose30 statements: %v\noutput:\n%s", err, string(out))
	}
	if trimmed := strings.TrimSpace(string(out)); trimmed != "" {
		t.Fatalf("expected clean Lean 4 type-check with zero warnings/output, got:\n%s", trimmed)
	}
}

func TestCompose30FalseTrapsZeroCallRefutation(t *testing.T) {
	leanBin := findLeanBinary(t)
	ctx := context.Background()

	// Never-called proposer enforces strictly 0 AI/proposer calls for every false trap.
	never := scriptedProposer{fn: func(_ context.Context, conj LeanConjecture, _ []VerifiedLemma, _ int, _ string) (string, error) {
		t.Fatalf("proposer must not be invoked on false trap %q", conj.Name)
		return "", nil
	}}

	suite := Compose30Benchmark()
	refuted := 0
	for _, c := range suite {
		if !c.ExpectRefuted {
			continue
		}
		refuted++
		t.Run(c.Conjecture.Name, func(t *testing.T) {
			cex := HuntCounterexample(c.Conjecture.Statement)
			if !cex.Supported || !cex.Found {
				t.Fatalf("HuntCounterexample failed to catch false trap %q: %+v", c.Conjecture.Name, cex)
			}

			out, err := ProveConjectureLoop(ctx, c.Conjecture, NewLemmaLibrary(), never, leanBin, t.TempDir())
			if err != nil {
				t.Fatalf("ProveConjectureLoop errored on %q: %v", c.Conjecture.Name, err)
			}
			if out.EpistemicStatus != "REFUTED" || !out.VerifiedByLean || out.Attempts != 0 {
				t.Fatalf("expected 0-call Lean-verified REFUTED for %q, got %+v", c.Conjecture.Name, out)
			}
			if out.Counterexample == "" {
				t.Fatalf("expected non-empty counterexample summary for %q", c.Conjecture.Name)
			}
			if strings.Contains(out.Axioms, "sorryAx") {
				t.Fatalf("refutation for %q used sorryAx: %s", c.Conjecture.Name, out.Axioms)
			}
			if strings.Contains(out.Axioms, "Lean.ofReduceBool") {
				t.Fatalf("refutation for %q used Lean.ofReduceBool: %s", c.Conjecture.Name, out.Axioms)
			}
			t.Logf("%s refuted in %dms with witness (%s), axioms: %s",
				c.Conjecture.Name, out.ElapsedMs, out.Counterexample, out.Axioms)
		})
	}
	if refuted != 6 {
		t.Fatalf("expected 6 false traps tested, got %d", refuted)
	}
}

func TestCompose30NonTrivialityAgainstAtomicEngines(t *testing.T) {
	// Invoke the 7 atomic symbolic engines directly (not SynthesizeSymbolicProof)
	// so this non-triviality check stays permanently green after the multi-step
	// cross-engine composer is wired into SynthesizeSymbolicProof.
	atomicEngines := []struct {
		name string
		fn   func(string) (string, bool)
	}{
		{SymbolicEngineQuotientRing, SynthesizeQuotientProof},
		{SymbolicEngineGCDDescent, SynthesizeGCDDescentProof},
		{SymbolicEngineAlgebraicGapCone, SynthesizeAlgebraicProof},
		{SymbolicEngineThresholdInduction, SynthesizeInductionProof},
		{SymbolicEngineCombGraph, SynthesizeCombGraphProof},
		{SymbolicEngineOrderDivDescent, SynthesizeOrderDivProof},
		{SymbolicEnginePrimeNTField, SynthesizePrimeNTProof},
	}

	suite := Compose30Benchmark()
	totalTrue := 0
	unsolved := 0
	for _, c := range suite {
		if c.ExpectRefuted {
			// Soundness check: no atomic engine should ever synthesize a proof for a false trap.
			for _, eng := range atomicEngines {
				if _, ok := eng.fn(c.Conjecture.Statement); ok {
					t.Errorf("atomic engine %s falsely returned ok=true on false trap %q", eng.name, c.Conjecture.Name)
				}
			}
			continue
		}
		totalTrue++
		solvedBy := ""
		for _, eng := range atomicEngines {
			if _, ok := eng.fn(c.Conjecture.Statement); ok {
				solvedBy = eng.name
				break
			}
		}
		if solvedBy == "" {
			unsolved++
		} else {
			t.Logf("atomic engine %s already solved true case %q", solvedBy, c.Conjecture.Name)
		}
	}

	t.Logf("Compose30 non-triviality: %d/%d true theorems unsolved by all 7 atomic engines", unsolved, totalTrue)
	if totalTrue != 24 {
		t.Fatalf("expected 24 true theorems in Compose30Benchmark, got %d", totalTrue)
	}
	if unsolved < 20 {
		t.Fatalf("expected at least 20/24 true Compose30 theorems to require multi-step composition (ok==false from all 7 atomic engines), got only %d/%d unsolved", unsolved, totalTrue)
	}
}
