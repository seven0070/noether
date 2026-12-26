package vade

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestUniversal40SuiteIntegrityAndZeroOverlap(t *testing.T) {
	suite := Universal40Benchmark()
	if len(suite) != 40 {
		t.Fatalf("expected exactly 40 problems in Universal40Benchmark, got %d", len(suite))
	}

	// Collect all existing statements and names from Master50, Frontier30,
	// Apex40, Compose30, Olympiad30, Frontier12, Int10, and NoetherPrelude.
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
	for _, c := range Compose30Benchmark() {
		addExisting("Compose30", c.Conjecture.Name, c.Conjecture.Statement)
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
		"rat_inequalities":          8,
		"rat_field_identities":      6,
		"abstract_algebra_matrices": 10,
		"structural_lists":          8,
		"false_traps":               8,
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
			t.Fatalf("duplicate conjecture name %q in Universal40Benchmark", name)
		}
		seenNames[name] = true
		if src, dup := existingNames[name]; dup {
			t.Fatalf("Universal40 name %q collides with existing %s entry", name, src)
		}
		if err := ValidateLeanIdent(name); err != nil {
			t.Fatalf("invalid Lean identifier %q: %v", name, err)
		}
		if err := ValidateLeanStatement(stmt); err != nil {
			t.Fatalf("invalid Lean statement for %q: %v", name, err)
		}

		norm := normalizeStatementWhitespace(stmt)
		if prev, dup := seenStmts[norm]; dup {
			t.Fatalf("duplicate statement in Universal40Benchmark: %q and %q", prev, name)
		}
		seenStmts[norm] = name
		if src, dup := existingStmts[norm]; dup {
			t.Fatalf("Universal40 case %q overlaps existing statement in %s: %q", name, src, stmt)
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
			// Soundness check: neither HuntRatAndStructCounterexample nor HuntCounterexample
			// may ever falsely refute any of the 32 true theorems in Universal40.
			if cex := HuntRatAndStructCounterexample(stmt); cex.Found {
				t.Fatalf("true theorem %q was falsely refuted by HuntRatAndStructCounterexample (%s): %q", name, cex.Summary, stmt)
			}
			if cex := HuntCounterexample(stmt); cex.Found {
				t.Fatalf("true theorem %q was falsely refuted by HuntCounterexample (%s): %q", name, cex.Summary, stmt)
			}
		}
	}

	if trueCount != 32 || falseCount != 8 {
		t.Fatalf("expected 32 true + 8 false_traps, got %d true + %d false_traps", trueCount, falseCount)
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

func TestUniversal40AllStatementsTypeCheckInLean(t *testing.T) {
	leanBin := findLeanBinary(t)
	suite := Universal40Benchmark()

	var body strings.Builder
	var allStmts strings.Builder
	for _, c := range suite {
		allStmts.WriteString(c.Conjecture.Statement)
		allStmts.WriteByte('\n')
		fmt.Fprintf(&body, "def _universal40_prop_%s : Prop := %s\n", c.Conjecture.Name, c.Conjecture.Statement)
	}

	src := EnsureCoreDefsFor(body.String(), allStmts.String())

	leanPath := filepath.Join(t.TempDir(), "universal40_typecheck.lean")
	if err := os.WriteFile(leanPath, []byte(src), 0o644); err != nil {
		t.Fatalf("write typecheck file: %v", err)
	}

	cmd := exec.Command(leanBin, leanPath)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("Lean 4.37.1 failed to type-check Universal40 statements: %v\noutput:\n%s", err, string(out))
	}
	if trimmed := strings.TrimSpace(string(out)); trimmed != "" {
		t.Fatalf("expected clean Lean 4 type-check with zero warnings/output, got:\n%s", trimmed)
	}
}

func TestUniversal40FalseTrapsLiveLeanRefutation(t *testing.T) {
	leanBin := findLeanBinary(t)
	suite := Universal40Benchmark()

	refuted := 0
	for _, c := range suite {
		if !c.ExpectRefuted {
			continue
		}
		refuted++
		t.Run(c.Conjecture.Name, func(t *testing.T) {
			cex := HuntRatAndStructCounterexample(c.Conjecture.Statement)
			if !cex.Supported || !cex.Found {
				t.Fatalf("HuntRatAndStructCounterexample failed to catch false trap %q: %+v", c.Conjecture.Name, cex)
			}
			if strings.TrimSpace(cex.Summary) == "" {
				t.Fatalf("expected non-empty counterexample summary for %q", c.Conjecture.Name)
			}
			_, axLine, err := VerifyCounterexampleInLean(leanBin, t.TempDir(), c.Conjecture.Name, c.Conjecture.Statement, cex)
			if err != nil {
				t.Fatalf("VerifyCounterexampleInLean failed on %q (%s): %v", c.Conjecture.Name, cex.Summary, err)
			}
			assertCleanRefutationAxioms(t, c.Conjecture.Name, axLine)
			t.Logf("%s refuted (0 AI calls) with witness (%s), axioms: %s",
				c.Conjecture.Name, cex.Summary, axLine)
		})
	}
	if refuted != 8 {
		t.Fatalf("expected 8 false traps tested, got %d", refuted)
	}
}
