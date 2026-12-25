package vade

import "testing"

func TestMaster50BenchmarkSuiteIntegrityAndZeroCallTraps(t *testing.T) {
	suite, err := SelectBenchmarkSuite("master50")
	if err != nil {
		t.Fatalf("SelectBenchmarkSuite(master50) failed: %v", err)
	}
	if len(suite) != 50 {
		t.Fatalf("expected 50 problems in master50, got %d", len(suite))
	}

	seen := make(map[string]bool, len(suite))
	traps := 0
	for _, c := range suite {
		if seen[c.Conjecture.Name] {
			t.Fatalf("duplicate conjecture name %q in master50", c.Conjecture.Name)
		}
		seen[c.Conjecture.Name] = true
		if err := ValidateLeanIdent(c.Conjecture.Name); err != nil {
			t.Fatalf("invalid ident %q: %v", c.Conjecture.Name, err)
		}
		if err := ValidateLeanStatement(c.Conjecture.Statement); err != nil {
			t.Fatalf("invalid statement for %q: %v", c.Conjecture.Name, err)
		}
		if c.ExpectRefuted {
			traps++
			res := HuntCounterexample(c.Conjecture.Statement)
			if !res.Supported || !res.Found {
				t.Fatalf("false trap %q was not caught by HuntCounterexample: %+v", c.Conjecture.Name, res)
			}
		}
	}
	if traps != 10 {
		t.Fatalf("expected 10 false traps in master50, got %d", traps)
	}
}
