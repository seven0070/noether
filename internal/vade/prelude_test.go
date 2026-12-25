package vade

import (
	"os"
	"path/filepath"
	"testing"
)

func TestNoetherPreludeAllVerifiedByLean(t *testing.T) {
	prelude := NoetherPrelude()
	if len(prelude) < 16 {
		t.Fatalf("expected at least 16 prelude lemmas, got %d", len(prelude))
	}

	// Static anti-cheat & schema validation always runs (even without lean binary).
	lib := NewLemmaLibrary()
	for _, l := range prelude {
		if err := ValidateLeanIdent(l.Name); err != nil {
			t.Fatalf("prelude invalid ident %q: %v", l.Name, err)
		}
		if err := ValidateLeanStatement(l.Statement); err != nil {
			t.Fatalf("prelude invalid statement %q: %v", l.Name, err)
		}
		if err := VerifyCandidateProofBody(l.ProofBody); err != nil {
			t.Fatalf("prelude invalid proof body %q: %v", l.Name, err)
		}
		if err := lib.Add(l); err != nil {
			t.Fatalf("prelude Add %q failed: %v", l.Name, err)
		}
	}
	if added := LoadPreludeInto(lib); added != 0 {
		t.Fatalf("idempotent LoadPreludeInto expected 0 added, got %d", added)
	}

	// Live Lean 4 kernel + #print axioms verification for the full prelude.
	leanBin := findLeanBinary(t)
	tmpFile := filepath.Join(t.TempDir(), "noether_prelude.lean")
	if err := os.WriteFile(tmpFile, []byte(lib.Preamble()), 0o644); err != nil {
		t.Fatalf("write prelude file: %v", err)
	}
	// Check the entire prelude compiles with zero warnings/errors, and audit the final compound lemmas.
	if _, err := RunLeanCheck(leanBin, tmpFile, "noether_3var_quad_nat"); err != nil {
		t.Fatalf("NoetherPrelude failed Lean 4 kernel/axiom audit (noether_3var_quad_nat): %v", err)
	}
	if _, err := RunLeanCheck(leanBin, tmpFile, "noether_consec3_mod6"); err != nil {
		t.Fatalf("NoetherPrelude failed Lean 4 kernel/axiom audit (noether_consec3_mod6): %v", err)
	}
	if _, err := RunLeanCheck(leanBin, tmpFile, "noether_bernoulli_nat"); err != nil {
		t.Fatalf("NoetherPrelude failed Lean 4 kernel/axiom audit (noether_bernoulli_nat): %v", err)
	}
}
