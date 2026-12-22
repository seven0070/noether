package repair

import (
	"testing"

	"noether/internal/kernel"
)

func TestAutoRepairKeplerDimensionMismatch(t *testing.T) {
	// Real failing test file in Noether: missing mass factor m in gravitational potential energy.
	res, err := Attempt("../../testdata/fail/01_unit_mismatch_kepler.noe")
	if err != nil {
		t.Fatalf("Attempt failed: %v", err)
	}
	if !res.Repaired {
		t.Fatalf("expected verified auto-repair to succeed, got: %+v", res)
	}
	if res.BeforeStatus != kernel.StatusRefuted || res.AfterStatus != kernel.StatusChecked || res.AfterRefuted != 0 {
		t.Fatalf("unexpected status transition: before=%s(%d) after=%s(%d)",
			res.BeforeStatus, res.BeforeRefuted, res.AfterStatus, res.AfterRefuted)
	}
}
