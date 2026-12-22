package envelope

import (
	"testing"

	"noether/internal/kernel"
)

func TestVerifyDRATEnvelopeValidAndForged(t *testing.T) {
	// Classic trivially UNSAT CNF: (x1) AND (-x1). Empty clause "0" is RUP-derivable in 1 step.
	cnf := "p cnf 1 2\n1 0\n-1 0\n"
	valid := &Envelope{
		Schema:       SchemaV1,
		Origin:       "external-cadical-mock",
		Claim:        "pigeonhole-1 UNSAT",
		SourceSHA256: sha256Hex([]byte(cnf)),
		Kind:         "drat",
		CNF:          cnf,
		DRAT:         "0\n",
	}
	v := Verify(valid)
	if !v.Valid || v.VerifiedStatus != kernel.StatusProved {
		t.Fatalf("expected valid PROVED DRAT envelope, got %+v", v)
	}

	// Forged proof on SAT CNF: (x1) alone is SAT, so claiming empty clause "0" MUST be rejected.
	satCNF := "p cnf 1 1\n1 0\n"
	forged := &Envelope{
		Schema:       SchemaV1,
		Origin:       "untrusted-agent",
		Claim:        "forged UNSAT",
		SourceSHA256: sha256Hex([]byte(satCNF)),
		Kind:         "drat",
		CNF:          satCNF,
		DRAT:         "0\n",
	}
	fv := Verify(forged)
	if fv.Valid || fv.VerifiedStatus != kernel.StatusRefuted {
		t.Fatalf("expected forged DRAT envelope to be REFUTED, got %+v", fv)
	}
}
