package solverbridge

import (
	"context"
	"os"
	"path/filepath"
	"testing"
	"time"

	"noether/internal/kernel"
)

func TestExternalSolverBridgeVerifiedAndForged(t *testing.T) {
	dir := t.TempDir()
	unsatCNF := filepath.Join(dir, "unsat.cnf")
	if err := os.WriteFile(unsatCNF, []byte("p cnf 1 2\n1 0\n-1 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	// External solver script emitting valid DRAT proof "0"
	res, err := RunExternalDRAT(context.Background(), "/bin/sh",
		[]string{"-c", "printf '0\\n' > \"$1\"", "--", "{drat}"}, unsatCNF, 5*time.Second)
	if err != nil {
		t.Fatalf("RunExternalDRAT: %v", err)
	}
	if !res.Verdict.Valid || res.VerifiedStatus != kernel.StatusProved {
		t.Fatalf("expected PROVED external DRAT, got %+v", res)
	}

	// Lying external solver claiming UNSAT ("0") on a SAT formula MUST be REFUTED.
	satCNF := filepath.Join(dir, "sat.cnf")
	if err := os.WriteFile(satCNF, []byte("p cnf 1 1\n1 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	fres, err := RunExternalDRAT(context.Background(), "/bin/sh",
		[]string{"-c", "printf '0\\n' > \"$1\"", "--", "{drat}"}, satCNF, 5*time.Second)
	if err != nil {
		t.Fatalf("RunExternalDRAT forged: %v", err)
	}
	if fres.Verdict.Valid || fres.VerifiedStatus != kernel.StatusRefuted {
		t.Fatalf("expected lying external solver to be REFUTED, got %+v", fres)
	}
}
