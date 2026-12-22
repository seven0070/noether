package ledger

import (
	"path/filepath"
	"testing"

	"noether/internal/kernel"
)

func TestRecordRecallAndSummarize(t *testing.T) {
	dir := t.TempDir()
	lp := filepath.Join(dir, "test.jsonl")

	e1 := Entry{
		Move:         "prove",
		Target:       "examples/02_sos_and_quintic_root.noe",
		SourceSHA256: "abc123",
		Engine:       "vm",
		Status:       kernel.StatusProved,
		ExitCode:     0,
		ElapsedMs:    12.5,
		Obligations:  2,
		CertDigest:   "deadbeef",
	}
	e2 := Entry{
		Move:         "check",
		Target:       "bad.noe",
		SourceSHA256: "def456",
		Status:       kernel.StatusRefuted,
		ExitCode:     1,
		ElapsedMs:    3.1,
		ErrorCode:    "E_DIM_MISMATCH",
		Hint:         "dimensional mismatch on line 4",
	}
	if err := RecordTo(lp, e1); err != nil {
		t.Fatalf("RecordTo e1: %v", err)
	}
	if err := RecordTo(lp, e2); err != nil {
		t.Fatalf("RecordTo e2: %v", err)
	}

	recalled, err := Recall(lp, "other.noe", "abc123")
	if err != nil {
		t.Fatalf("Recall: %v", err)
	}
	if len(recalled) != 1 || recalled[0].CertDigest != "deadbeef" {
		t.Fatalf("unexpected recall result: %+v", recalled)
	}

	sum, err := Summarize(lp, 5)
	if err != nil {
		t.Fatalf("Summarize: %v", err)
	}
	if sum.TotalMoves != 2 || sum.VerifiedWins != 1 || sum.UniqueFiles != 2 {
		t.Fatalf("unexpected summary: %+v", sum)
	}
	if len(sum.TopErrors) != 1 || sum.TopErrors[0].Code != "E_DIM_MISMATCH" {
		t.Fatalf("unexpected top errors: %+v", sum.TopErrors)
	}
}
