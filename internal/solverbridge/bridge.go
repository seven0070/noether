package solverbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"noether/internal/envelope"
	"noether/internal/kernel"
)

// RunResult is the zero-trust verified result of invoking an external SAT solver.
type RunResult struct {
	Solver         string             `json:"solver"`
	CNFPath        string             `json:"cnf_path"`
	ElapsedMs      float64            `json:"elapsed_ms"`
	Envelope       *envelope.Envelope `json:"envelope,omitempty"`
	Verdict        envelope.Verdict   `json:"verdict"`
	VerifiedStatus kernel.Status      `json:"verified_status"`
}

// RunExternalDRAT invokes an untrusted external solver command (which receives
// {cnf} and {drat} paths) inside a bounded context, wraps its output into a
// Proof-Carrying Envelope, and independently verifies the DRAT proof against
// internal/drat. Never trusts solver exit codes or stdout claims alone.
func RunExternalDRAT(ctx context.Context, solverBin string, argsTemplate []string, cnfPath string, timeout time.Duration) (RunResult, error) {
	if timeout <= 0 {
		timeout = 30 * time.Second
	}
	cnfBytes, err := os.ReadFile(cnfPath)
	if err != nil {
		return RunResult{}, fmt.Errorf("solverbridge: read cnf: %w", err)
	}
	tmpDir, err := os.MkdirTemp("", "noether-extsolver-*")
	if err != nil {
		return RunResult{}, err
	}
	defer os.RemoveAll(tmpDir)

	dratPath := filepath.Join(tmpDir, "proof.drat")
	args := make([]string, len(argsTemplate))
	for i, a := range argsTemplate {
		a = strings.ReplaceAll(a, "{cnf}", cnfPath)
		a = strings.ReplaceAll(a, "{drat}", dratPath)
		args[i] = a
	}

	cctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	t0 := time.Now()
	cmd := exec.CommandContext(cctx, solverBin, args...)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	_ = cmd.Run() // Exit code is untrusted (SAT solvers often return 10=SAT, 20=UNSAT).
	elapsed := float64(time.Since(t0).Microseconds()) / 1000.0

	dratBytes, err := os.ReadFile(dratPath)
	if err != nil {
		return RunResult{
			Solver:         solverBin,
			CNFPath:        cnfPath,
			ElapsedMs:      elapsed,
			VerifiedStatus: kernel.StatusUnknown,
			Verdict: envelope.Verdict{
				Valid:          false,
				Origin:         solverBin,
				Kind:           "drat",
				VerifiedStatus: kernel.StatusUnknown,
				Error:          fmt.Sprintf("solver produced no DRAT proof (%v): %s", err, strings.TrimSpace(stderr.String())),
			},
		}, nil
	}

	sum := sha256.Sum256(cnfBytes)
	env := &envelope.Envelope{
		Schema:       envelope.SchemaV1,
		Origin:       filepath.Base(solverBin),
		Claim:        "UNSAT via external solver DRAT",
		SourceSHA256: hex.EncodeToString(sum[:]),
		Kind:         "drat",
		CNF:          string(cnfBytes),
		DRAT:         string(dratBytes),
	}
	verdict := envelope.Verify(env)
	return RunResult{
		Solver:         solverBin,
		CNFPath:        cnfPath,
		ElapsedMs:      elapsed,
		Envelope:       env,
		Verdict:        verdict,
		VerifiedStatus: verdict.VerifiedStatus,
	}, nil
}
