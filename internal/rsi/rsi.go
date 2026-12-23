package rsi

import (
	"fmt"
	"time"

	"noether/internal/kernel"
	"noether/internal/swarm"
)

// CycleReport records one Verifier-Gated RSI cycle:
// Baseline -> Diagnose -> Sandbox Repair -> Verify -> Promote/Rollback.
type CycleReport struct {
	Cycle             int           `json:"cycle"`
	BaselineTargets   int           `json:"baseline_targets"`
	PromotedRepairs   int           `json:"promoted_repairs"`
	RolledBack        int           `json:"rolled_back"`
	OverallStatus     kernel.Status `json:"overall_status"`
	ElapsedMs         float64       `json:"elapsed_ms"`
	Summary           string        `json:"summary"`
	SwarmReport       swarm.Report  `json:"swarm_report"`
}

// RunCycle executes one isolated, verifier-gated RSI cycle across a target suite.
// Hard invariant: never weakens TCB, never promotes unverified patches.
func RunCycle(cycle int, targets []string, workers int) CycleReport {
	t0 := time.Now()
	sr := swarm.Run(targets, workers)
	elapsed := float64(time.Since(t0).Microseconds()) / 1000.0
	return CycleReport{
		Cycle:           cycle,
		BaselineTargets: sr.TotalTargets,
		PromotedRepairs: sr.AutoRepaired,
		RolledBack:      sr.StillRefuted,
		OverallStatus:   sr.OverallStatus,
		ElapsedMs:       elapsed,
		Summary: fmt.Sprintf("RSI cycle %d: %d/%d verified clean (%d auto-repaired in sandbox, %d rolled back, status=%s, %.1fms)",
			cycle, sr.VerifiedClean, sr.TotalTargets, sr.AutoRepaired, sr.StillRefuted, sr.OverallStatus, elapsed),
		SwarmReport: sr,
	}
}
