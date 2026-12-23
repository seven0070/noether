package swarm

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"sync"
	"time"

	"noether/internal/cells"
	"noether/internal/kernel"
	"noether/internal/repair"
)

// WorkerResult is the verified outcome of one isolated swarm worker.
type WorkerResult struct {
	WorkerID     int           `json:"worker_id"`
	Target       string        `json:"target"`
	Mode         string        `json:"mode"` // "cells" or "repair"
	Status       kernel.Status `json:"status"`
	RefutedCells int           `json:"refuted_cells"`
	Repaired     bool          `json:"repaired"`
	Strategy     string        `json:"strategy,omitempty"`
	ElapsedMs    float64       `json:"elapsed_ms"`
	Error        string        `json:"error,omitempty"`
}

// Report summarizes an N-worker isolated swarm run.
type Report struct {
	Workers       int            `json:"workers"`
	TotalTargets  int            `json:"total_targets"`
	VerifiedClean int            `json:"verified_clean"`
	AutoRepaired  int            `json:"auto_repaired"`
	StillRefuted  int            `json:"still_refuted"`
	OverallStatus kernel.Status  `json:"overall_status"`
	ElapsedMs     float64        `json:"elapsed_ms"`
	Results       []WorkerResult `json:"results"`
}

// Run executes an N-worker isolated sandbox swarm across targets. Each worker
// runs in its own disposable sandbox directory with zero shared mutable state,
// analyzing symbol cells and attempting verified Level-8 auto-repair on any
// refuted target.
func Run(targets []string, workers int) Report {
	if workers <= 0 {
		workers = 4
	}
	if workers > len(targets) && len(targets) > 0 {
		workers = len(targets)
	}
	t0 := time.Now()
	jobs := make(chan string, len(targets))
	for _, tg := range targets {
		jobs <- tg
	}
	close(jobs)

	var mu sync.Mutex
	var results []WorkerResult
	var wg sync.WaitGroup
	wg.Add(workers)
	for wid := 1; wid <= workers; wid++ {
		go func(id int) {
			defer wg.Done()
			for target := range jobs {
				wr := runOneWorker(id, target)
				mu.Lock()
				results = append(results, wr)
				mu.Unlock()
			}
		}(wid)
	}
	wg.Wait()

	sort.Slice(results, func(i, j int) bool {
		return results[i].Target < results[j].Target
	})

	rep := Report{
		Workers:       workers,
		TotalTargets:  len(targets),
		OverallStatus: kernel.StatusChecked,
		ElapsedMs:     float64(time.Since(t0).Microseconds()) / 1000.0,
		Results:       results,
	}
	if len(results) > 0 {
		rep.OverallStatus = results[0].Status
	}
	for _, r := range results {
		rep.OverallStatus = rep.OverallStatus.Combine(r.Status)
		if r.Status == kernel.StatusRefuted {
			rep.StillRefuted++
		} else {
			rep.VerifiedClean++
			if r.Repaired {
				rep.AutoRepaired++
			}
		}
	}
	return rep
}

func runOneWorker(wid int, target string) WorkerResult {
	t0 := time.Now()
	tmpDir, err := os.MkdirTemp("", fmt.Sprintf("noether-swarm-w%d-*", wid))
	if err != nil {
		return WorkerResult{WorkerID: wid, Target: target, Status: kernel.StatusUnknown, Error: err.Error()}
	}
	defer os.RemoveAll(tmpDir)

	src, err := os.ReadFile(target)
	if err != nil {
		return WorkerResult{WorkerID: wid, Target: target, Status: kernel.StatusRefuted, Error: err.Error()}
	}
	iso := filepath.Join(tmpDir, filepath.Base(target))
	if err := os.WriteFile(iso, src, 0o600); err != nil {
		return WorkerResult{WorkerID: wid, Target: target, Status: kernel.StatusRefuted, Error: err.Error()}
	}

	// Escape attempts are refused before ANY host-side load (cells.Analyze follows imports).
	if _, esc := repair.ScreenClosure(target, string(src)); len(esc) > 0 {
		return WorkerResult{WorkerID: wid, Target: target, Mode: "repair", Status: kernel.StatusRefuted, RefutedCells: len(esc), Error: "sandbox escape attempt refused: " + esc[0].String()}
	}
	cm, err := cells.Analyze(iso)
	if err != nil {
		return WorkerResult{WorkerID: wid, Target: target, Mode: "cells", Status: kernel.StatusRefuted, Error: err.Error()}
	}
	if cm.RefutedCells == 0 {
		return WorkerResult{
			WorkerID:  wid,
			Target:    target,
			Mode:      "cells",
			Status:    cm.OverallStatus,
			ElapsedMs: float64(time.Since(t0).Microseconds()) / 1000.0,
		}
	}

	rr, err := repair.Attempt(iso)
	if err != nil {
		return WorkerResult{WorkerID: wid, Target: target, Mode: "repair", Status: kernel.StatusRefuted, RefutedCells: cm.RefutedCells, Error: err.Error()}
	}
	return WorkerResult{
		WorkerID:     wid,
		Target:       target,
		Mode:         "repair",
		Status:       rr.AfterStatus,
		RefutedCells: rr.AfterRefuted,
		Repaired:     rr.Repaired,
		Strategy:     rr.Strategy,
		ElapsedMs:    float64(time.Since(t0).Microseconds()) / 1000.0,
	}
}
