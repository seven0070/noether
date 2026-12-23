package swarm

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"sort"
	"sync"
	"sync/atomic"
	"time"

	"noether/internal/kernel"
	"noether/internal/repair"
	"noether/internal/sandbox"
)

// FindNoetherBin locates bin/noether: $NOETHER_BIN, else walks up from the cwd.
func FindNoetherBin() (string, error) {
	if p := os.Getenv("NOETHER_BIN"); p != "" {
		if fileExec(p) {
			return filepath.Abs(p)
		}
		return "", errors.New("NOETHER_BIN not executable: " + p)
	}
	dir, err := os.Getwd()
	if err != nil {
		return "", err
	}
	for {
		cand := filepath.Join(dir, "bin", "noether")
		if fileExec(cand) {
			return cand, nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", errors.New("bin/noether not found")
		}
		dir = parent
	}
}

// Options configures RunSandboxed.
type Options struct {
	Workers    int           // N work-stealing workers (default 4, capped at len(targets))
	NoetherBin string        // default FindNoetherBin()
	Args       []string      // noether args before the file; default ["check","--json"]
	ForceMode  IsolationMode // override detection (tests)
	MemBytes   int64
	CPUSeconds int64
	Timeout    time.Duration
	// AutoRepair: after a refuted sandboxed check, try repair.Attempt (itself in a private
	// temp dir) and RE-VERIFY the patched source with bin/noether in a fresh sandbox.
	AutoRepair bool
	// Policy is the sandbox policy every worker runs under. nil means sandbox.StrictPolicy(). A policy
	// weaker than strict is refused as a whole; a host whose isolation mode (or ForceMode) is weaker
	// than bwrap with filesystem+network+pid isolation is refused too: nothing runs, there is no
	// tempdir / user-namespace fallback.
	Policy *sandbox.Policy
}

// TargetResult is the sandboxed, per-worker outcome for one target.
type TargetResult struct {
	WorkerID       int           `json:"worker_id"`
	Target         string        `json:"target"`
	Passed         bool          `json:"passed"`
	PolicyDenied   bool          `json:"policy_denied,omitempty"` // refused by the sandbox policy; nothing ran
	Status         kernel.Status `json:"status"`
	ExitCode       int           `json:"exit_code"`
	DurationMS     float64       `json:"duration_ms"`
	IsolationMode  IsolationMode `json:"isolation_mode"`
	SandboxDir     string        `json:"sandbox_dir"`
	SandboxCleaned bool          `json:"sandbox_cleaned"`
	ErrorCodes     []string      `json:"error_codes,omitempty"`
	Repaired       bool          `json:"repaired,omitempty"`
	Strategy       string        `json:"strategy,omitempty"`
	PatchedSource  string        `json:"-"`
	Error          string        `json:"error,omitempty"`
}

// SandboxReport summarizes a RunSandboxed swarm.
type SandboxReport struct {
	IsolationMode IsolationMode         `json:"isolation_mode"`
	Workers       int                   `json:"workers"`
	TotalTargets  int                   `json:"total_targets"`
	Passed        int                   `json:"passed"`
	Refuted       int                   `json:"refuted"` // targets that did not pass (includes policy-denied ones: fail closed)
	PolicyDenied  int                   `json:"policy_denied,omitempty"`
	Policy        *sandbox.PolicyRecord `json:"sandbox_policy,omitempty"` // set only when the policy admitted the run
	AllCleaned    bool                  `json:"all_sandboxes_cleaned"`
	DurationMS    float64               `json:"duration_ms"`
	JobsPerWorker map[int]int           `json:"jobs_per_worker"`
	Results       []TargetResult        `json:"results"` // sorted by Target
}

// RunSandboxed runs bin/noether (check --json by default) on every target. Each target
// executes in its OWN disposable sandbox (separate namespaces, private workdir holding a
// copy of the file, no network, prlimit caps). Workers pull from one shared atomic job
// index (work stealing); there is no other shared mutable state besides the
// mutex-guarded result slice.
func RunSandboxed(targets []string, opts Options) SandboxReport {
	t0 := time.Now()
	mode := opts.ForceMode
	if mode == "" {
		mode = DetectIsolationMode()
	}
	rep := SandboxReport{IsolationMode: mode, TotalTargets: len(targets), AllCleaned: true, JobsPerWorker: map[int]int{}}
	pol := sandbox.StrictPolicy()
	if opts.Policy != nil {
		pol = *opts.Policy
	}
	if perr := pol.Admit(mode); perr != nil {
		// fail closed: no worker is started, no file is read, nothing is executed.
		for _, t := range targets {
			rep.Results = append(rep.Results, TargetResult{Target: t, Status: kernel.StatusUnknown, ExitCode: -1, IsolationMode: mode,
				SandboxCleaned: true, PolicyDenied: true, Error: perr.Error()})
		}
		sort.Slice(rep.Results, func(i, j int) bool { return rep.Results[i].Target < rep.Results[j].Target })
		rep.Refuted, rep.PolicyDenied = len(targets), len(targets)
		rep.DurationMS = float64(time.Since(t0).Microseconds()) / 1000.0
		return rep
	}
	pr := pol.Record(mode)
	rep.Policy = &pr
	workers := opts.Workers
	if workers <= 0 {
		workers = 4
	}
	if workers > len(targets) {
		workers = len(targets)
	}
	rep.Workers = workers
	bin := opts.NoetherBin
	if bin == "" {
		b, err := FindNoetherBin()
		if err != nil {
			for _, t := range targets {
				rep.Results = append(rep.Results, TargetResult{Target: t, Status: kernel.StatusUnknown, ExitCode: -1, IsolationMode: mode, Error: err.Error()})
			}
			rep.Refuted = len(targets)
			return rep
		}
		bin = b
	}
	args := opts.Args
	if args == nil {
		args = []string{"check", "--json"}
	}
	o := opts
	o.NoetherBin, o.Args, o.ForceMode, o.Policy = bin, args, mode, &pol

	var next int64 = -1
	var mu sync.Mutex
	var wg sync.WaitGroup
	results := make([]TargetResult, 0, len(targets))
	wg.Add(workers)
	for wid := 1; wid <= workers; wid++ {
		go func(id int) {
			defer wg.Done()
			for {
				i := int(atomic.AddInt64(&next, 1))
				if i >= len(targets) {
					return
				}
				tr := runTarget(id, targets[i], o)
				mu.Lock()
				results = append(results, tr)
				rep.JobsPerWorker[id]++
				mu.Unlock()
			}
		}(wid)
	}
	wg.Wait()
	sort.Slice(results, func(i, j int) bool { return results[i].Target < results[j].Target })
	for _, r := range results {
		if r.Passed {
			rep.Passed++
		} else {
			rep.Refuted++
		}
		if !r.SandboxCleaned {
			rep.AllCleaned = false
		}
		if r.PolicyDenied {
			rep.PolicyDenied++
		}
	}
	rep.Results = results
	rep.DurationMS = float64(time.Since(t0).Microseconds()) / 1000.0
	return rep
}

type checkJSON struct {
	Status      string `json:"status"`
	Diagnostics []struct {
		Code string `json:"code"`
	} `json:"diagnostics"`
}

func sandboxCheck(wid int, target string, src []byte, o Options) TargetResult {
	tr := TargetResult{WorkerID: wid, Target: target}
	tmp, err := os.MkdirTemp("", "noether-swarm-src-*")
	if err != nil {
		tr.Status, tr.Error = kernel.StatusUnknown, err.Error()
		return tr
	}
	defer os.RemoveAll(tmp)
	in := filepath.Join(tmp, filepath.Base(target))
	if err := os.WriteFile(in, src, 0o600); err != nil {
		tr.Status, tr.Error = kernel.StatusUnknown, err.Error()
		return tr
	}
	// Run by basename inside the sandbox's private workdir (the file is copied there).
	argv := append([]string{o.NoetherBin}, o.Args...)
	argv = append(argv, filepath.Base(target))
	sr := RunInSandbox(SandboxSpec{Argv: argv, Inputs: []string{in}, ForceMode: o.ForceMode, Policy: o.Policy,
		MemBytes: o.MemBytes, CPUSeconds: o.CPUSeconds, Timeout: o.Timeout})
	tr.ExitCode, tr.DurationMS, tr.IsolationMode = sr.ExitCode, sr.DurationMS, sr.IsolationMode
	tr.SandboxDir, tr.SandboxCleaned, tr.Error = sr.SandboxDir, sr.SandboxCleaned, sr.Error
	tr.PolicyDenied = sr.PolicyDenied
	var cj checkJSON
	parsed := json.Unmarshal([]byte(sr.Stdout), &cj) == nil
	for _, d := range cj.Diagnostics {
		tr.ErrorCodes = append(tr.ErrorCodes, d.Code)
	}
	switch {
	case sr.ExitCode == 0 && parsed && cj.Status == "ok":
		tr.Passed, tr.Status = true, kernel.StatusChecked
	case sr.ExitCode < 0 || sr.TimedOut || sr.PolicyDenied:
		tr.Status = kernel.StatusUnknown
	default:
		tr.Status = kernel.StatusRefuted
	}
	return tr
}

func runTarget(wid int, target string, o Options) TargetResult {
	src, err := os.ReadFile(target)
	if err != nil {
		return TargetResult{WorkerID: wid, Target: target, Status: kernel.StatusRefuted, ExitCode: -1, IsolationMode: o.ForceMode, SandboxCleaned: true, Error: err.Error()}
	}
	tr := sandboxCheck(wid, target, src, o)
	if tr.Passed || !o.AutoRepair {
		return tr
	}
	rr, err := repair.AttemptWith(target, repair.Options{Policy: o.Policy, SandboxMode: o.ForceMode})
	if err != nil {
		tr.Error = "auto-repair did not run: " + err.Error() // incl. *repair.SealError (fail closed)
		return tr
	}
	if !rr.Repaired || rr.PatchedSource == "" {
		return tr
	}
	t2 := sandboxCheck(wid, target, []byte(rr.PatchedSource), o)
	if t2.Passed {
		t2.Repaired, t2.Strategy, t2.PatchedSource = true, rr.Strategy, rr.PatchedSource
		t2.DurationMS += tr.DurationMS
		t2.SandboxCleaned = t2.SandboxCleaned && tr.SandboxCleaned
		return t2
	}
	return tr
}
