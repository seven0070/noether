package rsi

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"time"

	"noether/internal/repair"
	"noether/internal/sandbox"
	"noether/internal/swarm"
)

// Decisions an RSI iteration can take.
const (
	DecisionPromoted = "PROMOTED"
	DecisionRollback = "ROLLBACK"
	DecisionNoop     = "NOOP"
)

// DefaultLogPath is where iteration records are appended (JSON Lines) when RSIConfig.LogPath is empty.
const DefaultLogPath = ".noether-rsi-log.jsonl"

// Patch is one proposed candidate rewrite of a target file.
type Patch struct {
	Target   string `json:"target"`
	Source   string `json:"-"`
	Strategy string `json:"strategy,omitempty"`
}

// Proposer synthesizes candidate patches for the failing targets. It is only a
// proposal source: nothing it returns is trusted until the independent verifier passes it.
type Proposer func(iteration int, failing []swarm.TargetResult, all []string) ([]Patch, error)

// RSIConfig configures the Verifier-Gated RSI engine.
type RSIConfig struct {
	Targets       []string // .noe files; patched IN PLACE on promotion, restored on rollback
	MaxIterations int      // default 3
	Workers       int      // sandbox swarm width (default 4)
	LogPath       string   // JSONL audit log (default DefaultLogPath)
	NoetherBin    string   // default: bin/noether found from cwd / $NOETHER_BIN
	TCBVerifyBin  string   // default: <dir of NoetherBin>/noether-verify
	TCBGoodCert   string   // optional cert that MUST verify (auto-discovered if empty)
	TCBBadCert    string   // optional cert that MUST be rejected (auto-discovered if empty)
	Proposer      Proposer // default: repair.Attempt (Level-8 auto-repair)
	ForceMode     swarm.IsolationMode
	Timeout       time.Duration // per-target sandbox wall clock
	// ContinueAfterRollback keeps iterating after a rollback (default: stop, since a
	// deterministic proposer would just re-propose the same rejected candidate).
	ContinueAfterRollback bool
}

// RSIMetrics is a measured snapshot of a target suite under the independent verifier.
type RSIMetrics struct {
	TotalTargets    int     `json:"total_targets"`
	PassedTargets   int     `json:"passed_targets"`
	RefutedTargets  int     `json:"refuted_targets"`
	TotalDurationMS float64 `json:"total_duration_ms"`
	TCBVerified     bool    `json:"tcb_verified"`
}

// RSIIteration is one audit record: Baseline -> Diagnose -> Sandbox Repair -> Verify -> Promote|Rollback.
type RSIIteration struct {
	Iteration            int        `json:"iteration"`
	Baseline             RSIMetrics `json:"baseline"`
	Candidate            RSIMetrics `json:"candidate"`
	Decision             string     `json:"decision"`
	Reason               string     `json:"reason"`
	DeltaPassCount       int        `json:"delta_pass_count"`
	DeltaDurationMS      float64    `json:"delta_duration_ms"`
	Timestamp            string     `json:"timestamp"` // RFC3339, UTC
	SoundnessRegressions int        `json:"soundness_regressions"`
	Patched              []Patch    `json:"patched,omitempty"`
	Diagnosed            []string   `json:"diagnosed,omitempty"`
	RestoredBaseline     bool       `json:"restored_baseline,omitempty"`
	IsolationMode        string     `json:"isolation_mode,omitempty"`
	TCBSHA256            string     `json:"tcb_sha256,omitempty"`
}

// RSIResult is the full run.
type RSIResult struct {
	Iterations []RSIIteration `json:"iterations"`
	Promoted   int            `json:"promoted"`
	RolledBack int            `json:"rolled_back"`
	Final      RSIMetrics     `json:"final"`
	LogPath    string         `json:"log_path"`
}

func fileSHA(p string) (string, error) {
	b, err := os.ReadFile(p)
	if err != nil {
		return "", err
	}
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:]), nil
}

// DefaultProposer uses the Level-8 repair engine. Every candidate it executes runs inside the
// sealed bwrap sandbox (repair fails closed with *repair.SealError otherwise), so RSI inherits the seal.
func DefaultProposer(_ int, failing []swarm.TargetResult, _ []string) ([]Patch, error) {
	var out []Patch
	for _, f := range failing {
		rr, err := repair.Attempt(f.Target)
		var se *repair.SealError
		if errors.As(err, &se) {
			// Fail closed and say so: RSI inherits repair's seal; with no bwrap sandbox it proposes nothing.
			return nil, err
		}
		if err != nil || !rr.Repaired || rr.PatchedSource == "" {
			continue
		}
		out = append(out, Patch{Target: f.Target, Source: rr.PatchedSource, Strategy: rr.Strategy})
	}
	return out, nil
}

type tcbProbe struct {
	bin, good, bad string
	sha            string
}

func newTCBProbe(cfg RSIConfig, noetherBin string) (*tcbProbe, error) {
	root := filepath.Dir(filepath.Dir(noetherBin))
	p := &tcbProbe{bin: cfg.TCBVerifyBin, good: cfg.TCBGoodCert, bad: cfg.TCBBadCert}
	if p.bin == "" {
		p.bin = filepath.Join(filepath.Dir(noetherBin), "noether-verify")
	}
	if p.bad == "" {
		if c := filepath.Join(root, "testdata", "fail", "05_tampered_rup_cert.json"); fileExists(c) {
			p.bad = c
		}
	}
	if p.good == "" {
		ms, _ := filepath.Glob(filepath.Join(root, "discoveries", "proofs", "track_b", "*.cert.json"))
		sort.Strings(ms)
		for _, m := range ms {
			if st, err := os.Stat(m); err == nil && st.Size() < 1<<20 {
				p.good = m
				break
			}
		}
	}
	sha, err := fileSHA(p.bin)
	if err != nil {
		return nil, fmt.Errorf("TCB binary unreadable: %w", err)
	}
	p.sha = sha
	return p, nil
}

func fileExists(p string) bool { _, err := os.Stat(p); return err == nil }

// check re-hashes the TCB, then RUNS it (sandboxed): a known-good cert must verify and a
// tampered cert must be rejected. Any failure means the TCB cannot vouch for the candidate.
func (p *tcbProbe) check(mode swarm.IsolationMode) (bool, string) {
	now, err := fileSHA(p.bin)
	if err != nil || now != p.sha {
		return false, "TCB binary hash changed or unreadable"
	}
	run := func(cert string) swarm.SandboxResult {
		pol := sandbox.StrictPolicy() // the TCB probe is held to the same strict policy as the swarm
		return swarm.RunInSandbox(swarm.SandboxSpec{ForceMode: mode, Policy: &pol, Inputs: []string{cert}, Timeout: 60 * time.Second,
			Argv: []string{p.bin, "--cert", filepath.Base(cert), "--json"}})
	}
	if p.bad != "" {
		if r := run(p.bad); r.ExitCode == 0 {
			return false, "TCB accepted a tampered certificate"
		}
	}
	if p.good != "" {
		if r := run(p.good); r.ExitCode != 0 {
			return false, "TCB rejected a known-good certificate"
		}
	}
	return true, ""
}

func toMetrics(r swarm.SandboxReport, tcb bool) RSIMetrics {
	return RSIMetrics{TotalTargets: r.TotalTargets, PassedTargets: r.Passed, RefutedTargets: r.Refuted, TotalDurationMS: r.DurationMS, TCBVerified: tcb}
}

func appendLog(path string, it RSIIteration) error {
	b, err := json.Marshal(it)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(path, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	defer f.Close()
	if _, err := f.Write(append(b, '\n')); err != nil {
		return err
	}
	return f.Sync()
}

func writeAtomic(path string, data []byte, mode os.FileMode) error {
	tmp := path + ".noether-rsi.tmp"
	if err := os.WriteFile(tmp, data, mode); err != nil {
		return err
	}
	return os.Rename(tmp, path)
}

// RunEngine executes the multi-iteration Verifier-Gated RSI loop.
//
// Invariants: (1) the TCB (bin/noether-verify) is hash-pinned and exercised (good cert
// accepted, tampered cert rejected) in every iteration; (2) a candidate is promoted only if
// it has ZERO soundness regressions (no previously-passing target now failing) and is
// strictly better (more passes) or equal-passes-and-faster; (3) anything else restores the
// exact baseline bytes (verified) and logs ROLLBACK; (4) every iteration is appended to the JSONL log.
func RunEngine(cfg RSIConfig) (RSIResult, error) {
	res := RSIResult{}
	if len(cfg.Targets) == 0 {
		return res, errors.New("no targets")
	}
	if cfg.MaxIterations <= 0 {
		cfg.MaxIterations = 3
	}
	if cfg.LogPath == "" {
		cfg.LogPath = DefaultLogPath
	}
	res.LogPath = cfg.LogPath
	bin := cfg.NoetherBin
	if bin == "" {
		b, err := swarm.FindNoetherBin()
		if err != nil {
			return res, err
		}
		bin = b
	}
	if abs, err := filepath.Abs(bin); err == nil {
		bin = abs
	}
	proposer := cfg.Proposer
	if proposer == nil {
		proposer = DefaultProposer
	}
	probe, err := newTCBProbe(cfg, bin)
	if err != nil {
		return res, err
	}
	sopts := swarm.Options{Workers: cfg.Workers, NoetherBin: bin, ForceMode: cfg.ForceMode, Timeout: cfg.Timeout}

	tcbWhyLast := ""
	for iter := 1; iter <= cfg.MaxIterations; iter++ {
		it := RSIIteration{Iteration: iter, Timestamp: time.Now().UTC().Format(time.RFC3339Nano), TCBSHA256: probe.sha}
		finish := func() error {
			res.Iterations = append(res.Iterations, it)
			switch it.Decision {
			case DecisionPromoted:
				res.Promoted++
			case DecisionRollback:
				res.RolledBack++
			}
			return appendLog(cfg.LogPath, it)
		}

		// 1. Baseline (independent, sandboxed bin/noether) + snapshot for rollback.
		base := swarm.RunSandboxed(cfg.Targets, sopts)
		it.IsolationMode = string(base.IsolationMode)
		if base.PolicyDenied > 0 {
			// the strict sandbox policy refused this host/mode: nothing ran, so there is no baseline to
			// repair against. Fail closed (never "all targets verified").
			it.Baseline = toMetrics(base, false)
			it.Decision, it.Reason, it.Candidate = DecisionNoop, "sandbox policy refused: "+base.Results[0].Error, it.Baseline
			res.Final = it.Baseline
			if err := finish(); err != nil {
				return res, err
			}
			return res, fmt.Errorf("sandbox policy refused the swarm: %s", base.Results[0].Error)
		}
		tcbOK, tcbWhy := probe.check(base.IsolationMode)
		it.Baseline = toMetrics(base, tcbOK)
		res.Final = it.Baseline
		snapshot := map[string][]byte{}
		modes := map[string]os.FileMode{}
		for _, t := range cfg.Targets {
			b, err := os.ReadFile(t)
			if err != nil {
				return res, err
			}
			st, _ := os.Stat(t)
			snapshot[t], modes[t] = b, st.Mode().Perm()
		}
		basePass := map[string]bool{}
		var failing []swarm.TargetResult
		for _, r := range base.Results {
			basePass[r.Target] = r.Passed
			if !r.Passed {
				failing = append(failing, r)
				it.Diagnosed = append(it.Diagnosed, fmt.Sprintf("%s %v", r.Target, r.ErrorCodes))
			}
		}
		if !tcbOK {
			it.Decision, it.Reason = DecisionNoop, "TCB self-check failed before repair: "+tcbWhy
			it.Candidate = it.Baseline
			if err := finish(); err != nil {
				return res, err
			}
			return res, fmt.Errorf("TCB self-check failed: %s", tcbWhy)
		}

		// 2. Diagnose.
		if len(failing) == 0 {
			it.Decision, it.Reason, it.Candidate = DecisionNoop, "all targets already verified; nothing to repair", it.Baseline
			if err := finish(); err != nil {
				return res, err
			}
			break
		}

		// 3. Propose (sandboxed repair synthesis).
		patches, perr := proposer(iter, failing, cfg.Targets)
		valid := patches[:0:0]
		for _, p := range patches {
			if _, ok := snapshot[p.Target]; ok && p.Source != string(snapshot[p.Target]) {
				valid = append(valid, p)
			}
		}
		if perr != nil || len(valid) == 0 {
			why := "no candidate repair synthesized for the diagnosed failures"
			if perr != nil {
				why = "proposer error: " + perr.Error()
			}
			it.Decision, it.Reason, it.Candidate = DecisionNoop, why, it.Baseline
			if err := finish(); err != nil {
				return res, err
			}
			break
		}
		it.Patched = valid

		// 4. Apply candidate to the live targets, then verify INDEPENDENTLY (fresh sandboxes, bin/noether).
		for _, p := range valid {
			if err := writeAtomic(p.Target, []byte(p.Source), modes[p.Target]); err != nil {
				restore(snapshot, modes, valid)
				return res, err
			}
		}
		cand := swarm.RunSandboxed(cfg.Targets, sopts)
		tcbOK2, tcbWhy2 := probe.check(cand.IsolationMode)
		it.Candidate = toMetrics(cand, tcbOK2)
		if !tcbOK2 {
			tcbWhyLast = tcbWhy2
		}
		it.DeltaPassCount = cand.Passed - base.Passed
		it.DeltaDurationMS = cand.DurationMS - base.DurationMS
		for _, r := range cand.Results {
			if basePass[r.Target] && !r.Passed {
				it.SoundnessRegressions++
			}
		}

		patchedAllPass := true
		candPass := map[string]bool{}
		for _, r := range cand.Results {
			candPass[r.Target] = r.Passed
		}
		for _, p := range valid {
			if !candPass[p.Target] {
				patchedAllPass = false
			}
		}
		promote, reason := Gate(it.Baseline, it.Candidate, it.SoundnessRegressions, patchedAllPass)
		it.Reason = reason
		if !tcbOK2 {
			it.Reason = "TCB verification failed: " + tcbWhyLast
		}
		if promote {
			it.Decision = DecisionPromoted
			res.Final = it.Candidate
			if err := finish(); err != nil {
				return res, err
			}
			continue
		}
		// 6. Rollback: restore exact baseline bytes and prove it.
		it.Decision = DecisionRollback
		it.RestoredBaseline = restore(snapshot, modes, valid)
		res.Final = it.Baseline
		if !it.RestoredBaseline {
			it.Reason += "; WARNING: baseline restore verification failed"
		}
		if err := finish(); err != nil {
			return res, err
		}
		if !it.RestoredBaseline {
			return res, errors.New("rollback could not restore baseline")
		}
		if !cfg.ContinueAfterRollback {
			break
		}
	}
	return res, nil
}

// restore writes the baseline bytes back and re-reads them to prove byte equality.
func restore(snapshot map[string][]byte, modes map[string]os.FileMode, patches []Patch) bool {
	ok := true
	for _, p := range patches {
		if err := writeAtomic(p.Target, snapshot[p.Target], modes[p.Target]); err != nil {
			ok = false
			continue
		}
		got, err := os.ReadFile(p.Target)
		if err != nil || string(got) != string(snapshot[p.Target]) {
			ok = false
		}
	}
	return ok
}

// Gate is the pure promotion rule. Promote only if the TCB verified the candidate, there are
// zero soundness regressions, and either strictly more targets pass, or the pass count is equal
// and the suite is strictly faster AND every patched target actually passes (so a different
// failing file can never be promoted on timing noise alone).
func Gate(base, cand RSIMetrics, regressions int, patchedAllPass bool) (bool, string) {
	dp := cand.PassedTargets - base.PassedTargets
	dd := cand.TotalDurationMS - base.TotalDurationMS
	switch {
	case !cand.TCBVerified:
		return false, "TCB verification failed or unavailable for candidate"
	case regressions > 0:
		return false, fmt.Sprintf("%d previously-passing target(s) regressed", regressions)
	case dp > 0:
		return true, fmt.Sprintf("pass count improved by %d with 0 soundness regressions", dp)
	case dp == 0 && dd < 0 && patchedAllPass:
		return true, fmt.Sprintf("equal pass count and faster by %.2fms with 0 soundness regressions", -dd)
	case dp < 0:
		return false, fmt.Sprintf("pass count regressed by %d", -dp)
	default:
		return false, "candidate neither improves pass count nor (verified) speed"
	}
}
