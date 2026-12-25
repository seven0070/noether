package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"time"

	"noether/internal/drat"
	"noether/internal/oracle"
	"noether/internal/sat"
)

// DefaultTier0Budget is the default fast pure-Go budget before escalating to Tier 1 portfolio.
const DefaultTier0Budget = 500 * time.Millisecond

// StuckTask records a single task that remained BOUNDED/UNKNOWN after Tier 1
// or failed to lift, ready for handoff to a frontier AI agent via MCP (Tier 2).
type StuckTask struct {
	Name              string   `json:"name"`
	Kind              string   `json:"kind"` // "rado" | "graph_ramsey" | "vdw" | "sos_synth" | "algebra" | "lift"
	Status            string   `json:"status"`
	BestLowerBound    int      `json:"best_lower_bound,omitempty"`
	Detail            string   `json:"detail"`
	SuggestedMCPCalls []string `json:"suggested_mcp_calls"`
}

// TruthSinkSummary captures compact counts from BuildTruthSink for Tier 2 packets.
type TruthSinkSummary struct {
	ProvedFinite   int `json:"proved_finite"`
	ProvedInfinite int `json:"proved_infinite"`
	Refuted        int `json:"refuted"`
	Bounded        int `json:"bounded"`
	TotalEntries   int `json:"total_entries"`
}

// EscalationPacket is emitted to <outDir>/escalation_packet.json whenever any
// task hits a Tier 1 wall (BOUNDED/UNKNOWN or failed lift). External frontier
// AI agents connected via `noether mcp serve` read `noether://escalation-packet`.
type EscalationPacket struct {
	Schema             string           `json:"schema"`
	CampaignName       string           `json:"campaign_name"`
	GeneratedAt        string           `json:"generated_at"`
	HighestTierReached int              `json:"highest_tier_reached"`
	StuckTasks         []StuckTask      `json:"stuck_tasks"`
	TruthSinkSummary   TruthSinkSummary `json:"truth_sink_summary"`
	FailureMemoryCount int              `json:"failure_memory_count"`
	RecentRefutations  []Counterexample `json:"recent_refutations,omitempty"`
	MCPInstructions    string           `json:"mcp_instructions"`
}

// RawSATOutcome holds the TCB-verified result of solving any CNF instance.
type RawSATOutcome struct {
	Status       string // "SAT" | "UNSAT" | "UNKNOWN"
	Tier         int    // 0 = pure-Go builtin, 1 = concurrent portfolio/external
	Model        []bool
	CNFBytes     []byte
	DRATBytes    []byte
	SolverName   string
	VerifiedTCB  bool
	CrossCheckOK bool
	SymBroken    bool
	ElapsedMs    int64
}

// SolveCNFWithEscalation runs the adaptive Tier 0 -> Tier 1 escalation loop on
// an arbitrary sat.CNF instance and verifies every SAT model and UNSAT DRAT proof
// through Noether's frozen TCB (internal/drat + optional drat-trim cross-check).
func SolveCNFWithEscalation(
	ctx context.Context,
	cnf sat.CNF,
	adaptive bool,
	tier0Budget time.Duration,
	backendName, binPath string,
	portfolioBackends []string,
	timeout time.Duration,
	crossCheck bool,
) (*RawSATOutcome, error) {
	t0 := time.Now()
	var clauses32 [][]int32
	var cnfBytes []byte
	ensureCNF := func() {
		if cnfBytes != nil {
			return
		}
		clauses32 = make([][]int32, len(cnf.Clauses))
		for i, cl := range cnf.Clauses {
			clauses32[i] = []int32(cl)
		}
		cnfBytes = []byte(drat.FormatDIMACS(cnf.NumVars, clauses32))
	}

	runBuiltin := func(budget time.Duration, tier int, label string) (*RawSATOutcome, error) {
		runCtx, cancel := context.WithTimeout(ctx, budget)
		defer cancel()
		res := sat.SolveWithOptions(cnf, nil, sat.SolveOptions{
			Mode:     "v3",
			EmitDRAT: true,
			Restart:  "glucose",
			Ctx:      runCtx,
		})
		out := &RawSATOutcome{
			Status:     res.Status,
			Tier:       tier,
			SolverName: label,
			ElapsedMs:  time.Since(t0).Milliseconds(),
		}
		switch res.Status {
		case "SAT":
			ensureCNF()
			out.CNFBytes = cnfBytes
			if err := drat.VerifyModel(cnf.NumVars, clauses32, res.Model); err != nil {
				return nil, fmt.Errorf("TCB rejected builtin SAT model: %w", err)
			}
			out.Model = res.Model
			out.VerifiedTCB = true
		case "UNSAT":
			ensureCNF()
			out.CNFBytes = cnfBytes
			dratStr := drat.FormatDRAT(res.DRATTrace)
			out.DRATBytes = []byte(dratStr)
			dopts := drat.Options{}
			if dl, ok := ctx.Deadline(); ok {
				dopts.Deadline = dl
			}
			vres, err := drat.Verify(cnf.NumVars, clauses32, res.DRATTrace, dopts)
			if err != nil || !vres.Valid {
				return nil, fmt.Errorf("TCB rejected builtin DRAT proof: %v", err)
			}
			out.VerifiedTCB = true
		}
		return out, nil
	}

	// Tier 0: Fast pure-Go local solve (zero external process spawn, zero API cost).
	if adaptive || backendName == "adaptive" {
		if tier0Budget <= 0 {
			tier0Budget = DefaultTier0Budget
		}
		if tier0Budget > timeout {
			tier0Budget = timeout
		}
		out0, err := runBuiltin(tier0Budget, 0, "tier0:builtin")
		if err != nil {
			return nil, err
		}
		if out0.Status == "SAT" || out0.Status == "UNSAT" {
			return out0, nil
		}
		if ctx.Err() != nil {
			return out0, nil
		}
		// Escalate to Tier 1 concurrent portfolio (kissat + cadical + builtin).
		if len(portfolioBackends) == 0 {
			portfolioBackends = []string{"kissat", "cadical", "builtin"}
		}
		ensureCNF()
		pout, perr := runPortfolioCNF(ctx, cnfBytes, portfolioBackends, timeout, crossCheck, t0)
		if perr != nil {
			return nil, perr
		}
		pout.Tier = 1
		if !strings.HasPrefix(pout.SolverName, "tier1:") {
			pout.SolverName = "tier1:" + pout.SolverName
		}
		return pout, nil
	}

	// Explicit portfolio backend.
	if backendName == "portfolio" {
		if len(portfolioBackends) == 0 {
			portfolioBackends = []string{"kissat", "cadical", "builtin"}
		}
		ensureCNF()
		return runPortfolioCNF(ctx, cnfBytes, portfolioBackends, timeout, crossCheck, t0)
	}

	// Explicit external backend.
	if binPath != "" {
		ensureCNF()
		tmpDir, err := os.MkdirTemp("", "noether-vade-sat-*")
		if err != nil {
			return nil, err
		}
		defer os.RemoveAll(tmpDir)
		cnfPath := filepath.Join(tmpDir, "inst.cnf")
		if err := os.WriteFile(cnfPath, cnfBytes, 0o644); err != nil {
			return nil, err
		}
		res, err := oracle.RunExternalSAT(ctx, binPath, backendName, cnfPath, oracle.SATOptions{
			Timeout:    timeout,
			CrossCheck: crossCheck,
			WorkDir:    tmpDir,
		})
		if err != nil {
			if errors.Is(err, context.DeadlineExceeded) || errors.Is(err, context.Canceled) ||
				strings.Contains(err.Error(), "timed out after") ||
				strings.Contains(err.Error(), "context deadline exceeded") ||
				strings.Contains(err.Error(), "killed") {
				return &RawSATOutcome{Status: "UNKNOWN", Tier: 1, CNFBytes: cnfBytes, SolverName: backendName, ElapsedMs: time.Since(t0).Milliseconds()}, nil
			}
			return nil, err
		}
		out := &RawSATOutcome{
			Status:       res.Status,
			Tier:         1,
			CNFBytes:     cnfBytes,
			SolverName:   res.Backend,
			VerifiedTCB:  res.VerifiedByTCB,
			CrossCheckOK: res.CrossCheckOK,
			ElapsedMs:    time.Since(t0).Milliseconds(),
		}
		if res.Status == "SAT" {
			if err := VerifyModelTCB(cnfBytes, res.Model); err != nil {
				return nil, fmt.Errorf("TCB rejected SAT model: %w", err)
			}
			out.Model = res.Model
			out.VerifiedTCB = true
		} else if res.Status == "UNSAT" && res.DRATPath != "" {
			b, err := os.ReadFile(res.DRATPath)
			if err != nil {
				return nil, err
			}
			out.DRATBytes = b
		}
		return out, nil
	}

	// Explicit pure-Go builtin.
	return runBuiltin(timeout, 0, "noether-cdcl-v3")
}

// RaceGovernor caps concurrent dual-branch solver races so SymRace never
// starves CPU cores or causes thrashing under broader workloads.
type RaceGovernor struct {
	sem chan struct{}
}

// NewRaceGovernor creates a non-blocking slot governor with maxSlots (>= 1).
func NewRaceGovernor(maxSlots int) *RaceGovernor {
	if maxSlots < 1 {
		maxSlots = 1
	}
	return &RaceGovernor{sem: make(chan struct{}, maxSlots)}
}

// TryAcquire claims a concurrent race slot without blocking.
func (g *RaceGovernor) TryAcquire() bool {
	if g == nil {
		return false
	}
	select {
	case g.sem <- struct{}{}:
		return true
	default:
		return false
	}
}

// Release frees a previously acquired slot; extra calls are safe no-ops.
func (g *RaceGovernor) Release() {
	if g == nil {
		return
	}
	select {
	case <-g.sem:
	default:
	}
}

// Cap returns the configured maximum number of concurrent race slots.
func (g *RaceGovernor) Cap() int {
	if g == nil {
		return 0
	}
	return cap(g.sem)
}

// InUse returns the current number of active race slots.
func (g *RaceGovernor) InUse() int {
	if g == nil {
		return 0
	}
	return len(g.sem)
}

var (
	defaultRaceGovMu sync.RWMutex
	defaultRaceGov   = NewRaceGovernor(max(2, runtime.GOMAXPROCS(0)))
)

func getDefaultRaceGov() *RaceGovernor {
	defaultRaceGovMu.RLock()
	defer defaultRaceGovMu.RUnlock()
	return defaultRaceGov
}

// SetRaceGovernorSlots replaces the default race governor capacity and returns
// the previous capacity (primarily for deterministic testing and tuning).
func SetRaceGovernorSlots(n int) int {
	defaultRaceGovMu.Lock()
	defer defaultRaceGovMu.Unlock()
	prev := defaultRaceGov.Cap()
	defaultRaceGov = NewRaceGovernor(n)
	return prev
}

// SolveRawVsSymBreak solves a SAT instance either with rawCNF, symCNF, or by
// racing both concurrently when symRace && hasSym and the CPU-budget governor
// has a free slot, canceling the slower branch on the first TCB-verified SAT/UNSAT result.
func SolveRawVsSymBreak(
	ctx context.Context,
	rawCNF, symCNF sat.CNF,
	hasSym, symRace, symBreak bool,
	adaptive bool,
	tier0Budget time.Duration,
	backendName, binPath string,
	portfolioBackends []string,
	timeout time.Duration,
	crossCheck bool,
) (*RawSATOutcome, bool, error) {
	if !hasSym {
		out, err := SolveCNFWithEscalation(ctx, rawCNF, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		if out != nil {
			out.SymBroken = false
		}
		return out, false, err
	}
	if !symRace {
		cnf := rawCNF
		if symBreak {
			cnf = symCNF
		}
		out, err := SolveCNFWithEscalation(ctx, cnf, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		if out != nil {
			out.SymBroken = symBreak
		}
		return out, symBreak, err
	}

	gov := getDefaultRaceGov()
	if !gov.TryAcquire() {
		// CPU-budget governor is saturated: run primary branch only without thrashing.
		cnf := rawCNF
		if symBreak {
			cnf = symCNF
		}
		out, err := SolveCNFWithEscalation(ctx, cnf, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		if out != nil {
			out.SymBroken = symBreak
		}
		return out, symBreak, err
	}
	defer gov.Release()

	raceCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	type raceRes struct {
		out *RawSATOutcome
		sym bool
		err error
	}
	ch := make(chan raceRes, 2)
	var wg sync.WaitGroup
	wg.Add(2)

	go func() {
		defer wg.Done()
		out, err := SolveCNFWithEscalation(raceCtx, rawCNF, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		ch <- raceRes{out: out, sym: false, err: err}
	}()
	go func() {
		defer wg.Done()
		out, err := SolveCNFWithEscalation(raceCtx, symCNF, adaptive, tier0Budget, backendName, binPath, portfolioBackends, timeout, crossCheck)
		ch <- raceRes{out: out, sym: true, err: err}
	}()

	var rawRes, symRes *raceRes
	var firstErr error
	for i := 0; i < 2; i++ {
		r := <-ch
		if r.err == nil && r.out != nil && r.out.VerifiedTCB && (r.out.Status == "SAT" || r.out.Status == "UNSAT") {
			cancel()
			wg.Wait()
			r.out.SymBroken = r.sym
			return r.out, r.sym, nil
		}
		if r.err != nil && firstErr == nil {
			firstErr = r.err
		}
		rc := r
		if r.sym {
			symRes = &rc
		} else {
			rawRes = &rc
		}
	}
	wg.Wait()

	if rawRes != nil && rawRes.err == nil && rawRes.out != nil {
		rawRes.out.SymBroken = false
		return rawRes.out, false, nil
	}
	if firstErr != nil {
		return nil, false, firstErr
	}
	if symRes != nil && symRes.err == nil && symRes.out != nil {
		symRes.out.SymBroken = true
		return symRes.out, true, nil
	}
	return &RawSATOutcome{Status: "UNKNOWN", SolverName: backendName}, false, nil
}

func runPortfolioCNF(ctx context.Context, cnfBytes []byte, portfolioBackends []string, timeout time.Duration, crossCheck bool, t0 time.Time) (*RawSATOutcome, error) {
	tmpDir, err := os.MkdirTemp("", "noether-vade-portfolio-*")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmpDir)
	cnfPath := filepath.Join(tmpDir, "inst.cnf")
	if err := os.WriteFile(cnfPath, cnfBytes, 0o644); err != nil {
		return nil, err
	}
	pres, err := oracle.RunSATPortfolio(ctx, cnfPath, portfolioBackends, oracle.SATOptions{
		Timeout:    timeout,
		CrossCheck: crossCheck,
		WorkDir:    tmpDir,
	})
	if err != nil || pres == nil || pres.Winner == nil {
		return &RawSATOutcome{Status: "UNKNOWN", Tier: 1, CNFBytes: cnfBytes, SolverName: "portfolio", ElapsedMs: time.Since(t0).Milliseconds()}, nil
	}
	res := pres.Winner
	out := &RawSATOutcome{
		Status:       res.Status,
		Tier:         1,
		CNFBytes:     cnfBytes,
		SolverName:   "portfolio:" + res.Backend,
		VerifiedTCB:  res.VerifiedByTCB,
		CrossCheckOK: res.CrossCheckOK,
		ElapsedMs:    time.Since(t0).Milliseconds(),
	}
	if res.Status == "SAT" {
		if err := VerifyModelTCB(cnfBytes, res.Model); err != nil {
			return nil, fmt.Errorf("TCB rejected portfolio SAT model: %w", err)
		}
		out.Model = res.Model
		out.VerifiedTCB = true
	} else if res.Status == "UNSAT" && res.DRATPath != "" {
		b, err := os.ReadFile(res.DRATPath)
		if err != nil {
			return nil, err
		}
		out.DRATBytes = b
	}
	return out, nil
}

// WriteEscalationPacket builds and persists <outDir>/escalation_packet.json
// when Tier 1 hits one or more BOUNDED/UNKNOWN/lift walls.
func WriteEscalationPacket(campaignName, outDir string, stuck []StuckTask, mem *FailureMemory) (string, error) {
	if len(stuck) == 0 {
		return "", nil
	}
	var sinkSum TruthSinkSummary
	if sink, err := BuildTruthSink(outDir, 32); err == nil && sink != nil {
		finiteCount := 0
		for _, m := range sink.ProvedExact {
			finiteCount += len(m)
		}
		sinkSum = TruthSinkSummary{
			ProvedFinite:   finiteCount,
			ProvedInfinite: len(sink.ProvedInfinite),
			Refuted:        len(sink.RefutedCounterexamples),
			Bounded:        len(stuck),
			TotalEntries:   sink.LedgerEntries,
		}
	}
	var memCount int
	var recent []Counterexample
	if mem != nil {
		list := mem.All()
		memCount = len(list)
		if len(list) > 10 {
			recent = append([]Counterexample(nil), list[len(list)-10:]...)
		} else {
			recent = append([]Counterexample(nil), list...)
		}
	}

	pkt := EscalationPacket{
		Schema:             "noether-escalation/v1",
		CampaignName:       campaignName,
		GeneratedAt:        time.Now().UTC().Format(time.RFC3339),
		HighestTierReached: 2,
		StuckTasks:         stuck,
		TruthSinkSummary:   sinkSum,
		FailureMemoryCount: memCount,
		RecentRefutations:  recent,
		MCPInstructions:    "Connect an external frontier AI agent to `noether mcp serve`, read resource `noether://escalation-packet` and `noether://truth-sink`, propose tighter bounds, lemmas, or counterexamples, and submit every candidate through Noether's TCB tools (no untrusted claim enters ledger.jsonl).",
	}
	data, err := json.MarshalIndent(pkt, "", "  ")
	if err != nil {
		return "", fmt.Errorf("vade escalate: marshal packet: %w", err)
	}
	pktPath := filepath.Join(outDir, "escalation_packet.json")
	if err := os.WriteFile(pktPath, append(data, '\n'), 0o644); err != nil {
		return "", fmt.Errorf("vade escalate: write %q: %w", pktPath, err)
	}
	return pktPath, nil
}
