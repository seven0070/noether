package aibridge

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"runtime"
	"sync"
	"time"

	"noether/internal/diag"
)

// Swarm roles. Only the verifier may produce a mathematical verdict.
// The assessor may accept or reject that verdict; it may not change it.
const (
	RolePlanner  = "planner"
	RoleProposer = "proposer"
	RoleVerifier = "verifier"
	RoleRepairer = "repairer"
	RoleAssessor = "assessor"
)

const (
	// DefaultSwarmMaxTurns caps verified turns in one swarm session.
	DefaultSwarmMaxTurns = 32
	// MaxSwarmWorkers caps parallel independent verification.
	MaxSwarmWorkers = 8
)

// SwarmOptions configures a verified multi-role session.
type SwarmOptions struct {
	Verify   VerifyOptions
	MaxTurns int
	Workers  int
	Trace    io.Writer
}

// SwarmMeter is the budget snapshot shown after each verified turn.
type SwarmMeter struct {
	TurnsUsed       int     `json:"turns_used"`
	TurnsLeft       int     `json:"turns_left"`
	WallMS          float64 `json:"wall_ms"`
	Steps           int64   `json:"steps"`
	BudgetExhausted bool    `json:"budget_exhausted"`
}

// Assessment is the assessor's reading of a verifier response.
// ReportedStatus is copied from the verifier and is never upgraded.
type Assessment struct {
	Accepted       bool   `json:"accepted"`
	Reason         string `json:"reason"`
	ReportedStatus string `json:"reported_status"`
	TCBVerified    bool   `json:"tcb_verified"`
	ClaimsProof    bool   `json:"claims_proof"`
}

// SwarmEvent is one audit record. Trace files are JSON Lines of these events.
type SwarmEvent struct {
	Seq       int         `json:"seq"`
	Kind      string      `json:"kind"`
	Role      string      `json:"role"`
	HandoffTo string      `json:"handoff_to,omitempty"`
	RequestID string      `json:"request_id,omitempty"`
	Status    string      `json:"status,omitempty"`
	Detail    string      `json:"detail,omitempty"`
	Meter     *SwarmMeter `json:"meter,omitempty"`
}

// SwarmTurn is one propose-verify-assess cycle.
type SwarmTurn struct {
	Iteration  int        `json:"iteration"`
	Request    Request    `json:"request"`
	Response   Response   `json:"response"`
	Assessment Assessment `json:"assessment"`
	Repaired   bool       `json:"repaired"`
	Meter      SwarmMeter `json:"meter"`
}

// SwarmSession is the recorded result of a verified swarm run.
type SwarmSession struct {
	Mode       string       `json:"mode"`
	Halt       string       `json:"halt"`
	Honest     bool         `json:"honest"`
	Turns      []SwarmTurn  `json:"turns"`
	Events     []SwarmEvent `json:"events"`
	Meter      SwarmMeter   `json:"meter"`
	StartedUTC string       `json:"started_utc"`
}

// Assess reads a verifier response and decides whether the reported status is
// consistent with the trusted verdict. It never changes Response.Status.
func Assess(resp Response) Assessment {
	out := Assessment{
		ReportedStatus: resp.Status,
		TCBVerified:    resp.TCBVerified,
	}
	switch resp.Status {
	case "PROVED", "CERTIFIED", "REFUTED":
		out.ClaimsProof = resp.Status == "PROVED" || resp.Status == "CERTIFIED"
		if !resp.TCBVerified || !resp.CertValid {
			out.Reason = "proof-bearing status requires cert_valid and tcb_verified"
			return out
		}
		out.Accepted = true
		out.Reason = "trusted checker confirmed " + resp.Status
		return out
	case "BOUNDED", "CHECKED", "UNKNOWN":
		out.Accepted = true
		out.Reason = "honest non-proof status " + resp.Status
		return out
	case StatusInvalid:
		out.Accepted = true
		out.Reason = "verifier rejected the request"
		return out
	default:
		out.Reason = "unrecognized status"
		return out
	}
}

func needsRepair(resp Response) bool {
	if resp.Status == StatusInvalid || resp.Status == "UNKNOWN" || resp.Status == "REFUTED" {
		return true
	}
	return len(resp.RepairHints) > 0 || len(resp.Diagnostics) > 0
}

func clampTurns(n int) int {
	if n <= 0 {
		return DefaultSwarmMaxTurns
	}
	if n > DefaultSwarmMaxTurns {
		return DefaultSwarmMaxTurns
	}
	return n
}

func clampWorkers(n int) int {
	if n <= 1 {
		return 1
	}
	max := runtime.GOMAXPROCS(0)
	if max < 1 {
		max = 1
	}
	if max > MaxSwarmWorkers {
		max = MaxSwarmWorkers
	}
	if n > max {
		return max
	}
	return n
}

type swarmRecorder struct {
	session *SwarmSession
	trace   io.Writer
	seq     int
}

func (r *swarmRecorder) emit(ev SwarmEvent) {
	r.seq++
	ev.Seq = r.seq
	r.session.Events = append(r.session.Events, ev)
	if r.trace == nil {
		return
	}
	enc := json.NewEncoder(r.trace)
	_ = enc.Encode(ev)
}

// RunSwarm runs a planner, proposer, verifier, repairer, and assessor over p.
// The only execution tool is VerifyRequest. A model or proposer cannot mark a
// result proved; the assessor copies the verifier status and checks tcb_verified.
func RunSwarm(p Proposer, opts SwarmOptions) (SwarmSession, error) {
	started := time.Now()
	session := SwarmSession{
		Mode:       "swarm",
		Halt:       "complete",
		Honest:     true,
		StartedUTC: started.UTC().Format(time.RFC3339),
	}
	if p == nil {
		session.Halt = "error"
		session.Honest = false
		return session, fmt.Errorf("nil proposer")
	}
	maxTurns := clampTurns(opts.MaxTurns)
	rec := &swarmRecorder{session: &session, trace: opts.Trace}
	rec.emit(SwarmEvent{
		Kind:      "plan",
		Role:      RolePlanner,
		HandoffTo: RoleProposer,
		Detail:    "plan offline or supplied conjecture episodes; verifier is the only verdict source",
	})

	var history []LoopStep
	var steps int64
	for iter := 1; ; iter++ {
		// Ask the proposer before recording a turn. A finished proposer must
		// halt as complete even when the turn budget is exactly used up.
		req, ok, err := p.Next(history)
		if err != nil {
			session.Halt = "error"
			session.Honest = false
			rec.emit(SwarmEvent{Kind: "halt", Role: RoleProposer, Detail: err.Error()})
			return session, err
		}
		if !ok {
			break
		}
		if iter > maxTurns {
			session.Halt = "budget"
			session.Honest = false
			meter := SwarmMeter{
				TurnsUsed:       iter - 1,
				TurnsLeft:       0,
				WallMS:          float64(time.Since(started).Milliseconds()),
				Steps:           steps,
				BudgetExhausted: true,
			}
			session.Meter = meter
			rec.emit(SwarmEvent{
				Kind:   "halt",
				Role:   RoleAssessor,
				Detail: "turn budget exhausted before the proposer finished",
				Meter:  &meter,
			})
			return session, fmt.Errorf("swarm turn budget exhausted")
		}

		rec.emit(SwarmEvent{
			Kind:      "handoff",
			Role:      RolePlanner,
			HandoffTo: RoleProposer,
			Detail:    fmt.Sprintf("turn %d", iter),
		})
		if req.ID == "" {
			req.ID = fmt.Sprintf("step-%d", iter)
		}
		rec.emit(SwarmEvent{
			Kind:      "propose",
			Role:      RoleProposer,
			HandoffTo: RoleVerifier,
			RequestID: req.ID,
			Detail:    req.Mode,
		})

		resp := VerifyRequest(req, opts.Verify)
		steps += resp.Metrics.Steps
		rec.emit(SwarmEvent{
			Kind:      "verify",
			Role:      RoleVerifier,
			RequestID: req.ID,
			Status:    resp.Status,
			Detail:    fmt.Sprintf("tcb_verified=%t cert_valid=%t", resp.TCBVerified, resp.CertValid),
		})

		repaired := false
		if needsRepair(resp) {
			repaired = true
			rec.emit(SwarmEvent{
				Kind:      "handoff",
				Role:      RoleVerifier,
				HandoffTo: RoleRepairer,
				RequestID: req.ID,
				Status:    resp.Status,
				Detail:    "repairer may forward hints; it may not issue a verdict",
			})
			rec.emit(SwarmEvent{
				Kind:      "repair",
				Role:      RoleRepairer,
				HandoffTo: RoleProposer,
				RequestID: req.ID,
				Status:    resp.Status,
				Detail:    repairDetail(resp),
			})
		}

		assessment := Assess(resp)
		rec.emit(SwarmEvent{
			Kind:      "assess",
			Role:      RoleAssessor,
			RequestID: req.ID,
			Status:    assessment.ReportedStatus,
			Detail:    assessment.Reason,
		})
		if !assessment.Accepted || assessment.ReportedStatus != resp.Status {
			session.Honest = false
		}

		meter := SwarmMeter{
			TurnsUsed: iter,
			TurnsLeft: maxTurns - iter,
			WallMS:    float64(time.Since(started).Milliseconds()),
			Steps:     steps,
		}
		rec.emit(SwarmEvent{
			Kind:      "meter",
			Role:      RolePlanner,
			RequestID: req.ID,
			Meter:     &meter,
		})

		turn := SwarmTurn{
			Iteration:  iter,
			Request:    req,
			Response:   resp,
			Assessment: assessment,
			Repaired:   repaired,
			Meter:      meter,
		}
		session.Turns = append(session.Turns, turn)
		session.Meter = meter
		history = append(history, LoopStep{Iteration: iter, Request: req, Response: resp})
	}

	if !session.Honest {
		session.Halt = "rejected"
		rec.emit(SwarmEvent{Kind: "halt", Role: RoleAssessor, Detail: "assessor rejected at least one verdict"})
		return session, fmt.Errorf("swarm assessor rejected a verifier response")
	}
	rec.emit(SwarmEvent{
		Kind:   "halt",
		Role:   RoleAssessor,
		Detail: "session complete; every reported status matched the trusted checker",
		Meter:  &session.Meter,
	})
	return session, nil
}

func repairDetail(resp Response) string {
	if len(resp.RepairHints) > 0 {
		return resp.RepairHints[0]
	}
	if len(resp.Diagnostics) > 0 {
		return resp.Diagnostics[0].Code
	}
	if len(resp.Counterexample) > 0 {
		return "counterexample available for the next proposal"
	}
	return "no repair hint; next proposal must come from the proposer"
}

// ReadNDJSONRequests reads strict NDJSON requests. A malformed line yields a
// non-nil INVALID response at that index. Valid requests are appended to reqs
// in order, so the caller zips invalid with reqs when reassembling output.
func ReadNDJSONRequests(in io.Reader) ([]Request, []*Response, error) {
	if in == nil {
		return nil, nil, fmt.Errorf("nil input")
	}
	br := bufio.NewReaderSize(in, 64*1024)
	var reqs []Request
	var invalid []*Response
	for {
		line, eof, err := readBoundedLine(br, MaxRequestBytes)
		if err != nil {
			if errors.Is(err, errLineTooLong) {
				resp := Response{
					Status: StatusInvalid,
					Diagnostics: []diag.Diagnostic{{
						Code:     "E_INVALID_REQUEST",
						Severity: "error",
						Message:  fmt.Sprintf("request frame exceeds maximum size of %d bytes", MaxRequestBytes),
					}},
				}
				resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
				invalid = append(invalid, &resp)
				if eof {
					return reqs, invalid, nil
				}
				continue
			}
			return nil, nil, err
		}
		trimmed := bytes.TrimSpace(line)
		if len(trimmed) == 0 {
			if eof {
				return reqs, invalid, nil
			}
			continue
		}
		req, derr := DecodeStrictRequest(trimmed)
		if derr != nil {
			resp := Response{
				Status: StatusInvalid,
				Diagnostics: []diag.Diagnostic{{
					Code:     "E_INVALID_REQUEST",
					Severity: "error",
					Message:  derr.Error(),
				}},
			}
			resp.RepairHints = RepairHints(resp.Diagnostics, resp.Status)
			invalid = append(invalid, &resp)
		} else {
			reqs = append(reqs, req)
			invalid = append(invalid, nil)
		}
		if eof {
			return reqs, invalid, nil
		}
	}
}

// VerifyIndependent checks independent requests and returns responses in input
// order. Each request is still verified by VerifyRequest. workers is clamped.
func VerifyIndependent(reqs []Request, opts VerifyOptions, workers int) []Response {
	out := make([]Response, len(reqs))
	if len(reqs) == 0 {
		return out
	}
	workers = clampWorkers(workers)
	if workers == 1 || len(reqs) == 1 {
		for i, req := range reqs {
			out[i] = VerifyRequest(req, opts)
		}
		return out
	}
	jobs := make(chan int)
	var wg sync.WaitGroup
	wg.Add(workers)
	for w := 0; w < workers; w++ {
		go func() {
			defer wg.Done()
			for i := range jobs {
				out[i] = VerifyRequest(reqs[i], opts)
			}
		}()
	}
	for i := range reqs {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	return out
}
