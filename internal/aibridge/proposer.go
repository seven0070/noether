package aibridge

import (
	"fmt"
)

// Proposer generates candidate Noether verification requests iteratively using
// feedback from prior TCB-verified Responses.
type Proposer interface {
	Next(history []LoopStep) (Request, bool, error)
}

// LoopStep records one propose-verify-feedback iteration.
type LoopStep struct {
	Iteration int      `json:"iteration"`
	Request   Request  `json:"request"`
	Response  Response `json:"response"`
}

type offlineEpisodeStep struct {
	id     string
	mode   string
	source string
	strict bool
}

// OfflineProposer is a deterministic, zero-network proposer exercising four
// complete conjecture-verify-repair episodes:
//  1. False linear conjecture -> REFUTED with counterexample -> repaired -> PROVED.
//  2. Dimensional mismatch -> E_DIM_MISMATCH -> repaired with SI units -> PROVED.
//  3. True exact Q-SOS positivity inequality -> PROVED (tcb_verified: true).
//  4. Ramsey R(3,3) on K_6 -> REFUTED with kernel-verified RUP certificate.
type OfflineProposer struct {
	steps []offlineEpisodeStep
	idx   int
}

// NewOfflineProposer returns a fresh deterministic offline proposer.
func NewOfflineProposer() *OfflineProposer {
	return &OfflineProposer{
		steps: []offlineEpisodeStep{
			// Episode 1a: false conjecture -> REFUTED with counterexample.
			{
				id:   "ep1-false-conjecture",
				mode: "conjecture",
				source: `theorem nonneg_int(x: Int) { x >= 0 } by auto
`,
				strict: true,
			},
			// Episode 1b: repaired conjecture incorporating feedback -> PROVED.
			{
				id:   "ep1-repaired-conjecture",
				mode: "conjecture",
				source: `theorem sq_diff(a: Rat, b: Rat) { (a + b) * (a - b) == a^2 - b^2 } by poly
`,
				strict: true,
			},
			// Episode 2a: dimensional mismatch bug -> E_DIM_MISMATCH.
			{
				id:   "ep2-dim-mismatch",
				mode: "program",
				source: `let bad_sum = 3.0 [m] + 2.0 [s]
println(bad_sum)
`,
				strict: true,
			},
			// Episode 2b: repaired with coherent SI units & Buckingham Pi -> PROVED.
			{
				id:   "ep2-dim-fixed",
				mode: "program",
				source: `let d = 3.0 [m] + (2.0 [m/s]) * (1.0 [s])
let pi_res = buckingham_pi(#{ T: 1.0 [s], g: 9.81 [m/s^2], l: 1.0 [m] })
println("d =", d, "status =", pi_res.status)
assert_eq(pi_res.status, PROVED, "pendulum Buckingham Pi must be PROVED")
`,
				strict: true,
			},
			// Episode 3: exact Q-SOS positivity certificate -> PROVED (tcb_verified: true).
			{
				id:   "ep3-qsos-inequality",
				mode: "conjecture",
				source: `sym x
let p = x^4 - x^3 + x^2 - x + 1
let q1 = x^2 - rat(1, 2) * x
let q2 = x - rat(2, 3)
let terms = [(rat(1, 1), q1), (rat(3, 4), q2)]
let sos = verify_sos(p, terms, rat(2, 3))
println("sos status =", sos.status)
assert_eq(sos.status, PROVED, "exact Q-SOS inequality must be PROVED")
assert(verify_cert(sos.cert), "Q-SOS cert must verify in kernel")
`,
				strict: true,
			},
			// Episode 4: Ramsey R(3,3) on K_6 -> REFUTED with RUP certificate.
			{
				id:   "ep4-ramsey-r33-k6",
				mode: "conjecture",
				source: `let r6 = ramsey_cnf(6, 3, 3)
let s6 = solve_cnf(r6.num_vars, r6.clauses)
println("R(3,3) K_6 sat =", s6.sat, "status =", s6.status, "rup_clauses =", s6.rup_clauses)
assert(!s6.sat, "K_6 cannot be 2-colored without a monochromatic triangle")
assert_eq(s6.status, REFUTED, "verified UNSAT RUP trace must be REFUTED")
assert(verify_cert(s6.cert), "SatUnsatRup cert must verify in kernel")
`,
				strict: true,
			},
		},
	}
}

// Next returns the next deterministic verification request until all episodes complete.
func (p *OfflineProposer) Next(_ []LoopStep) (Request, bool, error) {
	if p == nil || p.idx >= len(p.steps) {
		return Request{}, false, nil
	}
	s := p.steps[p.idx]
	p.idx++
	return Request{
		ID:     s.id,
		Mode:   s.mode,
		Source: s.source,
		Strict: s.strict,
	}, true, nil
}

// RunConjectureLoop repeatedly asks p for the next candidate Request, runs it
// through VerifyRequest, and feeds the resulting LoopStep history back to p.
func RunConjectureLoop(p Proposer, opts VerifyOptions) ([]LoopStep, error) {
	if p == nil {
		return nil, fmt.Errorf("nil proposer")
	}
	var history []LoopStep
	for iter := 1; ; iter++ {
		req, ok, err := p.Next(history)
		if err != nil {
			return history, err
		}
		if !ok {
			return history, nil
		}
		if req.ID == "" {
			req.ID = fmt.Sprintf("step-%d", iter)
		}
		resp := VerifyRequest(req, opts)
		history = append(history, LoopStep{
			Iteration: iter,
			Request:   req,
			Response:  resp,
		})
	}
}
