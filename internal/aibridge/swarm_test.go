package aibridge

import (
	"bytes"
	"encoding/json"
	"strings"
	"testing"
)

func TestAssessDoesNotUpgradeUntrustedProof(t *testing.T) {
	resp := Response{Status: "PROVED", CertValid: false, TCBVerified: false}
	got := Assess(resp)
	if got.Accepted {
		t.Fatalf("untrusted PROVED must be rejected: %+v", got)
	}
	if got.ReportedStatus != "PROVED" {
		t.Fatalf("assessor changed status to %q", got.ReportedStatus)
	}
	if resp.Status != "PROVED" {
		t.Fatalf("Assess mutated the verifier response")
	}
}

func TestAssessAcceptsTrustedRefutationAndHonestUnknown(t *testing.T) {
	refuted := Assess(Response{Status: "REFUTED", CertValid: true, TCBVerified: true})
	if !refuted.Accepted || refuted.ClaimsProof {
		t.Fatalf("trusted REFUTED: %+v", refuted)
	}
	unknown := Assess(Response{Status: "UNKNOWN"})
	if !unknown.Accepted || unknown.ClaimsProof {
		t.Fatalf("UNKNOWN must stay a non-proof: %+v", unknown)
	}
	invalid := Assess(Response{Status: StatusInvalid})
	if !invalid.Accepted {
		t.Fatalf("INVALID is an honest rejection: %+v", invalid)
	}
}

func TestRunSwarmOfflineEpisodes(t *testing.T) {
	var trace bytes.Buffer
	session, err := RunSwarm(NewOfflineProposer(), SwarmOptions{
		Verify:   VerifyOptions{Engine: "vm"},
		MaxTurns: 16,
		Trace:    &trace,
	})
	if err != nil {
		t.Fatalf("RunSwarm: %v", err)
	}
	if session.Halt != "complete" || !session.Honest {
		t.Fatalf("session halt=%s honest=%t", session.Halt, session.Honest)
	}
	if len(session.Turns) != 6 {
		t.Fatalf("expected 6 offline turns, got %d", len(session.Turns))
	}
	want := []string{"ep1-false-conjecture", "ep1-repaired-conjecture", "ep2-dim-mismatch", "ep2-dim-fixed", "ep3-qsos-inequality", "ep4-ramsey-r33-k6"}
	for i, id := range want {
		if session.Turns[i].Request.ID != id {
			t.Fatalf("turn %d id=%s want %s", i, session.Turns[i].Request.ID, id)
		}
		if session.Turns[i].Assessment.ReportedStatus != session.Turns[i].Response.Status {
			t.Fatalf("turn %d assessor changed status", i)
		}
		if !session.Turns[i].Assessment.Accepted {
			t.Fatalf("turn %d rejected: %+v", i, session.Turns[i].Assessment)
		}
	}
	if session.Turns[0].Response.Status != "REFUTED" || !session.Turns[0].Response.TCBVerified {
		t.Fatalf("first episode: %+v", session.Turns[0].Response)
	}
	if session.Turns[1].Response.Status != "PROVED" || !session.Turns[1].Response.TCBVerified {
		t.Fatalf("repaired episode: %+v", session.Turns[1].Response)
	}
	if session.Turns[2].Response.Status != StatusInvalid {
		t.Fatalf("dim mismatch should be INVALID, got %s", session.Turns[2].Response.Status)
	}
	if !session.Turns[0].Repaired || session.Turns[1].Repaired {
		t.Fatalf("repair handoff mismatch: first=%t second=%t", session.Turns[0].Repaired, session.Turns[1].Repaired)
	}

	roles := map[string]bool{}
	for _, ev := range session.Events {
		roles[ev.Role] = true
	}
	for _, role := range []string{RolePlanner, RoleProposer, RoleVerifier, RoleRepairer, RoleAssessor} {
		if !roles[role] {
			t.Fatalf("missing role %s in audit events", role)
		}
	}
	lines := strings.Split(strings.TrimSpace(trace.String()), "\n")
	if len(lines) != len(session.Events) {
		t.Fatalf("trace lines=%d events=%d", len(lines), len(session.Events))
	}
	var first SwarmEvent
	if err := json.Unmarshal([]byte(lines[0]), &first); err != nil || first.Kind != "plan" {
		t.Fatalf("trace first event: %v %+v", err, first)
	}
	if strings.Contains(trace.String(), `"detail":"turn 7"`) {
		t.Fatalf("finished session recorded a turn that never ran:\n%s", trace.String())
	}
}

func TestRunSwarmExactBudgetCompletes(t *testing.T) {
	session, err := RunSwarm(NewOfflineProposer(), SwarmOptions{MaxTurns: 6, Verify: VerifyOptions{Engine: "vm"}})
	if err != nil {
		t.Fatalf("exact budget should complete: %v", err)
	}
	if session.Halt != "complete" || !session.Honest || len(session.Turns) != 6 {
		t.Fatalf("halt=%s honest=%t turns=%d", session.Halt, session.Honest, len(session.Turns))
	}
	if session.Meter.BudgetExhausted || session.Meter.TurnsLeft != 0 {
		t.Fatalf("meter after exact budget: %+v", session.Meter)
	}
}

func TestRunSwarmBudgetStopsBeforeCompletion(t *testing.T) {
	session, err := RunSwarm(NewOfflineProposer(), SwarmOptions{MaxTurns: 1})
	if err == nil {
		t.Fatal("expected budget error")
	}
	if session.Halt != "budget" || session.Honest {
		t.Fatalf("halt=%s honest=%t", session.Halt, session.Honest)
	}
	if len(session.Turns) != 1 {
		t.Fatalf("expected 1 turn before budget halt, got %d", len(session.Turns))
	}
	if !session.Meter.BudgetExhausted {
		t.Fatal("meter should record budget exhaustion")
	}
}

func TestVerifyIndependentPreservesOrder(t *testing.T) {
	reqs := []Request{
		{ID: "a", Mode: "conjecture", Source: "theorem add_comm(x: Int) { x + 1 == 1 + x } by auto\n", Strict: true},
		{ID: "b", Mode: "program", Source: "let bad_sum = 3.0 [m] + 2.0 [s]\nprintln(bad_sum)\n", Strict: true},
		{ID: "c", Mode: "conjecture", Source: "theorem sq_diff(a: Rat, b: Rat) { (a + b) * (a - b) == a^2 - b^2 } by poly\n", Strict: true},
	}
	got := VerifyIndependent(reqs, VerifyOptions{Engine: "vm"}, 3)
	if len(got) != 3 {
		t.Fatalf("len=%d", len(got))
	}
	if got[0].ID != "a" || got[0].Status != "PROVED" || !got[0].TCBVerified {
		t.Fatalf("first: %+v", got[0])
	}
	if got[1].ID != "b" || got[1].Status != StatusInvalid {
		t.Fatalf("second: %+v", got[1])
	}
	if got[2].ID != "c" || got[2].Status != "PROVED" || !got[2].TCBVerified {
		t.Fatalf("third: %+v", got[2])
	}
}
