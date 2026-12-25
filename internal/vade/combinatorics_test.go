package vade

import (
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"testing"
	"time"
)

func TestGraphRamseyR33(t *testing.T) {
	outDir := t.TempDir()
	res, err := RunCombinatorialTask(
		context.Background(),
		CombinatorialTask{Name: "r33", Kind: "graph_ramsey", R: 3, S: 3, MaxN: 10},
		outDir, true, 500*time.Millisecond, "adaptive", "", []string{"builtin"}, 15*time.Second, false,
	)
	if err != nil {
		t.Fatalf("RunCombinatorialTask: %v", err)
	}
	if res.EpistemicStatus != "PROVED" || res.ExactValue != 6 || !res.VerifiedByTCB {
		t.Fatalf("expected R(3,3)=6 PROVED+TCB, got %+v", res)
	}
	if res.Tier != 0 {
		t.Fatalf("expected Tier 0 builtin fast path for R(3,3), got tier %d (%s)", res.Tier, res.Solver)
	}
}

func TestVanDerWaerdenW23(t *testing.T) {
	outDir := t.TempDir()
	res, err := RunCombinatorialTask(
		context.Background(),
		CombinatorialTask{Name: "vdw23", Kind: "vdw", Colors: 2, K: 3, MaxN: 15},
		outDir, true, 500*time.Millisecond, "adaptive", "", []string{"builtin"}, 15*time.Second, false,
	)
	if err != nil {
		t.Fatalf("RunCombinatorialTask: %v", err)
	}
	if res.EpistemicStatus != "PROVED" || res.ExactValue != 9 || !res.VerifiedByTCB {
		t.Fatalf("expected W(3;2)=9 PROVED+TCB, got %+v", res)
	}
}

func TestAdaptiveEscalationPacket(t *testing.T) {
	outDir := t.TempDir()
	// Deliberately cap max_n=4 for R(3,3) (exact is 6) so it finishes BOUNDED and emits Tier 2 packet!
	sum, err := RunCampaign(context.Background(), CampaignSpec{
		Name:         "test_escalation",
		Backend:      "adaptive",
		AdaptiveTier: true,
		TimeoutSec:   10,
		CombinatorialTasks: []CombinatorialTask{
			{Name: "r33_capped", Kind: "graph_ramsey", R: 3, S: 3, MaxN: 4},
		},
	}, outDir, nil)
	if err != nil {
		t.Fatalf("RunCampaign: %v", err)
	}
	if sum.CombinatorialBounded != 1 {
		t.Fatalf("expected 1 bounded combinatorial task, got %+v", sum)
	}
	if sum.EscalationPacketPath == "" {
		t.Fatalf("expected Tier 2 escalation packet path to be set")
	}
	raw, err := os.ReadFile(filepath.Clean(sum.EscalationPacketPath))
	if err != nil {
		t.Fatalf("read escalation packet: %v", err)
	}
	var pkt EscalationPacket
	if err := json.Unmarshal(raw, &pkt); err != nil {
		t.Fatalf("unmarshal escalation packet: %v", err)
	}
	if pkt.Schema != "noether-escalation/v1" || pkt.HighestTierReached != 2 || len(pkt.StuckTasks) != 1 {
		t.Fatalf("unexpected escalation packet: %+v", pkt)
	}
	if pkt.StuckTasks[0].Name != "r33_capped" || pkt.StuckTasks[0].Status != "BOUNDED" {
		t.Fatalf("unexpected stuck task: %+v", pkt.StuckTasks[0])
	}
}

func TestRunCombinatorialTaskSymBreak(t *testing.T) {
	rawDir := t.TempDir()
	symDir := t.TempDir()

	// Compare raw vs sym-broken on R(3,4) = 9.
	rawR34, err := RunCombinatorialTask(
		context.Background(),
		CombinatorialTask{Name: "r34_raw", Kind: "graph_ramsey", R: 3, S: 4, MaxN: 12, SymBreak: false},
		rawDir, true, 500*time.Millisecond, "adaptive", "", []string{"builtin"}, 30*time.Second, false,
	)
	if err != nil {
		t.Fatalf("R(3,4) raw failed: %v", err)
	}

	symR34, err := RunCombinatorialTask(
		context.Background(),
		CombinatorialTask{Name: "r34_sym", Kind: "graph_ramsey", R: 3, S: 4, MaxN: 12, SymBreak: true},
		symDir, true, 500*time.Millisecond, "adaptive", "", []string{"builtin"}, 30*time.Second, false,
	)
	if err != nil {
		t.Fatalf("R(3,4) sym-broken failed: %v", err)
	}
	if symR34.EpistemicStatus != "PROVED" || symR34.ExactValue != 9 || !symR34.VerifiedByTCB {
		t.Fatalf("expected R(3,4)=9 PROVED+TCB with sym-break, got %+v", symR34)
	}
	if !containsSubstr(symR34.Detail, "sym-broken") {
		t.Fatalf("expected Detail to include 'sym-broken', got %q", symR34.Detail)
	}
	t.Logf("R(3,4)=9 elapsed: raw=%dms (solver=%s tier=%d) | sym-broken=%dms (solver=%s tier=%d)",
		rawR34.ElapsedMs, rawR34.Solver, rawR34.Tier, symR34.ElapsedMs, symR34.Solver, symR34.Tier)

	// Verify symmetric van der Waerden W(3;2) = 9 with ColorSymmetryClauses.
	vdwDir := t.TempDir()
	symVDW, err := RunCombinatorialTask(
		context.Background(),
		CombinatorialTask{Name: "vdw23_sym", Kind: "vdw", Colors: 2, K: 3, MaxN: 12, SymBreak: true},
		vdwDir, true, 500*time.Millisecond, "adaptive", "", []string{"builtin"}, 15*time.Second, false,
	)
	if err != nil {
		t.Fatalf("W(3;2) sym-broken failed: %v", err)
	}
	if symVDW.EpistemicStatus != "PROVED" || symVDW.ExactValue != 9 || !symVDW.VerifiedByTCB {
		t.Fatalf("expected W(3;2)=9 PROVED+TCB with sym-break, got %+v", symVDW)
	}
	if !containsSubstr(symVDW.Detail, "sym-broken") {
		t.Fatalf("expected Detail to include 'sym-broken', got %q", symVDW.Detail)
	}
}

func containsSubstr(s, sub string) bool {
	return len(sub) == 0 || (len(s) >= len(sub) && indexSubstr(s, sub) >= 0)
}

func indexSubstr(s, sub string) int {
	for i := 0; i+len(sub) <= len(s); i++ {
		if s[i:i+len(sub)] == sub {
			return i
		}
	}
	return -1
}
