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
