package vade

import (
	"bufio"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestGrandUnifyFrontierRegistryAndDashboardNoLean(t *testing.T) {
	frontiers := DefaultGrandUnifyFrontiers()
	if len(frontiers) != 12 {
		t.Fatalf("DefaultGrandUnifyFrontiers() len = %d, want 12", len(frontiers))
	}

	wantIDs := []string{
		"collatz",
		"erdos_straus",
		"goldbach",
		"legendre",
		"twin_primes",
		"odd_perfect",
		"brocard",
		"beal",
		"bunyakovsky_sq1",
		"sophie_germain",
		"mersenne_primes",
		"fermat_composites",
	}
	seen := make(map[string]GrandUnifyFrontierCard, len(frontiers))
	for _, f := range frontiers {
		if f.Status != "OPEN_UNSOLVED" {
			t.Fatalf("frontier %q status = %q, want OPEN_UNSOLVED", f.ID, f.Status)
		}
		if f.SubstrateModule == "" || f.KeyTheorem == "" || f.VerifiedMetric == "" || f.Name == "" {
			t.Fatalf("frontier %q has empty metadata: %+v", f.ID, f)
		}
		seen[f.ID] = f
	}
	for _, id := range wantIDs {
		if _, ok := seen[id]; !ok {
			t.Fatalf("missing expected frontier %q in DefaultGrandUnifyFrontiers()", id)
		}
	}
	if seen["bunyakovsky_sq1"].KeyTheorem != "NoetherSubstrate.BunyakovskySq1.sq_plus_one_prime_ge17_mod10" {
		t.Fatalf("unexpected bunyakovsky_sq1 theorem: %q", seen["bunyakovsky_sq1"].KeyTheorem)
	}

	// Mark all verified for dashboard rendering check and inject an XSS probe to verify HTML escaping.
	for i := range frontiers {
		frontiers[i].SubstrateVerified = true
	}
	frontiers[0].VerifiedMetric = `probe <script>alert("xss")</script> & ok`

	rep := &GrandUnifyReport{
		ToolchainID:              "lean-4.37.1-test<tag>",
		SubstrateModuleCount:     12,
		SubstrateDeclCount:       155,
		SubstrateSmokeChecks:     24,
		SubstrateSmokePassed:     true,
		SubstrateManifestHash:    "0123456789abcdef0123456789abcdef",
		FrontiersCovered:         12,
		FrontiersTotal:           12,
		Frontiers:                frontiers,
		ChamberPhase:             string(ChamberPhaseLiveNoether),
		ChamberPromotedCount:     5,
		ChamberRejectedCount:     1,
		ChamberLedgerIntact:      true,
		ChamberLedgerHeadHash:    "abcdef0123456789",
		ChamberTamperDetected:    true,
		ChamberUnauthBlocked401:  true,
		ChamberPublishBlocked403: true,
		LoopExportedFiles:        []string{"a", "b", "c", "d", "e"},
		GrowFinalForm:            "Seedling",
		GrowMetamorphoses:        1,
		GrowGrowthPoints:         1.25,
		GrowOriginalUntouched:    true,
		BloodPruningClass:        "heuristic",
		AllSoundnessGatesPassed:  true,
		OpenConjectureHonesty:    true,
		OpenConjectureStatuses:   guOpenConjectureStatuses(),
		WallTimeMs:               42,
	}

	dashPath := filepath.Join(t.TempDir(), "grand_unify_dashboard.html")
	gotPath, err := RenderGrandUnifyDashboardHTML(rep, dashPath)
	if err != nil {
		t.Fatalf("RenderGrandUnifyDashboardHTML failed: %v", err)
	}
	if gotPath != dashPath {
		t.Fatalf("dashboard path = %q, want %q", gotPath, dashPath)
	}
	raw, err := os.ReadFile(dashPath)
	if err != nil {
		t.Fatalf("read dashboard html: %v", err)
	}
	body := string(raw)
	if strings.Contains(body, `<script>alert("xss")</script>`) {
		t.Fatalf("dashboard HTML failed to escape raw <script> payload")
	}
	if !strings.Contains(body, `&lt;script&gt;alert(&#34;xss&#34;)&lt;/script&gt;`) {
		t.Fatalf("dashboard HTML missing expected escaped XSS probe")
	}
	for _, needle := range []string{
		"12/12 Verified",
		"PHASE_4_LIVE_NOETHER",
		"OPEN_UNSOLVED",
		"heuristic",
		"bunyakovsky_sq1",
		"NoetherSubstrate.BunyakovskySq1.sq_plus_one_prime_ge17_mod10",
		"fermat_composites",
		"mersenne_primes",
	} {
		if !strings.Contains(body, needle) {
			t.Fatalf("dashboard HTML missing expected content %q", needle)
		}
	}
}

func TestGrandUnifyCampaignLiveLean(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skipf("lean binary not found on PATH (Lean-less CI environment): %v", err)
	}
	lakeDir := filepath.Join("..", "..", "substrate")
	if info, err := os.Stat(lakeDir); err != nil || !info.IsDir() {
		t.Skipf("pinned substrate dir %q not available: %v", lakeDir, err)
	}

	outDir := t.TempDir()
	ctx, cancel := context.WithTimeout(context.Background(), 180*time.Second)
	defer cancel()

	rep, err := RunGrandUnifiedCampaign(ctx, GrandUnifyOptions{
		SubjectRoot: filepath.Join("..", ".."),
		OutDir:      outDir,
		LeanBin:     leanBin,
		LakeDir:     lakeDir,
		VerifyLean:  true,
		Timeout:     120 * time.Second,
	})
	if err != nil {
		t.Fatalf("RunGrandUnifiedCampaign failed: %v", err)
	}

	if rep.FrontiersCovered != 12 || rep.FrontiersTotal != 12 {
		t.Fatalf("frontiers = %d/%d, want 12/12", rep.FrontiersCovered, rep.FrontiersTotal)
	}
	for _, f := range rep.Frontiers {
		if !f.SubstrateVerified {
			t.Fatalf("frontier %q not substrate-verified (theorem=%q)", f.ID, f.KeyTheorem)
		}
		if f.Status != "OPEN_UNSOLVED" {
			t.Fatalf("frontier %q status = %q, want OPEN_UNSOLVED", f.ID, f.Status)
		}
	}
	if !rep.SubstrateSmokePassed || rep.SubstrateModuleCount < 12 || rep.SubstrateDeclCount < 155 || rep.SubstrateSmokeChecks < 24 {
		t.Fatalf("unexpected substrate metrics: modules=%d decls=%d smoke=%d passed=%v",
			rep.SubstrateModuleCount, rep.SubstrateDeclCount, rep.SubstrateSmokeChecks, rep.SubstrateSmokePassed)
	}
	if rep.ChamberPhase != string(ChamberPhaseLiveNoether) {
		t.Fatalf("ChamberPhase = %q, want %q", rep.ChamberPhase, ChamberPhaseLiveNoether)
	}
	if !rep.ChamberUnauthBlocked401 || !rep.ChamberPublishBlocked403 || !rep.ChamberLedgerIntact || !rep.ChamberTamperDetected {
		t.Fatalf("chamber invariants failed: 401=%v 403=%v intact=%v tamper=%v",
			rep.ChamberUnauthBlocked401, rep.ChamberPublishBlocked403, rep.ChamberLedgerIntact, rep.ChamberTamperDetected)
	}
	if !rep.GrowOriginalUntouched {
		t.Fatalf("expected GrowOriginalUntouched=true")
	}
	if rep.BloodPruningClass != "heuristic" {
		t.Fatalf("BloodPruningClass = %q, want heuristic", rep.BloodPruningClass)
	}
	if !rep.AllSoundnessGatesPassed || !rep.OpenConjectureHonesty {
		t.Fatalf("soundness/honesty failed: all_gates=%v honesty=%v", rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	}
	if len(rep.OpenConjectureStatuses) != 12 {
		t.Fatalf("OpenConjectureStatuses count = %d, want 12", len(rep.OpenConjectureStatuses))
	}
	for k, v := range rep.OpenConjectureStatuses {
		if v != "OPEN_UNSOLVED" {
			t.Fatalf("OpenConjectureStatuses[%q] = %q, want OPEN_UNSOLVED", k, v)
		}
	}

	// Verify 5 Noether Loop interchange files and conjectures.json ∩ library.jsonl == ∅.
	if len(rep.LoopExportedFiles) != 5 {
		t.Fatalf("LoopExportedFiles count = %d, want 5", len(rep.LoopExportedFiles))
	}
	for _, p := range rep.LoopExportedFiles {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("exported Noether Loop file %q missing: %v", p, err)
		}
	}

	loopDir := filepath.Join(outDir, "noether_loop")
	conjBytes, err := os.ReadFile(filepath.Join(loopDir, "conjectures.json"))
	if err != nil {
		t.Fatalf("read conjectures.json: %v", err)
	}
	var conjectures []LoopConjecture
	if err := json.Unmarshal(conjBytes, &conjectures); err != nil {
		t.Fatalf("unmarshal conjectures.json: %v", err)
	}
	if len(conjectures) == 0 {
		t.Fatalf("expected non-empty conjectures.json")
	}

	libFile, err := os.Open(filepath.Join(loopDir, "library.jsonl"))
	if err != nil {
		t.Fatalf("open library.jsonl: %v", err)
	}
	defer libFile.Close()
	libNames := make(map[string]bool)
	scanner := bufio.NewScanner(libFile)
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		var rec LoopLibraryRecord
		if err := json.Unmarshal([]byte(line), &rec); err != nil {
			t.Fatalf("unmarshal library.jsonl line: %v", err)
		}
		libNames[rec.Name] = true
	}
	if err := scanner.Err(); err != nil {
		t.Fatalf("scan library.jsonl: %v", err)
	}
	if len(libNames) < 12 {
		t.Fatalf("expected >= 12 verified library records, got %d", len(libNames))
	}
	for _, c := range conjectures {
		if libNames[c.Name] {
			t.Fatalf("disjointness violated: %q appears in both conjectures.json and library.jsonl", c.Name)
		}
	}

	// Verify dashboard, manifest, and markdown report files exist.
	for _, p := range []string{rep.DashboardHTMLPath, rep.ManifestPath, rep.ReportMDPath} {
		if _, err := os.Stat(p); err != nil {
			t.Fatalf("expected output artifact %q: %v", p, err)
		}
	}
	if len(rep.ManifestSHA256) != 64 {
		t.Fatalf("ManifestSHA256 = %q, want 64 hex chars", rep.ManifestSHA256)
	}
}
