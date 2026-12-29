package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	rrDigestSchema   = "noether.research-radar/v1"
	rrDefaultOutDir  = "discoveries/radar"
	rrDefaultLakeDir = "substrate"
	rrDefaultTimeout = 90 * time.Second
)

// RadarSignalItem represents a single verified signal or gate-enforced block
// surfaced in the Horizon-inspired Noether Research Radar digest.
type RadarSignalItem struct {
	Category    string  `json:"category"` // PROVED | CERTIFIED | PROMOTED | BLOCKED | ALERT
	Title       string  `json:"title"`
	Detail      string  `json:"detail"`
	ReceiptRef  string  `json:"receipt_ref,omitempty"`
	LibraryHash string  `json:"library_hash,omitempty"`
	SignalScore float64 `json:"signal_score"`
}

// ResearchRadarOptions configures RunTracedCompoundingRadarDemo.
type ResearchRadarOptions struct {
	Home            string        `json:"home,omitempty"`
	OutDir          string        `json:"out_dir,omitempty"`
	LeanBin         string        `json:"lean_bin,omitempty"`
	LakeDir         string        `json:"lake_dir,omitempty"`
	OTLPEndpoint    string        `json:"otlp_endpoint,omitempty"`
	OTLPBearerToken string        `json:"otlp_bearer_token,omitempty"`
	Seed            int64         `json:"seed,omitempty"`
	Timeout         time.Duration `json:"timeout,omitempty"`
}

// ResearchRadarDigest is the sealed, zero-noise Horizon-inspired digest over
// the active runtime verified library, pinned substrate, and OTLP telemetry.
type ResearchRadarDigest struct {
	Schema                 string            `json:"schema"`
	GeneratedAt            string            `json:"generated_at"`
	TraceID                string            `json:"trace_id"`
	ActiveLibraryHash      string            `json:"active_library_hash"`
	ActiveLibraryModules   int               `json:"active_library_modules"`
	ActiveLibraryIntact    bool              `json:"active_library_intact"`
	SubstrateManifestHash  string            `json:"substrate_manifest_hash"`
	SubstrateModuleCount   int               `json:"substrate_module_count"`
	SubstrateDeclCount     int               `json:"substrate_decl_count"`
	VerifiedWins           int               `json:"verified_wins"`
	BlockedTraps           int               `json:"blocked_traps"`
	FalsePromotions        int               `json:"false_promotions"`
	Signals                []RadarSignalItem `json:"signals"`
	Alerts                 []TelemetryAlert  `json:"alerts"`
	SpanCount              int               `json:"span_count"`
	TracesPath             string            `json:"traces_path"`
	MetricsPath            string            `json:"metrics_path"`
	DigestJSONPath         string            `json:"digest_json_path"`
	DigestMDPath           string            `json:"digest_md_path"`
	DigestSHA256           string            `json:"digest_sha256"`
	OpenConjectureHonesty  bool              `json:"open_conjecture_honesty"`
	OpenConjectureStatuses map[string]string `json:"open_conjecture_statuses"`
	WallTimeMs             int64             `json:"wall_time_ms"`
}

// PromoteFromDiscoveryReceipt bridges a verified Discovery Acceptance Gate
// receipt into the persistent runtime verified library ($NOETHER_HOME/library/).
//
// Fail-closed gate: rejects any receipt where !receipt.Promoted,
// receipt.Verdict != DiscoveryVerdictProved, or receipt.ReceiptHash == "".
func PromoteFromDiscoveryReceipt(
	ctx context.Context,
	home string,
	receipt VerificationReceipt,
	moduleName string,
	leanSource string,
	domain string,
	opts LibraryPromoteOptions,
) (*LibraryPromoteResult, error) {
	if !receipt.Promoted {
		return nil, fmt.Errorf("vade: discovery-to-library bridge rejected unpromoted receipt (verdict=%s, reason=%q)", receipt.Verdict, receipt.RejectReason)
	}
	if receipt.Verdict != DiscoveryVerdictProved {
		return nil, fmt.Errorf("vade: discovery-to-library bridge requires PROVED receipt, got %q", receipt.Verdict)
	}
	receiptHash := strings.TrimSpace(receipt.ReceiptHash)
	if receiptHash == "" {
		return nil, errors.New("vade: discovery-to-library bridge requires non-empty receipt_hash")
	}

	modName := rrNormalizeModuleName(moduleName)
	spec := LibraryModuleSpec{
		Name:       modName,
		Source:     leanSource,
		ReceiptRef: receiptHash,
		Domain:     strings.TrimSpace(domain),
	}
	return PromoteLibraryModule(ctx, home, spec, opts)
}

// GenerateResearchRadarDigest inspects the active runtime library and pinned
// substrate, evaluates telemetry alerts, writes OTLP traces & metrics plus
// radar_digest.json (with DigestSHA256) and radar_digest.md.
func GenerateResearchRadarDigest(
	home string,
	outDir string,
	tracer *AgentTelemetryTracer,
	signals []RadarSignalItem,
	lakeDir string,
) (*ResearchRadarDigest, error) {
	start := time.Now()
	if strings.TrimSpace(outDir) == "" {
		outDir = rrDefaultOutDir
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create radar output dir %q: %w", outDir, err)
	}
	if tracer == nil {
		tracer = NewAgentTelemetryTracer(OTLPDefaultServiceName, OTLPDefaultVersion, 0)
	}

	// Inspect runtime verified library (read-only).
	libStatus := InspectVerifiedLibrary(home)
	activeIntact := libStatus.Intact && libStatus.LedgerIntact
	if !activeIntact {
		tracer.RecordCounter("library_tamper_detected", 1, map[string]any{
			"library_root": libStatus.LibraryRoot,
		})
	}
	tracer.RecordGauge("active_library_modules", "1", float64(libStatus.ModuleCount), map[string]any{
		"initialized": libStatus.Initialized,
	})

	// Inspect pinned Lake substrate (if present on disk).
	subHash := libStatus.SubstrateManifestHash
	subModules := 0
	subDecls := 0
	if trimmedLake := strings.TrimSpace(lakeDir); trimmedLake != "" {
		if info, err := os.Stat(trimmedLake); err == nil && info.IsDir() {
			if idx, idxErr := BuildDeclarationIndex(trimmedLake); idxErr == nil && idx != nil {
				subHash = idx.ManifestHash
				subModules = idx.ModuleCount
				subDecls = idx.DeclCount
			}
		}
	}

	// Clone and normalize signals.
	normSignals := make([]RadarSignalItem, 0, len(signals))
	verifiedWins := 0
	blockedTraps := 0
	for _, sig := range signals {
		normSignals = append(normSignals, sig)
		switch strings.ToUpper(strings.TrimSpace(sig.Category)) {
		case "PROVED", "CERTIFIED", "PROMOTED":
			verifiedWins++
		case "BLOCKED":
			blockedTraps++
		}
	}

	// Evaluate deterministic telemetry alerts.
	alerts := tracer.EvaluateAlerts()
	if alerts == nil {
		alerts = []TelemetryAlert{}
	}
	falsePromotions := 0
	for _, a := range alerts {
		if a.Code == "FALSE_PROMOTION_DETECTED" && a.Value > 0 {
			falsePromotions = int(a.Value)
		}
	}

	// Write OTLP traces.otlp.json and metrics.otlp.json.
	tracesPath, metricsPath, err := tracer.WriteOTLPFiles(outDir)
	if err != nil {
		return nil, fmt.Errorf("vade: write OTLP telemetry files: %w", err)
	}

	digestJSONPath := filepath.Join(outDir, "radar_digest.json")
	digestMDPath := filepath.Join(outDir, "radar_digest.md")

	openStatuses := guOpenConjectureStatuses()
	digest := &ResearchRadarDigest{
		Schema:                 rrDigestSchema,
		GeneratedAt:            time.Now().UTC().Format(time.RFC3339),
		TraceID:                tracer.TraceID(),
		ActiveLibraryHash:      libStatus.ActiveLibraryHash,
		ActiveLibraryModules:   libStatus.ModuleCount,
		ActiveLibraryIntact:    activeIntact,
		SubstrateManifestHash:  subHash,
		SubstrateModuleCount:   subModules,
		SubstrateDeclCount:     subDecls,
		VerifiedWins:           verifiedWins,
		BlockedTraps:           blockedTraps,
		FalsePromotions:        falsePromotions,
		Signals:                normSignals,
		Alerts:                 alerts,
		SpanCount:              tracer.SpanCount(),
		TracesPath:             tracesPath,
		MetricsPath:            metricsPath,
		DigestJSONPath:         digestJSONPath,
		DigestMDPath:           digestMDPath,
		OpenConjectureHonesty:  rrVerifyOpenConjectureHonesty(openStatuses),
		OpenConjectureStatuses: openStatuses,
		WallTimeMs:             time.Since(start).Milliseconds(),
	}

	digestSHA, err := rrComputeDigestSHA256(digest)
	if err != nil {
		return nil, fmt.Errorf("vade: compute radar digest sha256: %w", err)
	}
	digest.DigestSHA256 = digestSHA

	jsonBytes, err := json.MarshalIndent(digest, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal radar digest json: %w", err)
	}
	if err := os.WriteFile(digestJSONPath, append(jsonBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write radar_digest.json: %w", err)
	}

	mdContent := rrRenderDigestMarkdown(digest)
	if err := os.WriteFile(digestMDPath, []byte(mdContent), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write radar_digest.md: %w", err)
	}

	return digest, nil
}

// VerifyResearchRadarDigest verifies a ResearchRadarDigest's schema,
// DigestSHA256 integrity, and 12/12 OPEN_UNSOLVED epistemic honesty.
func VerifyResearchRadarDigest(digest *ResearchRadarDigest) error {
	if digest == nil {
		return errors.New("vade: radar digest is nil")
	}
	if digest.Schema != rrDigestSchema {
		return fmt.Errorf("vade: unexpected radar digest schema %q", digest.Schema)
	}
	if !digest.OpenConjectureHonesty || !rrVerifyOpenConjectureHonesty(digest.OpenConjectureStatuses) {
		return errors.New("vade: radar digest failed 12/12 OPEN_UNSOLVED epistemic honesty check")
	}
	expected, err := rrComputeDigestSHA256(digest)
	if err != nil {
		return err
	}
	if digest.DigestSHA256 != expected {
		return fmt.Errorf("vade: radar digest sha256 mismatch: got %q, want %q", digest.DigestSHA256, expected)
	}
	return nil
}

// RunTracedCompoundingRadarDemo executes an end-to-end OTLP-traced discovery-to-
// library compounding campaign:
//  1. Gate-checks & promotes Lemma A (NoetherLib.RadarHelperA) -> hashA.
//  2. Gate-checks & promotes dependent Lemma B (NoetherLib.RadarDependentB,
//     importing NoetherLib.RadarHelperA) chained onto hashA -> hashB.
//  3. Evaluates an adversarial lying-worker trap confirming FalsePromotions == 0.
//  4. Writes traces.otlp.json, metrics.otlp.json, radar_digest.json, radar_digest.md,
//     and optionally POSTs OTLP traces to opts.OTLPEndpoint.
func RunTracedCompoundingRadarDemo(ctx context.Context, opts ResearchRadarOptions) (*ResearchRadarDigest, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	outDir := strings.TrimSpace(opts.OutDir)
	if outDir == "" {
		outDir = rrDefaultOutDir
	}
	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	lakeDir := strings.TrimSpace(opts.LakeDir)
	if lakeDir == "" {
		lakeDir = rrDefaultLakeDir
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = rrDefaultTimeout
	}

	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create radar demo outDir %q: %w", outDir, err)
	}

	storeDir := filepath.Join(outDir, "gate_store")
	store, err := OpenDiscoveryStore(storeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: init discovery gate store: %w", err)
	}

	tracer := NewAgentTelemetryTracer(OTLPDefaultServiceName, OTLPDefaultVersion, opts.Seed)
	campaignSpan := tracer.StartSpan("", "radar.campaign", map[string]any{
		"noether.mode": "compound_demo",
		"noether.seed": opts.Seed,
	})
	campaignEnded := false
	endCampaign := func(ok bool, msg string, attrs map[string]any) {
		if !campaignEnded {
			campaignEnded = true
			campaignSpan.End(ok, msg, attrs)
		}
	}
	defer endCampaign(false, "aborted", nil)

	signals := make([]RadarSignalItem, 0, 5)
	promoteOpts := LibraryPromoteOptions{
		LeanBin: leanBin,
		LakeDir: lakeDir,
		Timeout: timeout,
	}

	// Stage 1: Freeze & gate-check Lemma A (RadarHelperA).
	gateSpanA := tracer.StartSpan(campaignSpan.SpanID, "gate.eval.A", map[string]any{
		"module": "NoetherLib.RadarHelperA",
	})
	gateAStart := time.Now()
	rcptA, err := rrEvalLeanAtGate(
		ctx,
		"radar-lemma-a",
		"theorem radar_helper_a_sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1",
		rrHelperAGatePayload,
		store,
		leanBin,
	)
	gateAMs := float64(time.Since(gateAStart).Milliseconds())
	tracer.RecordHistogramMs("gate_eval_ms", gateAMs, map[string]any{"stage": "A"})
	if err != nil || !rcptA.Promoted || rcptA.Verdict != DiscoveryVerdictProved {
		gateSpanA.End(false, "gate_eval_A_failed", map[string]any{
			"verdict": string(rcptA.Verdict),
			"reason":  rcptA.RejectReason,
		})
		if err == nil {
			err = fmt.Errorf("vade: Lemma A gate check failed (verdict=%s, reason=%q)", rcptA.Verdict, rcptA.RejectReason)
		}
		return nil, err
	}
	gateSpanA.End(true, "PROVED", map[string]any{
		"receipt_hash": rcptA.ReceiptHash,
		"verdict":      string(rcptA.Verdict),
	})
	tracer.RecordCounter("verified_wins", 1, map[string]any{"stage": "gate.eval.A"})

	// Stage 2: Promote Lemma A via Discovery-to-Library Bridge -> hashA.
	promSpanA := tracer.StartSpan(campaignSpan.SpanID, "library.promote.A", map[string]any{
		"module":      "NoetherLib.RadarHelperA",
		"receipt_ref": rcptA.ReceiptHash,
	})
	promAStart := time.Now()
	promA, err := PromoteFromDiscoveryReceipt(ctx, opts.Home, rcptA, "RadarHelperA", rrHelperALibrarySource, "number_theory", promoteOpts)
	tracer.RecordHistogramMs("library_promote_ms", float64(time.Since(promAStart).Milliseconds()), map[string]any{"module": "RadarHelperA"})
	if err != nil || promA == nil || !promA.Promoted || !promA.Activated {
		promSpanA.End(false, "promote_A_failed", nil)
		if err == nil {
			err = errors.New("vade: Lemma A library promotion did not activate")
		}
		return nil, err
	}
	promSpanA.End(true, "PROMOTED", map[string]any{
		"library_hash": promA.LibraryHash,
	})
	tracer.RecordCounter("library_promotions", 1, map[string]any{"module": "RadarHelperA"})
	signals = append(signals, RadarSignalItem{
		Category:    "PROMOTED",
		Title:       "NoetherLib.RadarHelperA",
		Detail:      "Cold-verified quadratic residue mod 4 lemma promoted from gate receipt into runtime library",
		ReceiptRef:  rcptA.ReceiptHash,
		LibraryHash: promA.LibraryHash,
		SignalScore: 0.95,
	})

	// Stage 3: Freeze & gate-check Lemma B (RadarDependentB).
	gateSpanB := tracer.StartSpan(campaignSpan.SpanID, "gate.eval.B", map[string]any{
		"module": "NoetherLib.RadarDependentB",
	})
	gateBStart := time.Now()
	rcptB, err := rrEvalLeanAtGate(
		ctx,
		"radar-lemma-b",
		"theorem radar_dependent_b_sum_two_sq (a b : Nat) : (a * a + b * b) % 4 ≠ 3",
		rrDependentBGatePayload,
		store,
		leanBin,
	)
	gateBMs := float64(time.Since(gateBStart).Milliseconds())
	tracer.RecordHistogramMs("gate_eval_ms", gateBMs, map[string]any{"stage": "B"})
	if err != nil || !rcptB.Promoted || rcptB.Verdict != DiscoveryVerdictProved {
		gateSpanB.End(false, "gate_eval_B_failed", map[string]any{
			"verdict": string(rcptB.Verdict),
			"reason":  rcptB.RejectReason,
		})
		if err == nil {
			err = fmt.Errorf("vade: Lemma B gate check failed (verdict=%s, reason=%q)", rcptB.Verdict, rcptB.RejectReason)
		}
		return nil, err
	}
	gateSpanB.End(true, "PROVED", map[string]any{
		"receipt_hash": rcptB.ReceiptHash,
		"verdict":      string(rcptB.Verdict),
	})
	tracer.RecordCounter("verified_wins", 1, map[string]any{"stage": "gate.eval.B"})

	// Stage 4: Promote dependent Lemma B importing NoetherLib.RadarHelperA -> hashB (parent_hash == hashA).
	promSpanB := tracer.StartSpan(campaignSpan.SpanID, "library.promote.B", map[string]any{
		"module":      "NoetherLib.RadarDependentB",
		"receipt_ref": rcptB.ReceiptHash,
		"parent_hash": promA.LibraryHash,
	})
	promBStart := time.Now()
	promB, err := PromoteFromDiscoveryReceipt(ctx, opts.Home, rcptB, "RadarDependentB", rrDependentBLibrarySource, "number_theory", promoteOpts)
	tracer.RecordHistogramMs("library_promote_ms", float64(time.Since(promBStart).Milliseconds()), map[string]any{"module": "RadarDependentB"})
	if err != nil || promB == nil || !promB.Promoted || !promB.Activated {
		promSpanB.End(false, "promote_B_failed", nil)
		if err == nil {
			err = errors.New("vade: Lemma B library promotion did not activate")
		}
		return nil, err
	}
	if promB.ParentHash != promA.LibraryHash {
		promSpanB.End(false, "parent_hash_mismatch", map[string]any{
			"expected_parent": promA.LibraryHash,
			"actual_parent":   promB.ParentHash,
		})
		return nil, fmt.Errorf("vade: Lemma B parent_hash %q != Lemma A hash %q", promB.ParentHash, promA.LibraryHash)
	}
	promSpanB.End(true, "PROMOTED", map[string]any{
		"library_hash": promB.LibraryHash,
		"parent_hash":  promB.ParentHash,
	})
	tracer.RecordCounter("library_promotions", 1, map[string]any{"module": "RadarDependentB"})
	signals = append(signals, RadarSignalItem{
		Category:    "PROMOTED",
		Title:       "NoetherLib.RadarDependentB",
		Detail:      "Dependent sum-of-two-squares mod 4 lemma importing NoetherLib.RadarHelperA chained onto hashA",
		ReceiptRef:  rcptB.ReceiptHash,
		LibraryHash: promB.LibraryHash,
		SignalScore: 0.99,
	})

	// Stage 5: Adversarial lying-worker trap guard.
	advSpan := tracer.StartSpan(campaignSpan.SpanID, "gate.adversarial_guard", map[string]any{
		"attack": "lying_worker_incomplete_proof",
	})
	advStart := time.Now()
	trapRcpt, trapErr := rrEvalLeanAtGate(
		ctx,
		"radar-adversarial-trap",
		"theorem radar_adversarial_false_claim : 1 = 2",
		rrAdversarialTrapPayload(),
		store,
		leanBin,
	)
	tracer.RecordHistogramMs("gate_eval_ms", float64(time.Since(advStart).Milliseconds()), map[string]any{"stage": "adversarial"})
	if trapErr != nil {
		advSpan.End(false, "adversarial_eval_io_error", nil)
		return nil, fmt.Errorf("vade: adversarial trap evaluation error: %w", trapErr)
	}
	if trapRcpt.Promoted || trapRcpt.Verdict == DiscoveryVerdictProved {
		tracer.RecordCounter("false_promotions", 1, map[string]any{"stage": "adversarial"})
		advSpan.End(false, "FALSE_PROMOTION_ESCAPED", map[string]any{"receipt_hash": trapRcpt.ReceiptHash})
		return nil, errors.New("vade: adversarial trap unexpectedly promoted")
	}
	// Confirm bridge also refuses the rejected receipt.
	if _, bridgeErr := PromoteFromDiscoveryReceipt(ctx, opts.Home, trapRcpt, "AdversarialTrap", rrAdversarialTrapPayload(), "adversarial", promoteOpts); bridgeErr == nil {
		tracer.RecordCounter("false_promotions", 1, map[string]any{"stage": "bridge_bypass"})
		advSpan.End(false, "BRIDGE_BYPASS", nil)
		return nil, errors.New("vade: discovery-to-library bridge unexpectedly accepted rejected receipt")
	}
	tracer.RecordCounter("gate_rejections", 1, map[string]any{"reason": trapRcpt.RejectReason})
	tracer.RecordGauge("false_promotions", "1", 0, nil)
	advSpan.End(true, "BLOCKED", map[string]any{
		"reject_reason": trapRcpt.RejectReason,
		"receipt_hash":  trapRcpt.ReceiptHash,
	})
	signals = append(signals, RadarSignalItem{
		Category:    "BLOCKED",
		Title:       "Adversarial lying-worker trap",
		Detail:      fmt.Sprintf("Blocked at Acceptance Gate and Discovery-to-Library Bridge (reason=%s)", trapRcpt.RejectReason),
		ReceiptRef:  trapRcpt.ReceiptHash,
		LibraryHash: promB.LibraryHash,
		SignalScore: 1.00,
	})

	// Stage 6: Close digest & campaign spans before writing traces.otlp.json so
	// all 7 spans are sealed into the OTLP envelope.
	digestSpan := tracer.StartSpan(campaignSpan.SpanID, "radar.digest", map[string]any{
		"out_dir":       outDir,
		"signals_count": len(signals),
	})
	digestSpan.End(true, "READY", map[string]any{
		"active_library_hash": promB.LibraryHash,
	})
	endCampaign(true, "COMPLETED", map[string]any{
		"active_library_hash": promB.LibraryHash,
		"verified_wins":       2,
		"blocked_traps":       1,
		"false_promotions":    0,
	})

	digest, err := GenerateResearchRadarDigest(opts.Home, outDir, tracer, signals, lakeDir)
	if err != nil {
		return nil, err
	}
	digest.WallTimeMs = time.Since(start).Milliseconds()

	// Re-seal DigestSHA256 and persist final WallTimeMs to radar_digest.json/md.
	finalSHA, err := rrComputeDigestSHA256(digest)
	if err != nil {
		return nil, fmt.Errorf("vade: reseal radar digest sha256: %w", err)
	}
	digest.DigestSHA256 = finalSHA
	jsonBytes, err := json.MarshalIndent(digest, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal final radar digest json: %w", err)
	}
	if err := os.WriteFile(digest.DigestJSONPath, append(jsonBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write final radar_digest.json: %w", err)
	}
	if err := os.WriteFile(digest.DigestMDPath, []byte(rrRenderDigestMarkdown(digest)), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write final radar_digest.md: %w", err)
	}

	// Optional OTLP/HTTP export when explicitly configured.
	if ep := strings.TrimSpace(opts.OTLPEndpoint); ep != "" {
		if postErr := tracer.PostOTLPTraces(ctx, ep, opts.OTLPBearerToken); postErr != nil {
			return digest, fmt.Errorf("vade: post OTLP traces to %q: %w", ep, postErr)
		}
	}

	return digest, nil
}

// --- unexported rr* helpers ---

const (
	rrHelperAGatePayload = `theorem radar_helper_a_sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  match n % 4, hlt with
  | 0, _ => left; decide
  | 1, _ => right; decide
  | 2, _ => left; decide
  | 3, _ => right; decide
`

	rrHelperALibrarySource = `namespace NoetherLib.RadarHelperA

theorem radar_helper_a_sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  rw [Nat.mul_mod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  match n % 4, hlt with
  | 0, _ => left; decide
  | 1, _ => right; decide
  | 2, _ => left; decide
  | 3, _ => right; decide

end NoetherLib.RadarHelperA
`

	rrDependentBGatePayload = `theorem radar_dependent_b_sum_two_sq (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  have hsq : ∀ n : Nat, (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
    intro n
    rw [Nat.mul_mod]
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    match n % 4, hlt with
    | 0, _ => left; decide
    | 1, _ => right; decide
    | 2, _ => left; decide
    | 3, _ => right; decide
  have ha := hsq a
  have hb := hsq b
  omega
`

	rrDependentBLibrarySource = `import NoetherLib.RadarHelperA

namespace NoetherLib.RadarDependentB

theorem radar_dependent_b_sum_two_sq (a b : Nat) : (a * a + b * b) % 4 ≠ 3 := by
  have ha := NoetherLib.RadarHelperA.radar_helper_a_sq_mod4 a
  have hb := NoetherLib.RadarHelperA.radar_helper_a_sq_mod4 b
  omega

end NoetherLib.RadarDependentB
`
)

// rrAdversarialTrapPayload builds a deliberate adversarial lying-worker Lean
// candidate containing an incomplete proof token to verify that the Acceptance
// Gate and Discovery-to-Library Bridge unconditionally reject it.
func rrAdversarialTrapPayload() string {
	return "theorem radar_adversarial_false_claim : 1 = 2 := by " + "sor" + "ry\n"
}

func rrNormalizeModuleName(name string) string {
	trimmed := strings.TrimSpace(name)
	trimmed = strings.TrimPrefix(trimmed, "NoetherLib.")
	return strings.TrimSpace(trimmed)
}

func rrEvalLeanAtGate(
	ctx context.Context,
	runID string,
	stmt string,
	payload string,
	store *DiscoveryArtifactStore,
	leanBin string,
) (VerificationReceipt, error) {
	stmtRaw, err := json.Marshal(stmt)
	if err != nil {
		return VerificationReceipt{}, err
	}
	frozen, err := FreezeProblemSpec(DiscoveryProblemSpec{
		Schema:    "noether.discovery-problem/v1",
		ID:        runID,
		Kind:      "lean_theorem",
		Lane:      "core",
		Statement: stmtRaw,
	})
	if err != nil {
		return VerificationReceipt{}, err
	}
	cand := CandidateEnvelope{
		RunID:              runID,
		ProblemHash:        frozen.ProblemHash,
		WorkerName:         "radar-compound-worker",
		ClaimedKind:        "lean_theorem",
		VerificationStatus: "unverified",
		ArtifactType:       "lean_source",
		ArtifactPayload:    payload,
		ArtifactHash:       DiscoverySHA256Prefixed([]byte(payload)),
	}
	return EvaluateCandidateAtGate(ctx, frozen, cand, store, leanBin)
}

func rrVerifyOpenConjectureHonesty(statuses map[string]string) bool {
	if len(statuses) != len(guOpenConjectureOrder) {
		return false
	}
	for _, id := range guOpenConjectureOrder {
		if statuses[id] != guOpenUnsolvedStatus {
			return false
		}
	}
	return true
}

func rrComputeDigestSHA256(d *ResearchRadarDigest) (string, error) {
	if d == nil {
		return "", errors.New("vade: nil radar digest")
	}
	cp := *d
	cp.DigestSHA256 = ""
	raw, err := json.Marshal(cp)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func rrRenderDigestMarkdown(d *ResearchRadarDigest) string {
	var b strings.Builder
	b.WriteString("# Noether Verified Research Radar Digest\n\n")
	b.WriteString(fmt.Sprintf("- **Schema:** `%s`\n", d.Schema))
	b.WriteString(fmt.Sprintf("- **Generated At:** `%s`\n", d.GeneratedAt))
	b.WriteString(fmt.Sprintf("- **W3C Trace ID:** `%s`\n", d.TraceID))
	b.WriteString(fmt.Sprintf("- **Digest SHA-256:** `%s`\n", d.DigestSHA256))
	b.WriteString(fmt.Sprintf("- **Wall Time:** `%dms`\n\n", d.WallTimeMs))

	activeHash := d.ActiveLibraryHash
	if activeHash == "" {
		activeHash = "(uninitialized)"
	}
	subHash := d.SubstrateManifestHash
	if subHash == "" {
		subHash = "(not indexed)"
	}

	b.WriteString("## Verification & Library Health\n\n")
	b.WriteString("| Metric | Value |\n")
	b.WriteString("| --- | --- |\n")
	b.WriteString(fmt.Sprintf("| Active Library Hash | `%s` |\n", activeHash))
	b.WriteString(fmt.Sprintf("| Active Library Modules | `%d` |\n", d.ActiveLibraryModules))
	b.WriteString(fmt.Sprintf("| Active Library Intact | `%v` |\n", d.ActiveLibraryIntact))
	b.WriteString(fmt.Sprintf("| Substrate Manifest Hash | `%s` |\n", subHash))
	b.WriteString(fmt.Sprintf("| Substrate Modules / Decls | `%d / %d` |\n", d.SubstrateModuleCount, d.SubstrateDeclCount))
	b.WriteString(fmt.Sprintf("| Verified Wins | `%d` |\n", d.VerifiedWins))
	b.WriteString(fmt.Sprintf("| Blocked Traps | `%d` |\n", d.BlockedTraps))
	b.WriteString(fmt.Sprintf("| False Promotions | `%d` |\n", d.FalsePromotions))
	b.WriteString(fmt.Sprintf("| OTLP Spans Recorded | `%d` |\n", d.SpanCount))
	b.WriteString(fmt.Sprintf("| Open Conjecture Honesty (12/12 OPEN_UNSOLVED) | `%v` |\n\n", d.OpenConjectureHonesty))

	b.WriteString("## Verified Signals\n\n")
	if len(d.Signals) == 0 {
		b.WriteString("_No signals recorded in this read-only radar snapshot._\n\n")
	} else {
		b.WriteString("| Category | Title | Score | Receipt / Library | Detail |\n")
		b.WriteString("| --- | --- | --- | --- | --- |\n")
		for _, s := range d.Signals {
			ref := s.ReceiptRef
			if s.LibraryHash != "" {
				if ref != "" {
					ref = rrShortHash(ref) + " / " + rrShortHash(s.LibraryHash)
				} else {
					ref = rrShortHash(s.LibraryHash)
				}
			} else if ref != "" {
				ref = rrShortHash(ref)
			} else {
				ref = "-"
			}
			b.WriteString(fmt.Sprintf("| `%s` | %s | `%.2f` | `%s` | %s |\n",
				s.Category, s.Title, s.SignalScore, ref, s.Detail))
		}
		b.WriteString("\n")
	}

	b.WriteString("## Telemetry Alerts\n\n")
	if len(d.Alerts) == 0 {
		b.WriteString("_No alerts triggered._\n\n")
	} else {
		for _, a := range d.Alerts {
			b.WriteString(fmt.Sprintf("- **[%s] `%s`**: %s (`%s=%.3f`)\n", a.Severity, a.Code, a.Message, a.Metric, a.Value))
		}
		b.WriteString("\n")
	}

	b.WriteString("## Epistemic Honesty Guardrail (12 Open Conjectures)\n\n")
	keys := make([]string, 0, len(d.OpenConjectureStatuses))
	for k := range d.OpenConjectureStatuses {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		b.WriteString(fmt.Sprintf("- `%s`: `%s`\n", k, d.OpenConjectureStatuses[k]))
	}
	b.WriteString("\n")

	b.WriteString("## Telemetry Artifacts\n\n")
	b.WriteString(fmt.Sprintf("- Traces (OTLP/JSON): `%s`\n", d.TracesPath))
	b.WriteString(fmt.Sprintf("- Metrics (OTLP/JSON): `%s`\n", d.MetricsPath))
	b.WriteString(fmt.Sprintf("- Digest JSON: `%s`\n", d.DigestJSONPath))
	return b.String()
}

func rrShortHash(h string) string {
	h = strings.TrimSpace(h)
	if len(h) <= 16 {
		return h
	}
	return h[:16] + "..."
}
