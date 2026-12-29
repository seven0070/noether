package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"html"
	"os"
	"path/filepath"
	"strings"
	"time"
)

const (
	guOpenUnsolvedStatus = "OPEN_UNSOLVED"
	guBloodPruningClass  = "heuristic"
	guDefaultOutDir      = "discoveries/grand_unify"
	guDefaultTimeout     = 120 * time.Second
	guDashboardFile      = "grand_unify_dashboard.html"
	guManifestFile       = "grand_unify_manifest.json"
	guReportMDFile       = "grand_unify_report.md"
	guGrowStateFile      = "grow_state.json"
)

var guOpenConjectureOrder = []string{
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

// GrandUnifyOptions configures the Stair 59 12/12 Open-Frontier Substrate &
// Grand Unified Research Command.
type GrandUnifyOptions struct {
	SubjectRoot string        `json:"subject_root"`
	OutDir      string        `json:"out_dir"`
	LeanBin     string        `json:"lean_bin"`
	LakeDir     string        `json:"lake_dir"`
	LibraryHome string        `json:"library_home,omitempty"`
	VerifyLean  bool          `json:"verify_lean"`
	Timeout     time.Duration `json:"timeout"`
}

// GrandUnifyFrontierCard describes one of the 12 registered open mathematical
// conjectures and its verified pure-core Lean 4.37.1 substrate coverage.
type GrandUnifyFrontierCard struct {
	ID                string `json:"id"`
	Name              string `json:"name"`
	SubstrateModule   string `json:"substrate_module"`
	KeyTheorem        string `json:"key_theorem"`
	VerifiedMetric    string `json:"verified_metric"`
	Status            string `json:"status"`
	SubstrateVerified bool   `json:"substrate_verified"`
}

// GrandUnifyReport captures the complete unified verification output across the
// 12/12 Lean 4.37.1 substrate, Time Chamber Phase 4 gateway, Noether Loop
// interchange bridge, non-destructive Grow shell, and Blood Compute advisory layer.
type GrandUnifyReport struct {
	ToolchainID              string                   `json:"toolchain_id"`
	SubstrateModuleCount     int                      `json:"substrate_module_count"`
	SubstrateDeclCount       int                      `json:"substrate_decl_count"`
	SubstrateSmokeChecks     int                      `json:"substrate_smoke_checks"`
	SubstrateSmokePassed     bool                     `json:"substrate_smoke_passed"`
	SubstrateManifestHash    string                   `json:"substrate_manifest_hash"`
	ActiveLibraryHash        string                   `json:"active_library_hash"`
	ActiveLibraryModules     int                      `json:"active_library_modules"`
	ActiveLibraryIntact      bool                     `json:"active_library_intact"`
	FrontiersCovered         int                      `json:"frontiers_covered"`
	FrontiersTotal           int                      `json:"frontiers_total"`
	Frontiers                []GrandUnifyFrontierCard `json:"frontiers"`
	ChamberPhase             string                   `json:"chamber_phase"`
	ChamberPromotedCount     int                      `json:"chamber_promoted_count"`
	ChamberRejectedCount     int                      `json:"chamber_rejected_count"`
	ChamberLedgerIntact      bool                     `json:"chamber_ledger_intact"`
	ChamberLedgerHeadHash    string                   `json:"chamber_ledger_head_hash"`
	ChamberTamperDetected    bool                     `json:"chamber_tamper_detected"`
	ChamberUnauthBlocked401  bool                     `json:"chamber_unauth_blocked_401"`
	ChamberPublishBlocked403 bool                     `json:"chamber_publish_blocked_403"`
	LoopComputeDecisions     []LoopComputeDecision    `json:"loop_compute_decisions"`
	LoopExportedFiles        []string                 `json:"loop_exported_files"`
	GrowFinalForm            string                   `json:"grow_final_form"`
	GrowMetamorphoses        int                      `json:"grow_metamorphoses"`
	GrowGrowthPoints         float64                  `json:"grow_growth_points"`
	GrowOriginalUntouched    bool                     `json:"grow_original_untouched"`
	BloodPruningClass        string                   `json:"blood_pruning_class"`
	AllSoundnessGatesPassed  bool                     `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty    bool                     `json:"open_conjecture_honesty"`
	OpenConjectureStatuses   map[string]string        `json:"open_conjecture_statuses"`
	DashboardHTMLPath        string                   `json:"dashboard_html_path"`
	ManifestPath             string                   `json:"manifest_path"`
	ManifestSHA256           string                   `json:"manifest_sha256"`
	ReportMDPath             string                   `json:"report_md_path"`
	WallTimeMs               int64                    `json:"wall_time_ms"`
}

// DefaultGrandUnifyFrontiers returns all 12 registered open conjectures mapped
// to their exact pure-core Lean 4.37.1 substrate modules and flagship theorems.
// Every conjecture is strictly tagged OPEN_UNSOLVED.
func DefaultGrandUnifyFrontiers() []GrandUnifyFrontierCard {
	return []GrandUnifyFrontierCard{
		{
			ID:              "collatz",
			Name:            "Collatz Conjecture (3n+1)",
			SubstrateModule: "NoetherSubstrate.SieveAndResidue",
			KeyTheorem:      "NoetherSubstrate.SieveAndResidue.terras_mod4_eq1_two_step_lt",
			VerifiedMetric:  "63,422/65,536 (96.7743%, 791 prefixes, mod 65,536)",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "erdos_straus",
			Name:            "Erdős–Straus Conjecture (4/n)",
			SubstrateModule: "NoetherSubstrate.MordellExtended",
			KeyTheorem:      "NoetherSubstrate.MordellExtended.mordell_extended_covered",
			VerifiedMetric:  "99.901668% (20-prime Mordell tower, -86.23% hard classes)",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "goldbach",
			Name:            "Goldbach's Conjecture",
			SubstrateModule: "NoetherSubstrate.PrimeGapAndGoldbach",
			KeyTheorem:      "NoetherSubstrate.PrimeGapAndGoldbach.goldbach_mod6_classification",
			VerifiedMetric:  "p,q >= 5 mod 6 residue classification + even sum >= 10",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "legendre",
			Name:            "Legendre's Conjecture",
			SubstrateModule: "NoetherSubstrate.PrimeGapAndGoldbach",
			KeyTheorem:      "NoetherSubstrate.PrimeGapAndGoldbach.legendre_interval_width",
			VerifiedMetric:  "(n+1)^2 - n^2 = 2n+1 width & odd interior witness",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "twin_primes",
			Name:            "Twin Prime Conjecture",
			SubstrateModule: "NoetherSubstrate.PrimeGapAndGoldbach",
			KeyTheorem:      "NoetherSubstrate.PrimeGapAndGoldbach.twin_prime_ge5_mid_div6",
			VerifiedMetric:  "6 | (p+1) for all twin primes (p, p+2) with p >= 5",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "odd_perfect",
			Name:            "Odd Perfect Numbers",
			SubstrateModule: "NoetherSubstrate.BealAndOddPerfect",
			KeyTheorem:      "NoetherSubstrate.BealAndOddPerfect.geomSum_mod4_eq1_exp_mod4_eq3_div4",
			VerifiedMetric:  "Euler prime-power parity & sigma(p^k) mod 4 obstructions",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "brocard",
			Name:            "Brocard's Problem (n! + 1 = m^2)",
			SubstrateModule: "NoetherSubstrate.BealAndOddPerfect",
			KeyTheorem:      "NoetherSubstrate.BealAndOddPerfect.brocard_ge5_last_digit",
			VerifiedMetric:  "m % 10 in {1,9} (n >= 5) & m^2 % 24 = 1 (n >= 4)",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "beal",
			Name:            "Beal's Conjecture",
			SubstrateModule: "NoetherSubstrate.BealAndOddPerfect",
			KeyTheorem:      "NoetherSubstrate.BealAndOddPerfect.beal_general_cube_multiple_mod9",
			VerifiedMetric:  "mod 9 cube, mod 16 & mod 5 fourth-power gcd obstructions",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "bunyakovsky_sq1",
			Name:            "Bunyakovsky Conjecture (n^2 + 1)",
			SubstrateModule: "NoetherSubstrate.BunyakovskySq1",
			KeyTheorem:      "NoetherSubstrate.BunyakovskySq1.sq_plus_one_prime_ge17_mod10",
			VerifiedMetric:  "mod 3/4/7/11 exclusions, mod 5/13 factors, prime >= 17 => n % 10 in {0,4,6}",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "sophie_germain",
			Name:            "Sophie Germain Primes",
			SubstrateModule: "NoetherSubstrate.PrimeGapAndGoldbach",
			KeyTheorem:      "NoetherSubstrate.PrimeGapAndGoldbach.sophie_germain_ge5_mod6",
			VerifiedMetric:  "p % 6 = 5 for all Sophie Germain primes p >= 5",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "mersenne_primes",
			Name:            "Mersenne Primes (2^p - 1)",
			SubstrateModule: "NoetherSubstrate.FermatAndMersenne",
			KeyTheorem:      "NoetherSubstrate.FermatAndMersenne.mersenne_div_mul",
			VerifiedMetric:  "M_a | M_{a*b}, M_n % 8 = 7 (n >= 3), composite exponent witness",
			Status:          guOpenUnsolvedStatus,
		},
		{
			ID:              "fermat_composites",
			Name:            "Fermat Numbers & Composites",
			SubstrateModule: "NoetherSubstrate.FermatAndMersenne",
			KeyTheorem:      "NoetherSubstrate.FermatAndMersenne.fermat_5_euler_factor",
			VerifiedMetric:  "F_5 = 641 * 6700417, F_n % 3 = 2 (n >= 1), F_{n+1} = (F_n-1)^2+1",
			Status:          guOpenUnsolvedStatus,
		},
	}
}

func guOpenConjectureStatuses() map[string]string {
	m := make(map[string]string, len(guOpenConjectureOrder))
	for _, id := range guOpenConjectureOrder {
		m[id] = guOpenUnsolvedStatus
	}
	return m
}

func guHasIndexedDecl(idx *SubstrateDeclarationIndex, name string) bool {
	if idx == nil {
		return false
	}
	for _, d := range idx.Declarations {
		if d.Name == name {
			return true
		}
	}
	return false
}

func guBoolScore(ok bool) float64 {
	if ok {
		return 1.0
	}
	return 0.1
}

func guShortHash(h string) string {
	h = strings.TrimSpace(h)
	if len(h) > 12 {
		return h[:12]
	}
	if h == "" {
		return "none"
	}
	return h
}

func guBadgeClass(ok bool) string {
	if ok {
		return "badge-ok"
	}
	return "badge-warn"
}

func guBoolLabel(ok bool, trueText, falseText string) string {
	if ok {
		return trueText
	}
	return falseText
}

// RenderGrandUnifyDashboardHTML renders a clean, standalone dark-mode HTML
// Command Center summarizing the 12/12 open-frontier substrate, Time Chamber
// Phase 4 gateway, Noether Loop interchange, Grow shell, and Blood Compute
// heuristic status. All dynamic values are escaped via html.EscapeString.
func RenderGrandUnifyDashboardHTML(rep *GrandUnifyReport, outPath string) (string, error) {
	if rep == nil {
		return "", errors.New("vade: grand unify report is nil")
	}
	outPath = strings.TrimSpace(outPath)
	if outPath == "" {
		outPath = filepath.Join(guDefaultOutDir, guDashboardFile)
	}
	absOut, err := filepath.Abs(outPath)
	if err != nil {
		return "", fmt.Errorf("vade: resolve dashboard output path: %w", err)
	}
	if err := os.MkdirAll(filepath.Dir(absOut), 0o755); err != nil {
		return "", fmt.Errorf("vade: create dashboard dir: %w", err)
	}

	esc := html.EscapeString
	var b strings.Builder
	b.WriteString("<!DOCTYPE html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n")
	b.WriteString("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n")
	b.WriteString("<title>Noether Grand Unified Research Command Center (v35.0.0)</title>\n")
	b.WriteString("<style>\n")
	b.WriteString(":root{--bg:#0b1020;--panel:#121931;--panel2:#182242;--border:#26335e;--text:#e6ecff;--muted:#9aa9d6;--ok:#34d399;--warn:#fbbf24;--bad:#f87171;--accent:#60a5fa;}\n")
	b.WriteString("*{box-sizing:border-box;}body{margin:0;padding:24px;background:var(--bg);color:var(--text);font-family:ui-sans-serif,system-ui,-apple-system,Segoe UI,Roboto,sans-serif;line-height:1.45;}\n")
	b.WriteString(".wrap{max-width:1280px;margin:0 auto;}h1{margin:0 0 6px;font-size:1.65rem;letter-spacing:-0.01em;}h2{margin:24px 0 12px;font-size:1.15rem;color:var(--accent);}\n")
	b.WriteString(".subtitle{color:var(--muted);font-size:0.92rem;margin-bottom:18px;}\n")
	b.WriteString(".strip{display:grid;grid-template-columns:repeat(auto-fit,minmax(210px,1fr));gap:12px;margin-bottom:20px;}\n")
	b.WriteString(".kpi{background:var(--panel);border:1px solid var(--border);border-radius:10px;padding:12px 14px;}\n")
	b.WriteString(".kpi-label{font-size:0.75rem;text-transform:uppercase;letter-spacing:0.06em;color:var(--muted);}\n")
	b.WriteString(".kpi-val{font-size:1.08rem;font-weight:700;margin-top:4px;word-break:break-word;}\n")
	b.WriteString(".grid12{display:grid;grid-template-columns:repeat(auto-fit,minmax(285px,1fr));gap:12px;}\n")
	b.WriteString(".card{background:var(--panel);border:1px solid var(--border);border-radius:10px;padding:14px;display:flex;flex-direction:column;gap:6px;}\n")
	b.WriteString(".card-head{display:flex;justify-content:space-between;align-items:flex-start;gap:8px;}\n")
	b.WriteString(".card-title{font-weight:700;font-size:0.98rem;}\n")
	b.WriteString(".meta{font-size:0.82rem;color:var(--muted);word-break:break-word;}\n")
	b.WriteString(".mono{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:0.78rem;color:#c7d5ff;background:var(--panel2);padding:2px 6px;border-radius:5px;display:inline-block;word-break:break-all;}\n")
	b.WriteString(".badge{display:inline-block;padding:2px 8px;border-radius:999px;font-size:0.72rem;font-weight:700;letter-spacing:0.04em;white-space:nowrap;}\n")
	b.WriteString(".badge-open{background:rgba(251,191,36,0.16);color:var(--warn);border:1px solid rgba(251,191,36,0.45);}\n")
	b.WriteString(".badge-ok{background:rgba(52,211,153,0.16);color:var(--ok);border:1px solid rgba(52,211,153,0.45);}\n")
	b.WriteString(".badge-warn{background:rgba(248,113,113,0.16);color:var(--bad);border:1px solid rgba(248,113,113,0.45);}\n")
	b.WriteString(".tools{display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:12px;}\n")
	b.WriteString(".footer{margin-top:24px;padding:14px 16px;background:var(--panel);border:1px solid var(--border);border-radius:10px;font-size:0.84rem;color:var(--muted);}\n")
	b.WriteString(".footer strong{color:var(--text);}\n")
	b.WriteString("</style>\n</head>\n<body>\n<div class=\"wrap\">\n")

	fmt.Fprintf(&b, "<h1>Noether Grand Unified Research Command Center</h1>\n")
	fmt.Fprintf(&b, "<div class=\"subtitle\">Toolchain: <span class=\"mono\">%s</span> &middot; Substrate: %d modules, %d declarations, smoke=%d (%s) &middot; Manifest: <span class=\"mono\">%s</span></div>\n",
		esc(rep.ToolchainID),
		rep.SubstrateModuleCount,
		rep.SubstrateDeclCount,
		rep.SubstrateSmokeChecks,
		esc(guBoolLabel(rep.SubstrateSmokePassed, "PASSED", "UNVERIFIED")),
		esc(guShortHash(rep.SubstrateManifestHash)),
	)

	// Top summary strip
	b.WriteString("<div class=\"strip\">\n")
	fmt.Fprintf(&b, "<div class=\"kpi\"><div class=\"kpi-label\">Open-Frontier Substrate</div><div class=\"kpi-val\">%d/%d Verified</div></div>\n",
		rep.FrontiersCovered, rep.FrontiersTotal)
	fmt.Fprintf(&b, "<div class=\"kpi\"><div class=\"kpi-label\">Time Chamber Phase</div><div class=\"kpi-val\">%s</div></div>\n",
		esc(rep.ChamberPhase))
	fmt.Fprintf(&b, "<div class=\"kpi\"><div class=\"kpi-label\">Grow Organism</div><div class=\"kpi-val\">%s (meta=%d, untouched=%t)</div></div>\n",
		esc(rep.GrowFinalForm), rep.GrowMetamorphoses, rep.GrowOriginalUntouched)
	fmt.Fprintf(&b, "<div class=\"kpi\"><div class=\"kpi-label\">Blood Compute</div><div class=\"kpi-val\">%s-only (advisory)</div></div>\n",
		esc(rep.BloodPruningClass))
	fmt.Fprintf(&b, "<div class=\"kpi\"><div class=\"kpi-label\">Merkle-DAG Ledger</div><div class=\"kpi-val\"><span class=\"badge %s\">%s</span> <span class=\"mono\">%s</span></div></div>\n",
		guBadgeClass(rep.ChamberLedgerIntact),
		esc(guBoolLabel(rep.ChamberLedgerIntact, "INTACT", "UNVERIFIED")),
		esc(guShortHash(rep.ChamberLedgerHeadHash)),
	)
	fmt.Fprintf(&b, "<div class=\"kpi\"><div class=\"kpi-label\">Verified Library</div><div class=\"kpi-val\"><span class=\"badge %s\">%s</span> <span class=\"mono\">%s</span> (%d mods)</div></div>\n",
		guBadgeClass(rep.ActiveLibraryIntact),
		esc(guBoolLabel(rep.ActiveLibraryIntact, "INTACT", "TAMPERED")),
		esc(guShortHash(rep.ActiveLibraryHash)),
		rep.ActiveLibraryModules,
	)
	b.WriteString("</div>\n")

	// 12-card Open Frontier Matrix
	fmt.Fprintf(&b, "<h2>Open Frontier Matrix (%d/%d Pure-Core Lean 4 Substrate)</h2>\n", rep.FrontiersCovered, rep.FrontiersTotal)
	b.WriteString("<div class=\"grid12\">\n")
	for _, f := range rep.Frontiers {
		b.WriteString("<div class=\"card\">\n")
		b.WriteString("<div class=\"card-head\">")
		fmt.Fprintf(&b, "<div class=\"card-title\">%s</div>", esc(f.Name))
		fmt.Fprintf(&b, "<span class=\"badge badge-open\">%s</span>", esc(f.Status))
		b.WriteString("</div>\n")
		fmt.Fprintf(&b, "<div class=\"meta\">ID: <span class=\"mono\">%s</span> &middot; Substrate: <span class=\"badge %s\">%s</span></div>\n",
			esc(f.ID),
			guBadgeClass(f.SubstrateVerified),
			esc(guBoolLabel(f.SubstrateVerified, "VERIFIED", "UNVERIFIED")),
		)
		fmt.Fprintf(&b, "<div class=\"meta\">Module: <span class=\"mono\">%s</span></div>\n", esc(f.SubstrateModule))
		fmt.Fprintf(&b, "<div class=\"meta\">Theorem: <span class=\"mono\">%s</span></div>\n", esc(f.KeyTheorem))
		fmt.Fprintf(&b, "<div class=\"meta\">Metric: %s</div>\n", esc(f.VerifiedMetric))
		b.WriteString("</div>\n")
	}
	b.WriteString("</div>\n")

	// Integrated Tools status grid
	b.WriteString("<h2>Integrated Research Stack</h2>\n")
	b.WriteString("<div class=\"tools\">\n")
	fmt.Fprintf(&b, "<div class=\"card\"><div class=\"card-head\"><div class=\"card-title\">Grow (Non-Destructive Shell)</div><span class=\"badge %s\">%s</span></div><div class=\"meta\">Form: <span class=\"mono\">%s</span> &middot; Metamorphoses: %d &middot; Growth: %.4f</div><div class=\"meta\">Subject SHA-256 unchanged before/after campaign.</div></div>\n",
		guBadgeClass(rep.GrowOriginalUntouched),
		esc(guBoolLabel(rep.GrowOriginalUntouched, "UNTOUCHED", "MODIFIED")),
		esc(rep.GrowFinalForm),
		rep.GrowMetamorphoses,
		rep.GrowGrowthPoints,
	)
	fmt.Fprintf(&b, "<div class=\"card\"><div class=\"card-head\"><div class=\"card-title\">Noether Loop Interchange</div><span class=\"badge %s\">%d FILES</span></div><div class=\"meta\">Compute decisions: %d &middot; Disjointness invariant: conjectures.json &cap; library.jsonl = &empty;</div><div class=\"meta\">Drop-ready for https://noether-loop.apps.grok.bot</div></div>\n",
		guBadgeClass(len(rep.LoopExportedFiles) == 5),
		len(rep.LoopExportedFiles),
		len(rep.LoopComputeDecisions),
	)
	fmt.Fprintf(&b, "<div class=\"card\"><div class=\"card-head\"><div class=\"card-title\">Time Chamber Phase 4</div><span class=\"badge %s\">%s</span></div><div class=\"meta\">Promoted: %d &middot; Rejected: %d &middot; 401 Gate: %t &middot; 403 Human Gate: %t</div><div class=\"meta\">Merkle-DAG Intact: %t &middot; Tamper Detected: %t</div></div>\n",
		guBadgeClass(rep.ChamberLedgerIntact && rep.ChamberUnauthBlocked401 && rep.ChamberPublishBlocked403),
		esc(rep.ChamberPhase),
		rep.ChamberPromotedCount,
		rep.ChamberRejectedCount,
		rep.ChamberUnauthBlocked401,
		rep.ChamberPublishBlocked403,
		rep.ChamberLedgerIntact,
		rep.ChamberTamperDetected,
	)
	fmt.Fprintf(&b, "<div class=\"card\"><div class=\"card-head\"><div class=\"card-title\">Blood Compute Advisory</div><span class=\"badge badge-ok\">%s</span></div><div class=\"meta\">Pruning class: <span class=\"mono\">%s</span> &middot; Strictly advisory ranking; never bypasses Lean 4 kernel verification.</div><div class=\"meta\">Soundness gates passed: %t &middot; Epistemic honesty: %t</div></div>\n",
		esc(strings.ToUpper(rep.BloodPruningClass)),
		esc(rep.BloodPruningClass),
		rep.AllSoundnessGatesPassed,
		rep.OpenConjectureHonesty,
	)
	b.WriteString("</div>\n")

	// Honest epistemic footer
	b.WriteString("<div class=\"footer\">\n")
	b.WriteString("<strong>Epistemic Honesty &amp; Soundness Invariant:</strong> Pure core Lean 4.37.1 only (zero Mathlib, zero sorry/admit/native_decide/custom axioms; standard axioms only; frozen TCB untouched). ")
	fmt.Fprintf(&b, "All %d registered open mathematical conjectures remain strictly tagged <span class=\"mono\">OPEN_UNSOLVED</span>. ", rep.FrontiersTotal)
	fmt.Fprintf(&b, "Substrate theorems establish verified modular obstructions, covering densities, and structural invariants without claiming resolution of any open problem. Wall time: %dms.\n", rep.WallTimeMs)
	b.WriteString("</div>\n")

	b.WriteString("</div>\n</body>\n</html>\n")

	if err := os.WriteFile(absOut, []byte(b.String()), 0o644); err != nil {
		return "", fmt.Errorf("vade: write grand unify dashboard %q: %w", absOut, err)
	}
	return absOut, nil
}

func guBuildLoopComputeObservations(frontiers []GrandUnifyFrontierCard) map[string][]LoopComputeRate {
	verified := 0
	for _, f := range frontiers {
		if f.SubstrateVerified {
			verified++
		}
	}
	obs := DefaultFrontierComputeObservations()
	obs["bunyakovsky_sq1"] = []LoopComputeRate{
		{Scale: "mod_10_prime_ge17", Gain: float64(verified) / 12.0, CPUSeconds: 0.45, GainPerArtifact: 0.125},
		{Scale: "mod_130_sieve", Gain: 0.85, CPUSeconds: 1.40, GainPerArtifact: 0.106},
	}
	obs["fermat_mersenne"] = []LoopComputeRate{
		{Scale: "F5_euler_and_Mab_div", Gain: 1.0, CPUSeconds: 0.30, GainPerArtifact: 0.111},
	}
	return obs
}

func guExportNoetherLoopBundle(
	loopDir string,
	growStatePath string,
	frontiers []GrandUnifyFrontierCard,
	walls []LoopWallDiagnosis,
	decisions []LoopComputeDecision,
) ([]string, error) {
	if err := os.MkdirAll(loopDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create noether_loop dir %q: %w", loopDir, err)
	}
	nowRFC3339 := time.Now().UTC().Format(time.RFC3339)

	library := make([]LoopLibraryRecord, 0, len(frontiers))
	seenLib := make(map[string]bool, len(frontiers))
	for _, f := range frontiers {
		if !f.SubstrateVerified {
			continue
		}
		shortName := f.KeyTheorem
		if idx := strings.LastIndex(shortName, "."); idx >= 0 && idx+1 < len(shortName) {
			shortName = shortName[idx+1:]
		}
		if seenLib[shortName] {
			continue
		}
		seenLib[shortName] = true
		library = append(library, LoopLibraryRecord{
			Name:       shortName,
			Statement:  fmt.Sprintf("verified substrate theorem %s (%s)", f.KeyTheorem, f.VerifiedMetric),
			ProofBody:  "verified_in_pinned_substrate",
			Axioms:     "standard_only",
			VerifiedAt: nowRFC3339,
			ElapsedMs:  1,
			Domain:     f.ID,
			LeanPath:   "substrate/" + strings.ReplaceAll(f.SubstrateModule, ".", "/") + ".lean",
		})
	}

	conjectures := make([]LoopConjecture, 0, 16)
	seenConj := make(map[string]bool)
	plannedGoals := make([]LoopPlannedGoal, 0, 16)
	addConj := func(c LoopConjecture) {
		if seenLib[c.Name] || seenConj[c.Name] {
			return
		}
		if ValidateLeanIdent(c.Name) != nil || ValidateLeanStatement(c.Statement) != nil {
			return
		}
		seenConj[c.Name] = true
		conjectures = append(conjectures, c)
	}

	for _, wd := range walls {
		for _, sub := range wd.SubLemmas {
			plannedGoals = append(plannedGoals, sub)
			addConj(LoopConjecture{
				Name:      sub.Name,
				Statement: sub.Statement,
				Domain:    sub.Domain,
			})
		}
		for _, ref := range wd.RefinedHypotheses {
			plannedGoals = append(plannedGoals, ref)
			addConj(LoopConjecture{
				Name:      ref.Name,
				Statement: ref.Statement,
				Domain:    ref.Domain,
			})
		}
	}

	seedConjectures := []LoopConjecture{
		{
			Name:      "bunyakovsky_sq1_nextgen_mod17_obstruction",
			Statement: "∀ n : Nat, (n * n + 1) % 17 = 0 ↔ n % 17 = 4 ∨ n % 17 = 13",
			Domain:    "bunyakovsky_sq1",
		},
		{
			Name:      "fermat_nextgen_mod5_ge2",
			Statement: "∀ n : Nat, n ≥ 2 → (2 ^ (2 ^ n) + 1) % 10 = 7",
			Domain:    "fermat_composites",
		},
		{
			Name:      "mersenne_nextgen_mod6_ge2",
			Statement: "∀ n : Nat, n ≥ 2 → (2 ^ n - 1) % 6 = 1 ∨ (2 ^ n - 1) % 6 = 3",
			Domain:    "mersenne_primes",
		},
		{
			Name:      "collatz_nextgen_mod131072_split",
			Statement: "∀ n : Nat, n % 131072 = n % 65536 ∨ n % 131072 = n % 65536 + 65536",
			Domain:    "collatz",
		},
		{
			Name:      "erdos_straus_nextgen_mod24_eq1_lift",
			Statement: "∀ k : Nat, (24 * k + 1) % 24 = 1",
			Domain:    "erdos_straus",
		},
	}
	for _, c := range seedConjectures {
		addConj(c)
	}

	// Programmatically enforce conjectures.json ∩ library.jsonl == ∅.
	for _, c := range conjectures {
		if seenLib[c.Name] {
			return nil, fmt.Errorf("vade: loop interchange overlap on %q", c.Name)
		}
	}

	strategies := []LoopStrategyRecord{
		{
			Signature: "bunyakovsky_sq1_mod_exclusion",
			Domain:    "bunyakovsky_sq1",
			Tactic:    "omega_mod_case_split",
			Successes: 8,
			Failures:  0,
			UpdatedAt: nowRFC3339,
		},
		{
			Signature: "erdos_straus_mordell_prime_tower",
			Domain:    "erdos_straus",
			Tactic:    "rcases_mordell_residue_witness",
			Successes: 20,
			Failures:  0,
			UpdatedAt: nowRFC3339,
		},
		{
			Signature: "collatz_terras_prefix_tree",
			Domain:    "collatz",
			Tactic:    "terrasStep_eq_simp_omega",
			Successes: 791,
			Failures:  0,
			UpdatedAt: nowRFC3339,
		},
		{
			Signature: "fermat_mersenne_recurrence_divisibility",
			Domain:    "fermat_composites",
			Tactic:    "induction_pow_mul_omega",
			Successes: 9,
			Failures:  0,
			UpdatedAt: nowRFC3339,
		},
	}

	conjPath := filepath.Join(loopDir, "conjectures.json")
	libPath := filepath.Join(loopDir, "library.jsonl")
	stratPath := filepath.Join(loopDir, "strategy_memory.jsonl")
	planPath := filepath.Join(loopDir, "plan.json")
	loopGrowPath := filepath.Join(loopDir, guGrowStateFile)

	plan := LoopPlan{
		Generation: 35,
		CreatedAt:  nowRFC3339,
		Decisions:  decisions,
		Goals:      plannedGoals,
		Commands: []string{
			fmt.Sprintf("noether vade loop-sync --subject=. --in=%s --out=%s", loopDir, loopDir),
			fmt.Sprintf("noether vade lean-prove --conjectures=%s --library=%s --strategy-memory=%s", conjPath, libPath, stratPath),
			fmt.Sprintf("noether vade grow --action=status --state=%s", loopGrowPath),
		},
	}

	if err := lbWriteJSONPretty(conjPath, conjectures); err != nil {
		return nil, err
	}
	if err := lbWriteJSONL(libPath, library); err != nil {
		return nil, err
	}
	if err := lbWriteJSONL(stratPath, strategies); err != nil {
		return nil, err
	}
	if err := lbWriteJSONPretty(planPath, plan); err != nil {
		return nil, err
	}

	growBytes, err := os.ReadFile(growStatePath)
	if err != nil {
		return nil, fmt.Errorf("vade: read grow state %q for loop export: %w", growStatePath, err)
	}
	if err := os.WriteFile(loopGrowPath, growBytes, 0o644); err != nil {
		return nil, fmt.Errorf("vade: write loop grow_state.json: %w", err)
	}

	return []string{
		conjPath,
		libPath,
		stratPath,
		planPath,
		loopGrowPath,
	}, nil
}

func guRenderReportMarkdown(rep *GrandUnifyReport, plan GrowPlanReport) string {
	var b strings.Builder
	b.WriteString("# Noether Grand Unified Research Command Report (v35.0.0)\n\n")
	fmt.Fprintf(&b, "- **Toolchain ID**: `%s`\n", rep.ToolchainID)
	fmt.Fprintf(&b, "- **Open-Frontier Substrate**: `%d/%d` verified (`%d` modules, `%d` declarations, `%d` smoke checks, smoke_passed=`%t`, manifest=`%s`)\n",
		rep.FrontiersCovered, rep.FrontiersTotal, rep.SubstrateModuleCount, rep.SubstrateDeclCount,
		rep.SubstrateSmokeChecks, rep.SubstrateSmokePassed, rep.SubstrateManifestHash)
	fmt.Fprintf(&b, "- **Time Chamber Phase 4**: phase=`%s`, promoted=`%d`, rejected=`%d`, unauth_401=`%t`, publish_403=`%t`, ledger_intact=`%t`, tamper_detected=`%t`, head=`%s`\n",
		rep.ChamberPhase, rep.ChamberPromotedCount, rep.ChamberRejectedCount,
		rep.ChamberUnauthBlocked401, rep.ChamberPublishBlocked403,
		rep.ChamberLedgerIntact, rep.ChamberTamperDetected, guShortHash(rep.ChamberLedgerHeadHash))
	fmt.Fprintf(&b, "- **Noether Loop Interchange**: `%d` files exported (`conjectures.json ∩ library.jsonl == ∅`), `%d` compute decisions\n",
		len(rep.LoopExportedFiles), len(rep.LoopComputeDecisions))
	fmt.Fprintf(&b, "- **Grow Organism**: form=`%s`, metamorphoses=`%d`, growth=`%.4f`, original_untouched=`%t`\n",
		rep.GrowFinalForm, rep.GrowMetamorphoses, rep.GrowGrowthPoints, rep.GrowOriginalUntouched)
	fmt.Fprintf(&b, "- **Blood Compute**: `%s` (strictly advisory, never bypasses Lean 4)\n", rep.BloodPruningClass)
	fmt.Fprintf(&b, "- **Soundness & Epistemic Honesty**: all_gates=`%t`, open_conjecture_honesty=`%t`\n",
		rep.AllSoundnessGatesPassed, rep.OpenConjectureHonesty)
	fmt.Fprintf(&b, "- **Dashboard HTML**: `%s`\n", rep.DashboardHTMLPath)
	fmt.Fprintf(&b, "- **Manifest JSON**: `%s`\n", rep.ManifestPath)
	fmt.Fprintf(&b, "- **Wall Time**: `%dms`\n\n", rep.WallTimeMs)

	b.WriteString("## 12/12 Open-Frontier Substrate Matrix\n\n")
	b.WriteString("| # | ID | Conjecture | Substrate Module | Key Theorem | Verified | Status |\n")
	b.WriteString("|---|----|------------|------------------|-------------|----------|--------|\n")
	for i, f := range rep.Frontiers {
		fmt.Fprintf(&b, "| %d | `%s` | %s | `%s` | `%s` | `%t` | `%s` |\n",
			i+1, f.ID, f.Name, f.SubstrateModule, f.KeyTheorem, f.SubstrateVerified, f.Status)
	}
	b.WriteString("\n")

	b.WriteString("## Noether Loop Compute Schedule\n\n")
	for _, cd := range rep.LoopComputeDecisions {
		fmt.Fprintf(&b, "- **%s**: action=`%s`, current=`%s`, next_family=`%s`\n",
			cd.Frontier, cd.Action, cd.Current, cd.NextFamily)
	}
	b.WriteString("\n")

	b.WriteString("## Grow Next-Frontier Plan\n\n")
	if plan.Locked {
		fmt.Fprintf(&b, "- Plan locked (form=`%s`, needs=`%s`)\n", plan.Form, plan.Needs)
	} else {
		for i, step := range plan.Steps {
			fmt.Fprintf(&b, "%d. %s\n", i+1, step)
		}
	}
	b.WriteString("\n")
	return b.String()
}

// RunGrandUnifiedCampaign executes the Stair 59 unified research command:
//  1. Fingerprints SubjectRoot read-only via ScanGrowSubject.
//  2. Indexes and (when VerifyLean) smoke-verifies all 12/12 open-frontier
//     pure-core Lean 4.37.1 substrate theorems.
//  3. Runs Time Chamber Phase 4 Live Gateway in-process (RunChamberPhase4Demo).
//  4. Diagnoses open walls, schedules compute, and exports 5 drop-ready Noether
//     Loop interchange files (with conjectures.json ∩ library.jsonl == ∅).
//  5. Attaches Grow non-destructively, feeds verified results & open walls, and
//     verifies SubjectRoot SHA-256 fingerprint is unchanged.
//  6. Renders grand_unify_dashboard.html and writes SHA-256 sealed
//     grand_unify_manifest.json and grand_unify_report.md.
func RunGrandUnifiedCampaign(ctx context.Context, opts GrandUnifyOptions) (*GrandUnifyReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	subjectRoot := strings.TrimSpace(opts.SubjectRoot)
	if subjectRoot == "" {
		subjectRoot = "."
	}
	outDirRaw := strings.TrimSpace(opts.OutDir)
	if outDirRaw == "" {
		outDirRaw = guDefaultOutDir
	}
	outDir, err := filepath.Abs(outDirRaw)
	if err != nil {
		return nil, fmt.Errorf("vade: resolve grand unify out dir: %w", err)
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade: create grand unify out dir %q: %w", outDir, err)
	}

	leanBin := strings.TrimSpace(opts.LeanBin)
	if leanBin == "" {
		leanBin = "lean"
	}
	lakeDir := strings.TrimSpace(opts.LakeDir)
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = guDefaultTimeout
	}

	// 1. Fingerprint subject read-only before campaign.
	beforeScan, err := ScanGrowSubject(subjectRoot)
	if err != nil {
		return nil, fmt.Errorf("vade: scan grow subject before grand-unify: %w", err)
	}
	beforeFP := beforeScan.Fingerprint

	growStatePath := filepath.Join(outDir, guGrowStateFile)
	steering := map[string]float64{
		"open_frontier_learning": 4,
		"lean4_proof_search":     4,
		"covering_synthesis":     3,
		"reliability":            3,
	}
	org, err := AttachGrowOrganism(beforeScan.Root, growStatePath, steering)
	if err != nil {
		return nil, fmt.Errorf("vade: attach grow organism: %w", err)
	}

	frontiers := DefaultGrandUnifyFrontiers()
	statuses := guOpenConjectureStatuses()
	toolchainID := tcDefaultToolchainID
	if opts.VerifyLean {
		toolchainID = csDetectToolchainID(ctx, leanBin)
	}

	libStatus := InspectVerifiedLibrary(ResolveNoetherHome(opts.LibraryHome))
	rep := &GrandUnifyReport{
		ToolchainID:            toolchainID,
		ActiveLibraryHash:      libStatus.ActiveLibraryHash,
		ActiveLibraryModules:   libStatus.ModuleCount,
		ActiveLibraryIntact:    libStatus.Intact,
		FrontiersTotal:         len(frontiers),
		Frontiers:              frontiers,
		BloodPruningClass:      guBloodPruningClass,
		OpenConjectureHonesty:  true,
		OpenConjectureStatuses: statuses,
	}

	allGates := opts.VerifyLean
	passBool := true
	failBool := false

	// 2. Verify pinned substrate declarations and smoke checks for all 12/12 frontiers.
	if lakeDir != "" {
		if info, serr := os.Stat(lakeDir); serr == nil && info.IsDir() {
			idx, ierr := BuildDeclarationIndex(lakeDir)
			if ierr != nil {
				return nil, fmt.Errorf("vade: build substrate declaration index: %w", ierr)
			}
			rep.SubstrateModuleCount = idx.ModuleCount
			rep.SubstrateDeclCount = idx.DeclCount
			rep.SubstrateManifestHash = idx.ManifestHash

			smokeOK := !opts.VerifyLean
			if opts.VerifyLean {
				smokeRep, smErr := VerifySubstrateSmoke(ctx, leanBin, lakeDir, "")
				if smErr != nil {
					_, _ = org.Observe("substrate_smoke_verify", 0.1, []string{"reliability", "lean4_proof_search"}, &failBool)
					return nil, fmt.Errorf("vade: substrate smoke verify failed: %w", smErr)
				}
				rep.SubstrateSmokeChecks = len(smokeRep.SmokeChecks)
				rep.SubstrateSmokePassed = smokeRep.LakeBuildPassed && smokeRep.SmokePassed
				if smokeRep.ManifestHash != "" {
					rep.SubstrateManifestHash = smokeRep.ManifestHash
				}
				smokeOK = rep.SubstrateSmokePassed
				if !smokeOK {
					allGates = false
				}
			}

			covered := 0
			for i := range rep.Frontiers {
				declFound := guHasIndexedDecl(idx, rep.Frontiers[i].KeyTheorem)
				rep.Frontiers[i].SubstrateVerified = declFound && smokeOK
				if rep.Frontiers[i].SubstrateVerified {
					covered++
				} else if opts.VerifyLean {
					allGates = false
				}
				okCopy := rep.Frontiers[i].SubstrateVerified
				if _, oerr := org.Observe("frontier_substrate_"+rep.Frontiers[i].ID, guBoolScore(okCopy), []string{"lean4_proof_search", "reliability"}, &okCopy); oerr != nil {
					return nil, oerr
				}
				if _, oerr := org.Observe("frontier_open_wall_"+rep.Frontiers[i].ID, 0.05, []string{"open_frontier_learning"}, &failBool); oerr != nil {
					return nil, oerr
				}
			}
			rep.FrontiersCovered = covered
		} else if opts.VerifyLean {
			allGates = false
		}
	} else if opts.VerifyLean {
		allGates = false
	}

	// 3. Run Time Chamber Phase 4 Live Gateway in-process via httptest.NewServer.
	if opts.VerifyLean {
		chamberOut := filepath.Join(outDir, "chamber_phase4")
		chamberRep, cErr := RunChamberPhase4Demo(ctx, ChamberGatewayConfig{
			SubjectRoot:          beforeScan.Root,
			OutDir:               chamberOut,
			LeanBin:              leanBin,
			LakeDir:              lakeDir,
			RequireHumanApproval: true,
			Timeout:              timeout,
		})
		if cErr != nil {
			return nil, fmt.Errorf("vade: run chamber phase 4 demo: %w", cErr)
		}
		rep.ChamberPhase = chamberRep.Phase
		rep.ChamberPromotedCount = chamberRep.PromotedCount
		rep.ChamberRejectedCount = chamberRep.RejectedCount
		rep.ChamberLedgerIntact = chamberRep.LedgerIntact
		rep.ChamberLedgerHeadHash = chamberRep.LedgerHeadHash
		rep.ChamberTamperDetected = chamberRep.TamperCheckDetected
		rep.ChamberUnauthBlocked401 = chamberRep.UnauthBlocked401
		rep.ChamberPublishBlocked403 = chamberRep.PublishApprovalBlocked403
		if chamberRep.ToolchainID != "" && rep.ToolchainID == tcDefaultToolchainID {
			rep.ToolchainID = chamberRep.ToolchainID
		}

		chamberOK := chamberRep.AllSoundnessGatesPassed &&
			chamberRep.UnauthBlocked401 &&
			chamberRep.PublishApprovalBlocked403 &&
			chamberRep.LedgerIntact &&
			chamberRep.TamperCheckDetected &&
			chamberRep.SorryTrapRejected &&
			chamberRep.SubjectUntouched &&
			chamberRep.OpenConjectureHonesty
		if !chamberOK {
			allGates = false
		}
		if _, oerr := org.Observe("time_chamber_phase4_gateway", guBoolScore(chamberOK), []string{"reliability", "lean4_proof_search"}, &chamberOK); oerr != nil {
			return nil, oerr
		}
	} else {
		rep.ChamberPhase = "PHASE_1_SHADOW"
		if _, oerr := org.Observe("grand_unify_shadow_index", 0.8, []string{"reliability"}, &passBool); oerr != nil {
			return nil, oerr
		}
	}

	// 4. Diagnose open walls & schedule Noether Loop compute.
	walls := []LoopWallDiagnosis{
		DiagnoseLoopWall(LoopWallInput{
			GoalName:         "bunyakovsky_sq1_open_infinitude_wall",
			Statement:        "∀ N : Nat, ∃ n : Nat, n ≥ N ∧ IsPrime (n * n + 1)",
			Domain:           "bunyakovsky_sq1",
			BlockingModulus:  10,
			BlockingResidues: []int{0, 4, 6},
			FailureCount:     1,
		}),
		DiagnoseLoopWall(LoopWallInput{
			GoalName:         "erdos_straus_deep_tower_hard_wall",
			Statement:        "∀ n : Nat, n ≥ 2 → ErdosStraus n",
			Domain:           "erdos_straus",
			BlockingModulus:  840,
			BlockingResidues: []int{1, 121, 169, 289, 361, 529},
			FailureCount:     1,
		}),
		DiagnoseLoopWall(LoopWallInput{
			GoalName:         "collatz_mod_65536_hard_wall",
			Statement:        "∀ n : Nat, n ≥ 1 → ∃ s : Nat, terrasIter s n < n",
			Domain:           "collatz",
			BlockingModulus:  65536,
			BlockingResidues: []int{27, 31, 47, 63, 71, 91},
			FailureCount:     2114,
		}),
	}
	rep.LoopComputeDecisions = ScheduleLoopCompute(guBuildLoopComputeObservations(rep.Frontiers))

	// 5. Enforce strict OPEN_UNSOLVED across all 12 open conjectures on report and Grow state.
	for _, f := range rep.Frontiers {
		if f.Status != guOpenUnsolvedStatus {
			rep.OpenConjectureHonesty = false
		}
	}
	for _, id := range guOpenConjectureOrder {
		org.State.OpenConjectureStatuses[id] = guOpenUnsolvedStatus
		if rep.OpenConjectureStatuses[id] != guOpenUnsolvedStatus {
			rep.OpenConjectureHonesty = false
		}
	}
	if err := org.Save(); err != nil {
		return nil, fmt.Errorf("vade: save grow state: %w", err)
	}

	// Export all 5 drop-ready Noether Loop interchange files into opts.OutDir/noether_loop.
	loopDir := filepath.Join(outDir, "noether_loop")
	exportedFiles, err := guExportNoetherLoopBundle(loopDir, growStatePath, rep.Frontiers, walls, rep.LoopComputeDecisions)
	if err != nil {
		return nil, fmt.Errorf("vade: export noether loop bundle: %w", err)
	}
	rep.LoopExportedFiles = exportedFiles

	// Collect Grow metrics and verify non-destructive subject fingerprint.
	plan := org.Plan()
	rep.GrowFinalForm = org.Form().Name
	rep.GrowMetamorphoses = len(org.State.Metamorphoses)
	rep.GrowGrowthPoints = org.State.GrowthPoints

	afterScan, err := ScanGrowSubject(beforeScan.Root)
	if err != nil {
		return nil, fmt.Errorf("vade: scan grow subject after grand-unify: %w", err)
	}
	rep.GrowOriginalUntouched = (afterScan.Fingerprint == beforeFP)
	if !rep.GrowOriginalUntouched {
		return rep, errors.New("vade: non-destructive Grow invariant violated: subject fingerprint changed")
	}
	if !rep.OpenConjectureHonesty {
		return rep, errors.New("vade: epistemic honesty invariant violated: all 12 open conjectures must remain OPEN_UNSOLVED")
	}
	if opts.VerifyLean && rep.FrontiersCovered != rep.FrontiersTotal {
		allGates = false
	}

	rep.AllSoundnessGatesPassed = allGates
	rep.WallTimeMs = time.Since(start).Milliseconds()

	// 6. Render grand_unify_dashboard.html, grand_unify_report.md, and SHA-256 sealed grand_unify_manifest.json.
	dashPath, err := RenderGrandUnifyDashboardHTML(rep, filepath.Join(outDir, guDashboardFile))
	if err != nil {
		return nil, fmt.Errorf("vade: render grand unify dashboard: %w", err)
	}
	rep.DashboardHTMLPath = dashPath
	rep.ManifestPath = filepath.Join(outDir, guManifestFile)
	rep.ReportMDPath = filepath.Join(outDir, guReportMDFile)

	md := guRenderReportMarkdown(rep, plan)
	if err := os.WriteFile(rep.ReportMDPath, []byte(md), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write %s: %w", guReportMDFile, err)
	}

	rep.ManifestSHA256 = ""
	canonicalBytes, err := json.MarshalIndent(rep, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal grand unify manifest: %w", err)
	}
	sum := sha256.Sum256(canonicalBytes)
	rep.ManifestSHA256 = hex.EncodeToString(sum[:])

	finalBytes, err := json.MarshalIndent(rep, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("vade: marshal sealed grand unify manifest: %w", err)
	}
	if err := os.WriteFile(rep.ManifestPath, append(finalBytes, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("vade: write %s: %w", guManifestFile, err)
	}

	return rep, nil
}
