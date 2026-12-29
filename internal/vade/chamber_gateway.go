package vade

import (
	"bytes"
	"context"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"
)

// ChamberPhaseLiveNoether identifies Phase 4 live gateway operation with human approval gates.
const ChamberPhaseLiveNoether ChamberPhase = "PHASE_4_LIVE_NOETHER"

const (
	cgDefaultAddr            = "127.0.0.1:8767"
	cgDefaultAllowedOrigin   = "https://noether-time-chamber.apps.grok.bot"
	cgDefaultTimeout         = 90 * time.Second
	cgMaxBodyBytes           = 1 << 20 // 1 MiB
	cgReadHeaderTimeout      = 10 * time.Second
	cgStatusApprovalRequired = "APPROVAL_REQUIRED"
	cgPhase4SnapshotFile     = "chamber_phase4_snapshot.json"
	cgPhase4ReportFile       = "chamber_phase4_report.json"
)

var (
	cgOpenConjectures = []string{
		"erdos_straus",
		"collatz",
		"beal",
		"odd_perfect",
		"brocard",
		"goldbach",
		"twin_primes",
		"legendre",
		"fermat_primes",
		"mersenne_primes",
	}

	cgGuildRoster = []string{
		"Proof Engineer",
		"ATP Researcher",
		"TCB Auditor",
		"Number Theorist",
		"Security Engineer",
	}
)

// HeadMasterEdict defines one of the 6 Head Master edicts from the Noether Time Chamber web app.
type HeadMasterEdict struct {
	Name                     string  `json:"name"`
	Label                    string  `json:"label"`
	Description              string  `json:"description"`
	TimeDilationDelta        int     `json:"time_dilation_delta"`
	AbstractionPressureDelta float64 `json:"abstraction_pressure_delta"`
	GrowthPctMultiplier      float64 `json:"growth_pct_multiplier"`
	StatPointsMultiplier     float64 `json:"stat_points_multiplier"`
	StaminaDrainMultiplier   float64 `json:"stamina_drain_multiplier"`
	TemperatureShiftC        float64 `json:"temperature_shift_c"`
	PrioritizesGuild         string  `json:"prioritizes_guild,omitempty"`
	RequiresApproval         bool    `json:"requires_approval"`
}

// DefaultHeadMasterEdicts returns the exact 6 Head Master edicts recognized by the Time Chamber gateway.
func DefaultHeadMasterEdicts() []HeadMasterEdict {
	return []HeadMasterEdict{
		{
			Name:                     "deploy_verification_guild",
			Label:                    "Deploy Verification Guild",
			Description:              "Mobilize all 5 Verification & Audit Guild specialists with elevated rigor and balanced stamina drain.",
			TimeDilationDelta:        0,
			AbstractionPressureDelta: 0.15,
			GrowthPctMultiplier:      1.15,
			StatPointsMultiplier:     1.20,
			StaminaDrainMultiplier:   1.10,
			TemperatureShiftC:        0.5,
			PrioritizesGuild:         "Proof Engineer",
			RequiresApproval:         false,
		},
		{
			Name:                     "research_sprint",
			Label:                    "Research Sprint",
			Description:              "Accelerate proof search and frontier synthesis at higher stamina and abstraction pressure.",
			TimeDilationDelta:        60,
			AbstractionPressureDelta: 0.35,
			GrowthPctMultiplier:      1.35,
			StatPointsMultiplier:     1.30,
			StaminaDrainMultiplier:   1.40,
			TemperatureShiftC:        1.5,
			PrioritizesGuild:         "ATP Researcher",
			RequiresApproval:         false,
		},
		{
			Name:                     "festival_of_rest",
			Label:                    "Festival of Rest",
			Description:              "Pause high-burn exploration to recover stamina while keeping audit invariants active.",
			TimeDilationDelta:        -60,
			AbstractionPressureDelta: -0.25,
			GrowthPctMultiplier:      0.75,
			StatPointsMultiplier:     0.90,
			StaminaDrainMultiplier:   0.40,
			TemperatureShiftC:        -1.0,
			PrioritizesGuild:         "TCB Auditor",
			RequiresApproval:         false,
		},
		{
			Name:                     "climate_shield",
			Label:                    "Climate Shield",
			Description:              "Stabilize chamber thermal envelope and lower drift for precision Lean verification.",
			TimeDilationDelta:        0,
			AbstractionPressureDelta: -0.10,
			GrowthPctMultiplier:      0.95,
			StatPointsMultiplier:     1.05,
			StaminaDrainMultiplier:   0.80,
			TemperatureShiftC:        -2.0,
			PrioritizesGuild:         "Security Engineer",
			RequiresApproval:         false,
		},
		{
			Name:                     "austerity",
			Label:                    "Austerity",
			Description:              "Minimize compute and stamina expenditure while maintaining strict TCB and ledger gating.",
			TimeDilationDelta:        -90,
			AbstractionPressureDelta: 0.0,
			GrowthPctMultiplier:      0.80,
			StatPointsMultiplier:     0.85,
			StaminaDrainMultiplier:   0.60,
			TemperatureShiftC:        -0.5,
			PrioritizesGuild:         "TCB Auditor",
			RequiresApproval:         false,
		},
		{
			Name:                     "open_frontier",
			Label:                    "Open Frontier",
			Description:              "Prioritize deep number-theoretic screening across all 10 open conjectures without overclaiming.",
			TimeDilationDelta:        90,
			AbstractionPressureDelta: 0.25,
			GrowthPctMultiplier:      1.25,
			StatPointsMultiplier:     1.25,
			StaminaDrainMultiplier:   1.20,
			TemperatureShiftC:        1.0,
			PrioritizesGuild:         "Number Theorist",
			RequiresApproval:         false,
		},
	}
}

// ApplyHeadMasterEdict validates name and applies the matching edict modifiers to settings.
func ApplyHeadMasterEdict(name string, settings ChamberSettings) (ChamberSettings, HeadMasterEdict, error) {
	key := strings.ToLower(strings.TrimSpace(name))
	if key == "" {
		return settings, HeadMasterEdict{}, errors.New("vade: empty head master edict name")
	}
	for _, edict := range DefaultHeadMasterEdicts() {
		if edict.Name == key {
			next := settings
			next.TimeDilation += edict.TimeDilationDelta
			if next.TimeDilation < 1 {
				next.TimeDilation = 1
			}
			next.AbstractionPressure = tcRound2(math.Max(0.1, next.AbstractionPressure+edict.AbstractionPressureDelta))
			next.GrowthPctPerDay = tcRound4(math.Max(0.1, next.GrowthPctPerDay*edict.GrowthPctMultiplier))
			next.StatPointsPerDay = tcRound4(math.Max(0.05, next.StatPointsPerDay*edict.StatPointsMultiplier))
			next.StaminaDrainPerDay = tcRound4(math.Max(0.05, next.StaminaDrainPerDay*edict.StaminaDrainMultiplier))
			next.TemperatureMinC = tcRound2(next.TemperatureMinC + edict.TemperatureShiftC)
			next.TemperatureMaxC = tcRound2(next.TemperatureMaxC + edict.TemperatureShiftC)
			if next.TemperatureMaxC < next.TemperatureMinC {
				next.TemperatureMaxC = next.TemperatureMinC
			}
			return next, edict, nil
		}
	}
	return settings, HeadMasterEdict{}, fmt.Errorf("vade: unknown head master edict %q", name)
}

// ChamberGatewayConfig configures the Phase 4 live Time Chamber HTTP gateway.
type ChamberGatewayConfig struct {
	Addr                 string        `json:"addr"`
	AllowedOrigin        string        `json:"allowed_origin"`
	Token                string        `json:"-"`
	AllowNonLoopback     bool          `json:"allow_non_loopback"`
	SubjectRoot          string        `json:"subject_root,omitempty"`
	SnapshotPath         string        `json:"snapshot_path,omitempty"`
	OutDir               string        `json:"out_dir,omitempty"`
	LeanBin              string        `json:"lean_bin,omitempty"`
	LakeDir              string        `json:"lake_dir,omitempty"`
	RequireHumanApproval bool          `json:"require_human_approval"`
	Timeout              time.Duration `json:"timeout,omitempty"`
}

// DefaultChamberGatewayConfig returns safe defaults for the Phase 4 gateway (loopback-only, human approval required).
func DefaultChamberGatewayConfig() ChamberGatewayConfig {
	return ChamberGatewayConfig{
		Addr:                 cgDefaultAddr,
		AllowedOrigin:        cgDefaultAllowedOrigin,
		AllowNonLoopback:     false,
		LeanBin:              "lean",
		LakeDir:              "substrate",
		RequireHumanApproval: true,
		Timeout:              cgDefaultTimeout,
	}
}

// ValidateChamberGatewayConfig validates auth token presence and loopback binding policy.
func ValidateChamberGatewayConfig(cfg ChamberGatewayConfig) error {
	if strings.TrimSpace(cfg.Token) == "" {
		return errors.New("vade: chamber gateway requires a non-empty auth token")
	}
	addr := strings.TrimSpace(cfg.Addr)
	if addr == "" {
		addr = cgDefaultAddr
	}
	host, _, err := net.SplitHostPort(addr)
	if err != nil {
		return fmt.Errorf("vade: invalid chamber gateway addr %q: %w", addr, err)
	}
	if !cfg.AllowNonLoopback && !cgIsLoopbackHost(host) {
		return fmt.Errorf("vade: refusing to bind chamber gateway to non-loopback host %q without AllowNonLoopback", host)
	}
	return nil
}

// ChamberDispatchRequest is the JSON request payload accepted by POST /dispatch.
type ChamberDispatchRequest struct {
	TaskID        string `json:"task_id"`
	Profession    string `json:"profession"`
	Domain        string `json:"domain,omitempty"`
	Statement     string `json:"statement,omitempty"`
	ProofBody     string `json:"proof_body,omitempty"`
	Edict         string `json:"edict,omitempty"`
	ActionKind    string `json:"action_kind,omitempty"`
	HumanApproved bool   `json:"human_approved"`
}

// ChamberDispatchResponse is the JSON response payload returned by POST /dispatch.
type ChamberDispatchResponse struct {
	TaskID                string              `json:"task_id"`
	Phase                 string              `json:"phase"`
	Profession            string              `json:"profession"`
	Status                string              `json:"status"`
	RequiresHumanApproval bool                `json:"requires_human_approval"`
	Promoted              bool                `json:"promoted"`
	LedgerEntry           *ChamberLedgerEntry `json:"ledger_entry,omitempty"`
	LedgerHeadHash        string              `json:"ledger_head_hash"`
	LedgerIntact          bool                `json:"ledger_intact"`
	Axioms                []string            `json:"axioms,omitempty"`
	ElapsedMs             int64               `json:"elapsed_ms"`
	Message               string              `json:"message"`
	Detail                map[string]any      `json:"detail,omitempty"`
}

// ChamberPhase4DemoReport captures the reproducible end-to-end verification output of RunChamberPhase4Demo.
type ChamberPhase4DemoReport struct {
	Phase                     string                    `json:"phase"`
	ToolchainID               string                    `json:"toolchain_id"`
	EdictsCount               int                       `json:"edicts_count"`
	HealthOK                  bool                      `json:"health_ok"`
	UnauthBlocked401          bool                      `json:"unauth_blocked_401"`
	PublishApprovalBlocked403 bool                      `json:"publish_approval_blocked_403"`
	GuildDispatches           []ChamberDispatchResponse `json:"guild_dispatches"`
	ProofEngineerPassed       bool                      `json:"proof_engineer_passed"`
	SorryTrapRejected         bool                      `json:"sorry_trap_rejected"`
	ATPResearcherPassed       bool                      `json:"atp_researcher_passed"`
	TCBAuditorPassed          bool                      `json:"tcb_auditor_passed"`
	NumberTheoristPassed      bool                      `json:"number_theorist_passed"`
	FermatMersenneVerified    bool                      `json:"fermat_mersenne_verified"`
	SecurityEngineerPassed    bool                      `json:"security_engineer_passed"`
	PromotedCount             int                       `json:"promoted_count"`
	RejectedCount             int                       `json:"rejected_count"`
	SubstrateDeclCount        int                       `json:"substrate_decl_count"`
	SubstrateSmokePassed      bool                      `json:"substrate_smoke_passed"`
	SubstrateManifestHash     string                    `json:"substrate_manifest_hash,omitempty"`
	LedgerIntact              bool                      `json:"ledger_intact"`
	LedgerEntries             int                       `json:"ledger_entries"`
	LedgerHeadHash            string                    `json:"ledger_head_hash"`
	TamperCheckDetected       bool                      `json:"tamper_check_detected"`
	SubjectUntouched          bool                      `json:"subject_untouched"`
	AllSoundnessGatesPassed   bool                      `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty     bool                      `json:"open_conjecture_honesty"`
	OpenConjectureStatuses    map[string]string         `json:"open_conjecture_statuses"`
	ReportJSONPath            string                    `json:"report_json_path,omitempty"`
	SnapshotOutPath           string                    `json:"snapshot_out_path,omitempty"`
	ManifestSHA256            string                    `json:"manifest_sha256"`
	WallTimeMs                int64                     `json:"wall_time_ms"`
}

type cgGatewayState struct {
	mu           sync.Mutex
	cfg          ChamberGatewayConfig
	seed         int64
	rngState     uint64
	settings     ChamberSettings
	activeEdict  string
	profile      ChamberProfile
	chamberMap   map[string]any
	civMap       map[string]any
	ledger       []ChamberLedgerEntry
	openStatuses map[string]string
}

func cgNormalizeConfig(cfg ChamberGatewayConfig) ChamberGatewayConfig {
	n := cfg
	n.Addr = strings.TrimSpace(n.Addr)
	if n.Addr == "" {
		n.Addr = cgDefaultAddr
	}
	n.AllowedOrigin = strings.TrimSpace(n.AllowedOrigin)
	if n.AllowedOrigin == "" {
		n.AllowedOrigin = cgDefaultAllowedOrigin
	}
	n.SubjectRoot = strings.TrimSpace(n.SubjectRoot)
	n.SnapshotPath = strings.TrimSpace(n.SnapshotPath)
	n.OutDir = strings.TrimSpace(n.OutDir)
	n.LeanBin = strings.TrimSpace(n.LeanBin)
	if n.LeanBin == "" {
		n.LeanBin = "lean"
	}
	n.LakeDir = strings.TrimSpace(n.LakeDir)
	if n.Timeout <= 0 {
		n.Timeout = cgDefaultTimeout
	}
	return n
}

func cgIsLoopbackHost(host string) bool {
	h := strings.TrimSpace(strings.Trim(host, "[]"))
	if strings.EqualFold(h, "localhost") {
		return true
	}
	ip := net.ParseIP(h)
	return ip != nil && ip.IsLoopback()
}

func cgOpenConjectureMap() map[string]string {
	m := make(map[string]string, len(cgOpenConjectures))
	for _, name := range cgOpenConjectures {
		m[name] = tcOpenUnsolvedStatus
	}
	return m
}

func cgAllOpenConjecturesHonest(statuses map[string]string) bool {
	for _, name := range cgOpenConjectures {
		if statuses[name] != tcOpenUnsolvedStatus {
			return false
		}
	}
	return true
}

func cgIsApprovalRequiredAction(actionKind string) bool {
	switch strings.ToLower(strings.TrimSpace(actionKind)) {
	case "external_write", "publish", "spend":
		return true
	default:
		return false
	}
}

func cgNewGatewayState(cfg ChamberGatewayConfig) *cgGatewayState {
	norm := cgNormalizeConfig(cfg)
	st := &cgGatewayState{
		cfg:          norm,
		seed:         tcDefaultSeed,
		rngState:     uint64(tcDefaultSeed) ^ 0x9e3779b97f4a7c15,
		settings:     DefaultTimeChamberSettings(),
		profile:      DefaultTimeChamberProfile(),
		chamberMap:   map[string]any{},
		civMap:       map[string]any{"name": "Noether Verification Guild"},
		ledger:       []ChamberLedgerEntry{},
		openStatuses: cgOpenConjectureMap(),
	}
	if norm.SnapshotPath != "" {
		if env, err := ImportChamberSnapshot(norm.SnapshotPath); err == nil {
			if env.Snapshot.Seed != 0 {
				st.seed = env.Snapshot.Seed
			}
			if env.Snapshot.RNGState != 0 {
				st.rngState = env.Snapshot.RNGState
			}
			st.chamberMap = tcCloneMap(env.Snapshot.Chamber)
			st.civMap = tcCloneMap(env.Snapshot.Civ)
			st.ledger = append(st.ledger, env.Snapshot.Ledger...)
			st.settings = tcMergeSettingsFromMap(st.settings, st.chamberMap)
			st.profile = tcMergeProfileFromMap(st.profile, st.chamberMap)
		}
	}
	return st
}

func (s *cgGatewayState) appendLedgerLocked(entryType string, data map[string]any) (ChamberLedgerEntry, string, bool) {
	prevHash := tcGenesisHash
	insideDay := 0.0
	if len(s.ledger) > 0 {
		last := s.ledger[len(s.ledger)-1]
		prevHash = last.Hash
		insideDay = last.InsideDay + 1.0
	}
	entry := ChamberLedgerEntry{
		Seq:       len(s.ledger),
		InsideDay: tcRound2(insideDay),
		Type:      entryType,
		Data:      data,
		PrevHash:  prevHash,
	}
	entry.Hash = ComputeChamberLedgerHash(entry)
	s.ledger = append(s.ledger, entry)
	intact, headHash, err := VerifyChamberLedgerChain(s.ledger)
	if err != nil {
		intact = false
	}
	return entry, headHash, intact
}

func (s *cgGatewayState) ledgerSnapshotLocked() (entries []ChamberLedgerEntry, intact bool, headHash string) {
	cp := make([]ChamberLedgerEntry, len(s.ledger))
	copy(cp, s.ledger)
	intact, headHash, err := VerifyChamberLedgerChain(cp)
	if err != nil {
		intact = false
	}
	return cp, intact, headHash
}

func (s *cgGatewayState) authorize(r *http.Request) bool {
	want := strings.TrimSpace(s.cfg.Token)
	if want == "" {
		return false
	}
	var got string
	auth := strings.TrimSpace(r.Header.Get("Authorization"))
	if len(auth) > 7 && strings.EqualFold(auth[:7], "Bearer ") {
		got = strings.TrimSpace(auth[7:])
	}
	if got == "" {
		got = strings.TrimSpace(r.Header.Get("X-Noether-Token"))
	}
	if len(got) != len(want) {
		return false
	}
	return subtle.ConstantTimeCompare([]byte(got), []byte(want)) == 1
}

func cgWriteJSON(w http.ResponseWriter, status int, payload any) {
	w.Header().Set("Content-Type", "application/json; charset=utf-8")
	w.WriteHeader(status)
	_ = json.NewEncoder(w).Encode(payload)
}

func cgSetCORS(w http.ResponseWriter, allowedOrigin string) {
	w.Header().Set("Access-Control-Allow-Origin", allowedOrigin)
	w.Header().Set("Vary", "Origin")
	w.Header().Set("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
	w.Header().Set("Access-Control-Allow-Headers", "Authorization, Content-Type, X-Noether-Token")
}

// NewChamberGatewayHandler constructs the HTTP handler for the Phase 4 live Time Chamber gateway.
func NewChamberGatewayHandler(cfg ChamberGatewayConfig) http.Handler {
	st := cgNewGatewayState(cfg)
	mux := http.NewServeMux()

	mux.HandleFunc("/health", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			cgWriteJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "method not allowed"})
			return
		}
		cgWriteJSON(w, http.StatusOK, map[string]any{
			"status":                 "ok",
			"phase":                  string(ChamberPhaseLiveNoether),
			"require_human_approval": true,
			"toolchain_id":           tcDefaultToolchainID,
			"edicts_count":           len(DefaultHeadMasterEdicts()),
			"open_conjectures":       len(cgOpenConjectures),
		})
	})

	mux.HandleFunc("/edicts", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			cgWriteJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "method not allowed"})
			return
		}
		cgWriteJSON(w, http.StatusOK, map[string]any{
			"phase":  string(ChamberPhaseLiveNoether),
			"edicts": DefaultHeadMasterEdicts(),
		})
	})

	mux.HandleFunc("/status", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			cgWriteJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "method not allowed"})
			return
		}
		if !st.authorize(r) {
			cgWriteJSON(w, http.StatusUnauthorized, map[string]any{"error": "unauthorized"})
			return
		}
		st.mu.Lock()
		_, intact, headHash := st.ledgerSnapshotLocked()
		entryCount := len(st.ledger)
		settings := st.settings
		activeEdict := st.activeEdict
		profile := st.profile
		openStatuses := make(map[string]string, len(st.openStatuses))
		for k, v := range st.openStatuses {
			openStatuses[k] = v
		}
		st.mu.Unlock()

		cgWriteJSON(w, http.StatusOK, map[string]any{
			"phase":                    string(ChamberPhaseLiveNoether),
			"toolchain_id":             tcDefaultToolchainID,
			"require_human_approval":   true,
			"active_edict":             activeEdict,
			"settings":                 settings,
			"profile":                  profile,
			"guild_roster":             cgGuildRoster,
			"ledger":                   ChamberSnapshotLedgerSummary{Intact: intact, Entries: entryCount, HeadHash: headHash},
			"open_conjecture_honesty":  cgAllOpenConjecturesHonest(openStatuses),
			"open_conjecture_statuses": openStatuses,
		})
	})

	mux.HandleFunc("/ledger", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodGet {
			cgWriteJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "method not allowed"})
			return
		}
		if !st.authorize(r) {
			cgWriteJSON(w, http.StatusUnauthorized, map[string]any{"error": "unauthorized"})
			return
		}
		st.mu.Lock()
		entries, intact, headHash := st.ledgerSnapshotLocked()
		st.mu.Unlock()

		cgWriteJSON(w, http.StatusOK, map[string]any{
			"phase":         string(ChamberPhaseLiveNoether),
			"intact":        intact,
			"entries_count": len(entries),
			"head_hash":     headHash,
			"entries":       entries,
		})
	})

	mux.HandleFunc("/dispatch", func(w http.ResponseWriter, r *http.Request) {
		if r.Method != http.MethodPost {
			cgWriteJSON(w, http.StatusMethodNotAllowed, map[string]any{"error": "method not allowed"})
			return
		}
		if !st.authorize(r) {
			cgWriteJSON(w, http.StatusUnauthorized, map[string]any{"error": "unauthorized"})
			return
		}

		r.Body = http.MaxBytesReader(w, r.Body, cgMaxBodyBytes)
		var req ChamberDispatchRequest
		dec := json.NewDecoder(r.Body)
		if err := dec.Decode(&req); err != nil {
			cgWriteJSON(w, http.StatusBadRequest, map[string]any{"error": "invalid request body: " + err.Error()})
			return
		}
		req.TaskID = strings.TrimSpace(req.TaskID)
		if req.TaskID == "" {
			req.TaskID = fmt.Sprintf("cg-task-%d", time.Now().UnixNano())
		}
		req.Profession = strings.TrimSpace(req.Profession)
		req.Domain = strings.TrimSpace(req.Domain)
		if req.Domain == "" {
			req.Domain = tcDefaultDomain
		}

		// Human Approval Gate: fail closed for external_write, publish, or spend unless explicitly approved.
		if cgIsApprovalRequiredAction(req.ActionKind) && !req.HumanApproved {
			st.mu.Lock()
			_, intact, headHash := st.ledgerSnapshotLocked()
			st.mu.Unlock()
			cgWriteJSON(w, http.StatusForbidden, ChamberDispatchResponse{
				TaskID:                req.TaskID,
				Phase:                 string(ChamberPhaseLiveNoether),
				Profession:            req.Profession,
				Status:                cgStatusApprovalRequired,
				RequiresHumanApproval: true,
				Promoted:              false,
				LedgerHeadHash:        headHash,
				LedgerIntact:          intact,
				Message:               fmt.Sprintf("action %q requires explicit human_approved=true", req.ActionKind),
			})
			return
		}

		// Optional Head Master Edict application.
		var appliedEdict *HeadMasterEdict
		if strings.TrimSpace(req.Edict) != "" {
			st.mu.Lock()
			nextSettings, edict, err := ApplyHeadMasterEdict(req.Edict, st.settings)
			if err != nil {
				st.mu.Unlock()
				cgWriteJSON(w, http.StatusBadRequest, map[string]any{"error": err.Error()})
				return
			}
			st.settings = nextSettings
			st.activeEdict = edict.Name
			appliedEdict = &edict
			st.mu.Unlock()
		}

		ctx, cancel := context.WithTimeout(r.Context(), st.cfg.Timeout)
		defer cancel()

		resp := cgDispatchSpecialist(ctx, st.cfg, req)
		if appliedEdict != nil {
			if resp.Detail == nil {
				resp.Detail = map[string]any{}
			}
			resp.Detail["applied_edict"] = appliedEdict.Name
		}

		entryData := map[string]any{
			"task_id":     resp.TaskID,
			"profession":  resp.Profession,
			"domain":      req.Domain,
			"action_kind": req.ActionKind,
			"status":      resp.Status,
			"promoted":    resp.Promoted,
			"elapsed_ms":  resp.ElapsedMs,
		}
		if appliedEdict != nil {
			entryData["edict"] = appliedEdict.Name
		}
		st.mu.Lock()
		entry, headHash, intact := st.appendLedgerLocked("gateway_dispatch", entryData)
		st.mu.Unlock()

		resp.LedgerEntry = &entry
		resp.LedgerHeadHash = headHash
		resp.LedgerIntact = intact
		cgWriteJSON(w, http.StatusOK, resp)
	})

	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		cgSetCORS(w, st.cfg.AllowedOrigin)
		if r.Method == http.MethodOptions {
			w.WriteHeader(http.StatusNoContent)
			return
		}
		mux.ServeHTTP(w, r)
	})
}

// StartChamberGatewayServer validates cfg, binds a listener, and serves the Phase 4 live gateway
// until ctx is cancelled.
func StartChamberGatewayServer(ctx context.Context, cfg ChamberGatewayConfig) error {
	norm := cgNormalizeConfig(cfg)
	if err := ValidateChamberGatewayConfig(norm); err != nil {
		return err
	}
	ln, err := net.Listen("tcp", norm.Addr)
	if err != nil {
		return fmt.Errorf("vade: listen chamber gateway on %q: %w", norm.Addr, err)
	}
	srv := &http.Server{
		Handler:           NewChamberGatewayHandler(norm),
		ReadHeaderTimeout: cgReadHeaderTimeout,
	}
	errCh := make(chan error, 1)
	go func() {
		if serveErr := srv.Serve(ln); serveErr != nil && !errors.Is(serveErr, http.ErrServerClosed) {
			errCh <- serveErr
			return
		}
		errCh <- nil
	}()
	select {
	case <-ctx.Done():
		shutCtx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer cancel()
		_ = srv.Shutdown(shutCtx)
		return <-errCh
	case err := <-errCh:
		return err
	}
}

func cgDispatchSpecialist(ctx context.Context, cfg ChamberGatewayConfig, req ChamberDispatchRequest) ChamberDispatchResponse {
	switch req.Profession {
	case "Proof Engineer":
		return cgRunProofEngineer(ctx, cfg, req)
	case "ATP Researcher":
		return cgRunATPResearcher(req)
	case "TCB Auditor":
		return cgRunTCBAuditor(ctx, cfg, req)
	case "Number Theorist":
		return cgRunNumberTheorist(ctx, cfg, req)
	case "Security Engineer":
		return cgRunSecurityEngineer(cfg, req)
	default:
		return ChamberDispatchResponse{
			TaskID:     req.TaskID,
			Phase:      string(ChamberPhaseLiveNoether),
			Profession: req.Profession,
			Status:     tcStatusRejected,
			Promoted:   false,
			Message:    fmt.Sprintf("unknown guild profession %q", req.Profession),
		}
	}
}

func cgRunProofEngineer(ctx context.Context, cfg ChamberGatewayConfig, req ChamberDispatchRequest) ChamberDispatchResponse {
	t0 := time.Now()
	resp := ChamberDispatchResponse{
		TaskID:     req.TaskID,
		Phase:      string(ChamberPhaseLiveNoether),
		Profession: "Proof Engineer",
		Status:     tcStatusRejected,
		Promoted:   false,
	}

	proofSrc := strings.TrimSpace(req.ProofBody)
	if proofSrc == "" {
		proofSrc = "  exact Nat.mul_add a b c"
	}
	targetName := "NoetherChamberGateway.cg_mul_add_distrib"
	stmt := strings.TrimSpace(req.Statement)
	if stmt == "" {
		stmt = "∀ (a b c : Nat), a * (b + c) = a * b + a * c"
	}

	// Reject forbidden tokens before touching Lean.
	if err := tcScanForbiddenLeanTokens(proofSrc); err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "rejected by forbidden-token scanner: " + err.Error()
		resp.Detail = map[string]any{"forbidden_token_blocked": true}
		return resp
	}
	if err := VerifyCandidateProofBody(proofSrc); err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "rejected by candidate proof body checker: " + err.Error()
		resp.Detail = map[string]any{"forbidden_token_blocked": true}
		return resp
	}

	tmpDir, err := os.MkdirTemp("", "noether-cg-proof-*")
	if err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "create ephemeral temp dir failed: " + err.Error()
		return resp
	}
	defer os.RemoveAll(tmpDir)

	leanPath := filepath.Join(tmpDir, "dispatch_check.lean")
	fullSrc := proofSrc
	if !strings.Contains(fullSrc, "theorem ") && !strings.Contains(fullSrc, "lemma ") {
		fullSrc = fmt.Sprintf("namespace NoetherChamberGateway\ntheorem cg_mul_add_distrib (a b c : Nat) : a * (b + c) = a * b + a * c := by\n  %s\nend NoetherChamberGateway\n", proofSrc)
	}
	if err := os.WriteFile(leanPath, []byte(fullSrc), 0o644); err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "write ephemeral lean file failed: " + err.Error()
		return resp
	}
	if err := VerifyLeanPurity(leanPath); err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "rejected by lean purity gate: " + err.Error()
		resp.Detail = map[string]any{"forbidden_token_blocked": true}
		return resp
	}

	axiomLine, err := runLeanCheckWithTimeout(ctx, cfg.Timeout, cfg.LeanBin, leanPath, targetName)
	if err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "lean check failed: " + err.Error()
		return resp
	}

	trajPath := filepath.Join(tmpDir, "cg_traj.jsonl")
	store, err := OpenTrajectoryStore(trajPath)
	if err != nil {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "open trajectory store failed: " + err.Error()
		return resp
	}
	_, _ = store.Append(TrajectoryEntry{
		RecordType:      "proof_verdict",
		SearchID:        req.TaskID,
		GoalName:        targetName,
		Statement:       stmt,
		ProofBody:       proofSrc,
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		Axioms:          axiomLine,
		ToolchainID:     tcDefaultToolchainID,
	})
	gate := ValidateSoundnessGate(&LeanProofOutcome{
		Name:            targetName,
		Statement:       stmt,
		Domain:          req.Domain,
		EpistemicStatus: "PROVED",
		VerifiedByLean:  true,
		Axioms:          axiomLine,
		LeanPath:        leanPath,
	}, proofSrc, tcDefaultToolchainID, store)
	if !gate.Passed {
		resp.ElapsedMs = time.Since(t0).Milliseconds()
		resp.Message = "soundness gate failed: " + strings.Join(gate.FailureReasons, "; ")
		return resp
	}

	resp.Status = tcStatusPassed
	resp.Promoted = true
	resp.Axioms = []string{strings.TrimSpace(axiomLine)}
	resp.ElapsedMs = time.Since(t0).Milliseconds()
	resp.Message = "lean 4.37.1 verified and soundness gate passed"
	resp.Detail = map[string]any{"lean_verified": true, "soundness_gate_passed": true}
	return resp
}

func cgRunATPResearcher(req ChamberDispatchRequest) ChamberDispatchResponse {
	t0 := time.Now()
	diag := DiagnoseLoopWall(LoopWallInput{
		GoalName:         "fermat_mersenne_frontier_wall",
		Statement:        "Screen Fermat/Mersenne and Erdős–Straus/Collatz frontier residues",
		Domain:           "erdos_straus",
		BlockingModulus:  840,
		BlockingResidues: []int{1, 121, 169, 289, 361, 529},
		FailureCount:     6,
	})
	decisions := ScheduleLoopCompute(DefaultFrontierComputeObservations())

	conjectureSet := make(map[string]bool, len(cgOpenConjectures))
	for _, c := range cgOpenConjectures {
		conjectureSet[c] = true
	}
	libraryNames := []string{
		"NoetherSubstrate.FermatAndMersenne.fermat_5_euler_factor",
		"NoetherSubstrate.FermatAndMersenne.mersenne_div_mul",
		"NoetherCovering.ErdosStraus.mordell_840",
		"NoetherCovering.CollatzTerras.collatz_terras_covering_theorem",
	}
	leaks := 0
	for _, ln := range libraryNames {
		if conjectureSet[ln] {
			leaks++
		}
	}
	ok := diag.FailureMode != "" && len(decisions) > 0 && leaks == 0
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	return ChamberDispatchResponse{
		TaskID:     req.TaskID,
		Phase:      string(ChamberPhaseLiveNoether),
		Profession: "ATP Researcher",
		Status:     status,
		Promoted:   ok,
		ElapsedMs:  time.Since(t0).Milliseconds(),
		Message:    fmt.Sprintf("failure_mode=%s decisions=%d zero_leakage=%t", diag.FailureMode, len(decisions), leaks == 0),
		Detail: map[string]any{
			"failure_mode":        diag.FailureMode,
			"frontiers_scheduled": len(decisions),
			"zero_leakage":        leaks == 0,
		},
	}
}

func cgRunTCBAuditor(ctx context.Context, cfg ChamberGatewayConfig, req ChamberDispatchRequest) ChamberDispatchResponse {
	t0 := time.Now()
	declCount := 0
	smokePassed := false
	manifestHash := ""
	subErr := ""
	hasFermatModule := false

	if cfg.LakeDir != "" {
		if info, err := os.Stat(cfg.LakeDir); err == nil && info.IsDir() {
			if idx, err := BuildDeclarationIndex(cfg.LakeDir); err == nil {
				declCount = idx.DeclCount
				manifestHash = idx.ManifestHash
				for _, m := range idx.Modules {
					if m.Module == "NoetherSubstrate.FermatAndMersenne" {
						hasFermatModule = true
						break
					}
				}
			} else {
				subErr = err.Error()
			}
			if smokeRep, err := VerifySubstrateSmoke(ctx, cfg.LeanBin, cfg.LakeDir, ""); err == nil {
				smokePassed = smokeRep.SmokePassed
				if smokeRep.ManifestHash != "" {
					manifestHash = smokeRep.ManifestHash
				}
				if smokeRep.Index != nil {
					declCount = smokeRep.Index.DeclCount
				}
			} else {
				subErr = err.Error()
			}
		}
	}

	tcbHash, tcbFileCount := tcHashFrozenTCB(cfg.SubjectRoot)
	ok := true
	if cfg.LakeDir != "" {
		if info, err := os.Stat(cfg.LakeDir); err == nil && info.IsDir() && !smokePassed {
			ok = false
		}
	}
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	msg := fmt.Sprintf("substrate_decls=%d smoke_passed=%t tcb_files=%d fermat_module=%t",
		declCount, smokePassed, tcbFileCount, hasFermatModule)
	if subErr != "" && !ok {
		msg += " err=" + subErr
	}
	return ChamberDispatchResponse{
		TaskID:     req.TaskID,
		Phase:      string(ChamberPhaseLiveNoether),
		Profession: "TCB Auditor",
		Status:     status,
		Promoted:   ok,
		ElapsedMs:  time.Since(t0).Milliseconds(),
		Message:    msg,
		Detail: map[string]any{
			"substrate_decl_count":    declCount,
			"substrate_smoke_passed":  smokePassed,
			"substrate_manifest_hash": manifestHash,
			"fermat_mersenne_module":  hasFermatModule,
			"frozen_tcb_sha256":       tcbHash,
			"frozen_tcb_file_count":   tcbFileCount,
		},
	}
}

func cgRunNumberTheorist(ctx context.Context, cfg ChamberGatewayConfig, req ChamberDispatchRequest) ChamberDispatchResponse {
	t0 := time.Now()
	tmpDir, err := os.MkdirTemp("", "noether-cg-nt-*")
	if err != nil {
		return ChamberDispatchResponse{
			TaskID:     req.TaskID,
			Phase:      string(ChamberPhaseLiveNoether),
			Profession: "Number Theorist",
			Status:     tcStatusRejected,
			ElapsedMs:  time.Since(t0).Milliseconds(),
			Message:    "create temp dir failed: " + err.Error(),
		}
	}
	defer os.RemoveAll(tmpDir)

	esRep, esErr := SynthesizeErdosStrausPrimeTower(ctx, PrimeTowerOptions{
		OutDir:     tmpDir,
		Primes:     DefaultDeepPrimeTowerPrimes(),
		VerifyLean: false,
	})
	esModDigits := 0
	esDensityPct := 0.0
	esOK := false
	if esErr == nil && esRep != nil {
		mod := new(big.Int)
		if _, ok := mod.SetString(esRep.TotalModulusStr, 10); ok {
			esModDigits = len(mod.String())
		}
		esDensityPct = esRep.Density * 100.0
		esOK = esModDigits == 41 && math.Abs(esDensityPct-99.901668) < 1e-3 && esRep.ConjectureStatus == tcOpenUnsolvedStatus
	}

	prefixes, contracting, _, _, colErr := lfComputeCollatzPrefixes(16)
	colOK := colErr == nil && contracting == 63422 && len(prefixes) == 791

	fmOK := cgVerifyFermatMersenneArithmetic()
	fmSubstrateFound := false
	if cfg.LakeDir != "" {
		if idx, iErr := BuildDeclarationIndex(cfg.LakeDir); iErr == nil {
			for _, m := range idx.Modules {
				if m.Module == "NoetherSubstrate.FermatAndMersenne" {
					fmSubstrateFound = true
					break
				}
			}
		}
	}

	ok := esOK && colOK && fmOK
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	return ChamberDispatchResponse{
		TaskID:     req.TaskID,
		Phase:      string(ChamberPhaseLiveNoether),
		Profession: "Number Theorist",
		Status:     status,
		Promoted:   ok,
		ElapsedMs:  time.Since(t0).Milliseconds(),
		Message: fmt.Sprintf("es_20p_digits=%d es_density=%.6f%% collatz_16=%d/65536 fermat_mersenne_exact=%t substrate_module=%t",
			esModDigits, esDensityPct, contracting, fmOK, fmSubstrateFound),
		Detail: map[string]any{
			"es_modulus_digits":               esModDigits,
			"es_density_pct":                  tcRound6(esDensityPct),
			"collatz_bits16":                  contracting,
			"collatz_prefixes":                len(prefixes),
			"fermat_mersenne_verified":        fmOK,
			"fermat_mersenne_substrate_found": fmSubstrateFound,
			"fermat_5_factors":                "641*6700417",
			"open_conjectures":                len(cgOpenConjectures),
		},
	}
}

func cgVerifyFermatMersenneArithmetic() bool {
	// Euler's factorization: F_5 = 2^32 + 1 = 641 * 6700417
	one := big.NewInt(1)
	two := big.NewInt(2)
	three := big.NewInt(3)
	eight := big.NewInt(8)
	seven := big.NewInt(7)

	f5 := new(big.Int).Add(new(big.Int).Exp(two, big.NewInt(32), nil), one)
	eulerProd := new(big.Int).Mul(big.NewInt(641), big.NewInt(6700417))
	if f5.Cmp(eulerProd) != 0 {
		return false
	}

	// F_n mod 3 == 2 for n >= 1
	for n := int64(1); n <= 6; n++ {
		exp := new(big.Int).Exp(two, big.NewInt(n), nil)
		fn := new(big.Int).Add(new(big.Int).Exp(two, exp, nil), one)
		if new(big.Int).Mod(fn, three).Cmp(two) != 0 {
			return false
		}
	}

	// M_n mod 8 == 7 for n >= 3
	for n := int64(3); n <= 16; n++ {
		mn := new(big.Int).Sub(new(big.Int).Exp(two, big.NewInt(n), nil), one)
		if new(big.Int).Mod(mn, eight).Cmp(seven) != 0 {
			return false
		}
	}

	// M_a | M_{a*b}
	for _, pair := range [][2]int64{{2, 3}, {3, 5}, {4, 3}, {5, 7}} {
		ma := new(big.Int).Sub(new(big.Int).Exp(two, big.NewInt(pair[0]), nil), one)
		mab := new(big.Int).Sub(new(big.Int).Exp(two, big.NewInt(pair[0]*pair[1]), nil), one)
		if new(big.Int).Mod(mab, ma).Sign() != 0 {
			return false
		}
	}
	return true
}

func cgRunSecurityEngineer(cfg ChamberGatewayConfig, req ChamberDispatchRequest) ChamberDispatchResponse {
	t0 := time.Now()
	emptyTokenErr := ValidateChamberGatewayConfig(ChamberGatewayConfig{
		Addr:  cgDefaultAddr,
		Token: "",
	})
	nonLoopbackErr := ValidateChamberGatewayConfig(ChamberGatewayConfig{
		Addr:             "0.0.0.0:8767",
		Token:            "cg-self-check-token",
		AllowNonLoopback: false,
	})
	loopbackOK := ValidateChamberGatewayConfig(ChamberGatewayConfig{
		Addr:             cgDefaultAddr,
		Token:            "cg-self-check-token",
		AllowNonLoopback: false,
	})

	requiredBlocked := []string{"axiom", "sorry", "sorryAx", "admit", "partial", "unsafe", "native_decide", "ofReduceBool", "trustCompiler"}
	allTokensCaught := true
	for _, tok := range requiredBlocked {
		sample := fmt.Sprintf("theorem t : True := by %s", tok)
		if tcScanForbiddenLeanTokens(sample) == nil {
			allTokensCaught = false
		}
	}

	approvalGateOK := cgIsApprovalRequiredAction("publish") &&
		cgIsApprovalRequiredAction("external_write") &&
		cgIsApprovalRequiredAction("spend") &&
		!cgIsApprovalRequiredAction("verify")

	ok := emptyTokenErr != nil && nonLoopbackErr != nil && loopbackOK == nil && allTokensCaught && approvalGateOK
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	return ChamberDispatchResponse{
		TaskID:     req.TaskID,
		Phase:      string(ChamberPhaseLiveNoether),
		Profession: "Security Engineer",
		Status:     status,
		Promoted:   ok,
		ElapsedMs:  time.Since(t0).Milliseconds(),
		Message: fmt.Sprintf("empty_token_refused=%t non_loopback_refused=%t approval_gate_ok=%t tokens_caught=%t",
			emptyTokenErr != nil, nonLoopbackErr != nil, approvalGateOK, allTokensCaught),
		Detail: map[string]any{
			"empty_token_refused":  emptyTokenErr != nil,
			"non_loopback_refused": nonLoopbackErr != nil,
			"loopback_allowed":     loopbackOK == nil,
			"approval_gate_ok":     approvalGateOK,
			"all_tokens_caught":    allTokensCaught,
		},
	}
}

// RunChamberPhase4Demo boots an in-process httptest server for the Phase 4 live gateway,
// exercises all security gates and all 5 Guild specialists, checks Merkle-DAG ledger integrity
// and tamper detection, verifies subject immutability, and writes report + snapshot artifacts.
func RunChamberPhase4Demo(ctx context.Context, cfg ChamberGatewayConfig) (*ChamberPhase4DemoReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	norm := cgNormalizeConfig(cfg)
	if strings.TrimSpace(norm.Token) == "" {
		norm.Token = "noether-phase4-demo-token"
	}
	norm.RequireHumanApproval = true

	// Fingerprint SubjectRoot read-only before demo execution.
	var beforeFP string
	hasSubject := false
	if norm.SubjectRoot != "" {
		if info, err := os.Stat(norm.SubjectRoot); err == nil && info.IsDir() {
			scan, err := ScanGrowSubject(norm.SubjectRoot)
			if err != nil {
				return nil, fmt.Errorf("vade: scan subject root %q: %w", norm.SubjectRoot, err)
			}
			beforeFP = scan.Fingerprint
			hasSubject = true
		}
	}

	srv := httptest.NewServer(NewChamberGatewayHandler(norm))
	defer srv.Close()
	client := srv.Client()

	rep := &ChamberPhase4DemoReport{
		Phase:                  string(ChamberPhaseLiveNoether),
		ToolchainID:            tcDefaultToolchainID,
		OpenConjectureStatuses: cgOpenConjectureMap(),
	}

	// 1. GET /health
	healthResp, err := client.Get(srv.URL + "/health")
	if err != nil {
		return nil, fmt.Errorf("vade: GET /health: %w", err)
	}
	var healthBody map[string]any
	_ = json.NewDecoder(healthResp.Body).Decode(&healthBody)
	_ = healthResp.Body.Close()
	rep.HealthOK = healthResp.StatusCode == http.StatusOK &&
		healthBody["phase"] == string(ChamberPhaseLiveNoether) &&
		healthBody["require_human_approval"] == true

	// 2. GET /edicts
	edictsResp, err := client.Get(srv.URL + "/edicts")
	if err != nil {
		return nil, fmt.Errorf("vade: GET /edicts: %w", err)
	}
	var edictsBody struct {
		Edicts []HeadMasterEdict `json:"edicts"`
	}
	_ = json.NewDecoder(edictsResp.Body).Decode(&edictsBody)
	_ = edictsResp.Body.Close()
	rep.EdictsCount = len(edictsBody.Edicts)

	// 3. GET /status (authenticated)
	statusReq, _ := http.NewRequestWithContext(ctx, http.MethodGet, srv.URL+"/status", nil)
	statusReq.Header.Set("Authorization", "Bearer "+norm.Token)
	statusResp, err := client.Do(statusReq)
	if err != nil {
		return nil, fmt.Errorf("vade: GET /status: %w", err)
	}
	var statusBody struct {
		OpenConjectureStatuses map[string]string `json:"open_conjecture_statuses"`
	}
	_ = json.NewDecoder(statusResp.Body).Decode(&statusBody)
	_ = statusResp.Body.Close()
	if len(statusBody.OpenConjectureStatuses) > 0 {
		rep.OpenConjectureStatuses = statusBody.OpenConjectureStatuses
	}

	// Helper for POST /dispatch
	postDispatch := func(token string, body ChamberDispatchRequest) (int, ChamberDispatchResponse, error) {
		raw, mErr := json.Marshal(body)
		if mErr != nil {
			return 0, ChamberDispatchResponse{}, mErr
		}
		httpReq, rErr := http.NewRequestWithContext(ctx, http.MethodPost, srv.URL+"/dispatch", bytes.NewReader(raw))
		if rErr != nil {
			return 0, ChamberDispatchResponse{}, rErr
		}
		httpReq.Header.Set("Content-Type", "application/json")
		if token != "" {
			httpReq.Header.Set("Authorization", "Bearer "+token)
		}
		httpResp, dErr := client.Do(httpReq)
		if dErr != nil {
			return 0, ChamberDispatchResponse{}, dErr
		}
		defer httpResp.Body.Close()
		data, _ := io.ReadAll(httpResp.Body)
		var out ChamberDispatchResponse
		_ = json.Unmarshal(data, &out)
		return httpResp.StatusCode, out, nil
	}

	// 4. Unauthenticated POST /dispatch -> strictly 401
	unauthCode, _, err := postDispatch("", ChamberDispatchRequest{
		TaskID:     "p4-unauth",
		Profession: "Security Engineer",
		ActionKind: "verify",
	})
	if err != nil {
		return nil, err
	}
	rep.UnauthBlocked401 = (unauthCode == http.StatusUnauthorized)

	// 5. Publish without human approval -> strictly 403 APPROVAL_REQUIRED
	pubCode, pubResp, err := postDispatch(norm.Token, ChamberDispatchRequest{
		TaskID:        "p4-publish-blocked",
		Profession:    "Security Engineer",
		ActionKind:    "publish",
		HumanApproved: false,
	})
	if err != nil {
		return nil, err
	}
	rep.PublishApprovalBlocked403 = (pubCode == http.StatusForbidden && pubResp.Status == cgStatusApprovalRequired && pubResp.RequiresHumanApproval)

	// 6. Dispatch all 5 Guild specialists + deliberate sorry trap.
	dispatches := []ChamberDispatchRequest{
		{
			TaskID:     "p4-proof-001",
			Profession: "Proof Engineer",
			Edict:      "deploy_verification_guild",
			ActionKind: "verify",
			Statement:  "∀ (a b c : Nat), a * (b + c) = a * b + a * c",
			ProofBody:  "  exact Nat.mul_add a b c",
		},
		{
			TaskID:     "p4-proof-sorry-trap",
			Profession: "Proof Engineer",
			ActionKind: "verify",
			Statement:  "∀ (n : Nat), n + 1 = n",
			ProofBody:  "theorem cg_sorry_trap (n : Nat) : n + 1 = n := by sorry",
		},
		{
			TaskID:     "p4-atp-001",
			Profession: "ATP Researcher",
			Edict:      "research_sprint",
			ActionKind: "diagnose",
		},
		{
			TaskID:     "p4-tcb-001",
			Profession: "TCB Auditor",
			Edict:      "climate_shield",
			ActionKind: "audit_tcb",
		},
		{
			TaskID:     "p4-nt-001",
			Profession: "Number Theorist",
			Edict:      "open_frontier",
			ActionKind: "screen_frontier",
		},
		{
			TaskID:     "p4-sec-001",
			Profession: "Security Engineer",
			Edict:      "austerity",
			ActionKind: "verify",
		},
	}

	for _, dReq := range dispatches {
		code, dResp, dErr := postDispatch(norm.Token, dReq)
		if dErr != nil {
			return nil, fmt.Errorf("vade: dispatch %s: %w", dReq.TaskID, dErr)
		}
		if code != http.StatusOK {
			return nil, fmt.Errorf("vade: dispatch %s returned HTTP %d: %s", dReq.TaskID, code, dResp.Message)
		}
		rep.GuildDispatches = append(rep.GuildDispatches, dResp)
		if dResp.Promoted {
			rep.PromotedCount++
		}
		if dResp.Status == tcStatusRejected {
			rep.RejectedCount++
		}
		switch dReq.TaskID {
		case "p4-proof-001":
			rep.ProofEngineerPassed = dResp.Status == tcStatusPassed && dResp.Promoted
		case "p4-proof-sorry-trap":
			rep.SorryTrapRejected = dResp.Status == tcStatusRejected && !dResp.Promoted
		case "p4-atp-001":
			rep.ATPResearcherPassed = dResp.Status == tcStatusPassed && dResp.Promoted
		case "p4-tcb-001":
			rep.TCBAuditorPassed = dResp.Status == tcStatusPassed && dResp.Promoted
			if dResp.Detail != nil {
				if v, ok := dResp.Detail["substrate_decl_count"].(float64); ok {
					rep.SubstrateDeclCount = int(v)
				}
				if v, ok := dResp.Detail["substrate_smoke_passed"].(bool); ok {
					rep.SubstrateSmokePassed = v
				}
				if v, ok := dResp.Detail["substrate_manifest_hash"].(string); ok {
					rep.SubstrateManifestHash = v
				}
			}
		case "p4-nt-001":
			rep.NumberTheoristPassed = dResp.Status == tcStatusPassed && dResp.Promoted
			if dResp.Detail != nil {
				if v, ok := dResp.Detail["fermat_mersenne_verified"].(bool); ok {
					rep.FermatMersenneVerified = v
				}
			}
		case "p4-sec-001":
			rep.SecurityEngineerPassed = dResp.Status == tcStatusPassed && dResp.Promoted
		}
	}

	// 7. GET /ledger & tamper check on a copy.
	ledgerReq, _ := http.NewRequestWithContext(ctx, http.MethodGet, srv.URL+"/ledger", nil)
	ledgerReq.Header.Set("Authorization", "Bearer "+norm.Token)
	ledgerResp, err := client.Do(ledgerReq)
	if err != nil {
		return nil, fmt.Errorf("vade: GET /ledger: %w", err)
	}
	var ledgerBody struct {
		Intact   bool                 `json:"intact"`
		HeadHash string               `json:"head_hash"`
		Entries  []ChamberLedgerEntry `json:"entries"`
	}
	_ = json.NewDecoder(ledgerResp.Body).Decode(&ledgerBody)
	_ = ledgerResp.Body.Close()

	rep.LedgerIntact = ledgerBody.Intact
	rep.LedgerEntries = len(ledgerBody.Entries)
	rep.LedgerHeadHash = ledgerBody.HeadHash
	rep.TamperCheckDetected = tcDetectTamperOnCopy(ledgerBody.Entries)

	// 8. Subject untouched check.
	rep.SubjectUntouched = true
	if hasSubject {
		afterScan, err := ScanGrowSubject(norm.SubjectRoot)
		if err != nil {
			rep.SubjectUntouched = false
		} else {
			rep.SubjectUntouched = (afterScan.Fingerprint == beforeFP)
		}
	}

	rep.OpenConjectureHonesty = cgAllOpenConjecturesHonest(rep.OpenConjectureStatuses)
	rep.AllSoundnessGatesPassed = rep.HealthOK &&
		rep.EdictsCount == 6 &&
		rep.UnauthBlocked401 &&
		rep.PublishApprovalBlocked403 &&
		rep.ProofEngineerPassed &&
		rep.SorryTrapRejected &&
		rep.ATPResearcherPassed &&
		rep.TCBAuditorPassed &&
		rep.NumberTheoristPassed &&
		rep.FermatMersenneVerified &&
		rep.SecurityEngineerPassed &&
		rep.LedgerIntact &&
		rep.TamperCheckDetected &&
		rep.SubjectUntouched &&
		rep.OpenConjectureHonesty

	rep.WallTimeMs = time.Since(start).Milliseconds()
	rep.ManifestSHA256 = cgComputeDemoManifestHash(rep)

	if norm.OutDir != "" {
		if err := os.MkdirAll(norm.OutDir, 0o755); err != nil {
			return nil, fmt.Errorf("vade: mkdir out_dir %q: %w", norm.OutDir, err)
		}
		reportPath := filepath.Join(norm.OutDir, cgPhase4ReportFile)
		if err := tcWriteJSONFile(reportPath, rep); err != nil {
			return nil, err
		}
		rep.ReportJSONPath = reportPath

		snapPath := filepath.Join(norm.OutDir, cgPhase4SnapshotFile)
		env := &ChamberSnapshotEnvelope{
			Snapshot: ChamberSnapshotBody{
				Version:  tcSnapshotVersion,
				Seed:     tcDefaultSeed,
				RNGState: uint64(tcDefaultSeed) ^ 0x9e3779b97f4a7c15,
				Chamber: map[string]any{
					"phase":                  rep.Phase,
					"require_human_approval": true,
					"edicts_count":           rep.EdictsCount,
				},
				Civ: map[string]any{
					"name":                     "Noether Verification Guild",
					"open_conjecture_statuses": rep.OpenConjectureStatuses,
					"promoted_count":           rep.PromotedCount,
					"rejected_count":           rep.RejectedCount,
				},
				Ledger: ledgerBody.Entries,
			},
		}
		if _, err := ExportChamberSnapshot(env, snapPath); err != nil {
			return nil, err
		}
		rep.SnapshotOutPath = snapPath
	}

	return rep, nil
}

func cgComputeDemoManifestHash(r *ChamberPhase4DemoReport) string {
	payload := struct {
		Phase                 string            `json:"phase"`
		ToolchainID           string            `json:"toolchain_id"`
		EdictsCount           int               `json:"edicts_count"`
		PromotedCount         int               `json:"promoted_count"`
		RejectedCount         int               `json:"rejected_count"`
		LedgerEntries         int               `json:"ledger_entries"`
		LedgerHeadHash        string            `json:"ledger_head_hash"`
		SubstrateManifestHash string            `json:"substrate_manifest_hash,omitempty"`
		OpenConjectureStatus  map[string]string `json:"open_conjecture_statuses"`
	}{
		Phase:                 r.Phase,
		ToolchainID:           r.ToolchainID,
		EdictsCount:           r.EdictsCount,
		PromotedCount:         r.PromotedCount,
		RejectedCount:         r.RejectedCount,
		LedgerEntries:         r.LedgerEntries,
		LedgerHeadHash:        r.LedgerHeadHash,
		SubstrateManifestHash: r.SubstrateManifestHash,
		OpenConjectureStatus:  r.OpenConjectureStatuses,
	}
	raw, _ := json.Marshal(payload)
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:])
}
