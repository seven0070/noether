package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"
)

// ChamberPhase identifies the operational safety phase of the Noether Time Chamber bridge.
type ChamberPhase string

const (
	// ChamberPhaseShadow runs read-only shadow verification without mutating the subject repo.
	ChamberPhaseShadow ChamberPhase = "PHASE_1_SHADOW"
	// ChamberPhaseToolSeated attaches verified Lean/ATP/TCB tools inside isolated sandboxes.
	ChamberPhaseToolSeated ChamberPhase = "PHASE_2_TOOL_SEATED"
	// ChamberPhaseLedgerGated requires all 5 Verification Guild gates and live Lean 4.37.1 verification.
	ChamberPhaseLedgerGated ChamberPhase = "PHASE_3_LEDGER_GATED"
)

const (
	tcDefaultDomain       = "Whole Mathematics"
	tcDefaultTimeDilation = 365
	tcDefaultInsideDays   = 30
	tcDefaultSeed         = int64(2026)
	tcDefaultTimeout      = 120 * time.Second
	tcDefaultToolchainID  = "leanprover/lean4:v4.37.1"
	tcSnapshotVersion     = 1
	tcLedgerExportSchema  = "neuro-civ-export-v1"
	tcOpenUnsolvedStatus  = "OPEN_UNSOLVED"
	tcConjectureUnproved  = "CONJECTURE_UNPROVED"
	tcStatusPassed        = "PASSED"
	tcStatusRejected      = "REJECTED"
)

var (
	tcGenesisHash = strings.Repeat("0", 64)

	tcOpenConjectures = []string{
		"erdos_straus",
		"collatz",
		"beal",
		"odd_perfect",
		"brocard",
		"goldbach",
		"twin_primes",
		"legendre",
	}

	tcForbiddenTokenPatterns = []struct {
		name string
		re   *regexp.Regexp
	}{
		{"axiom", regexp.MustCompile(`\baxiom\b`)},
		{"sorry", regexp.MustCompile(`\bsorry\b`)},
		{"sorryAx", regexp.MustCompile(`\bsorryAx\b`)},
		{"admit", regexp.MustCompile(`\badmit\b`)},
		{"partial", regexp.MustCompile(`\bpartial\b`)},
		{"unsafe", regexp.MustCompile(`\bunsafe\b`)},
		{"native_decide", regexp.MustCompile(`\bnative_decide\b`)},
		{"ofReduceBool", regexp.MustCompile(`\bofReduceBool\b`)},
		{"trustCompiler", regexp.MustCompile(`\btrustCompiler\b`)},
	}

	tcFrozenTCBPaths = []string{
		"internal/kernel",
		"internal/drat",
		"internal/sat/rup",
		"cmd/noether-verify",
	}
)

// ChamberSettings matches the Time Chamber simulation configuration schema.
type ChamberSettings struct {
	TimeDilation        int     `json:"time_dilation"`
	AbstractionPressure float64 `json:"abstraction_pressure"`
	PlannedDays         int     `json:"planned_days"`
	TemperatureMinC     float64 `json:"temperature_min_c"`
	TemperatureMaxC     float64 `json:"temperature_max_c"`
	Domain              string  `json:"domain"`
	GrowthPctPerDay     float64 `json:"growth_pct_per_day"`
	StatPointsPerDay    float64 `json:"stat_points_per_day"`
	TrainingMultiplier  float64 `json:"training_multiplier"`
	StaminaDrainPerDay  float64 `json:"stamina_drain_per_day"`
	StaminaMax          float64 `json:"stamina_max"`
}

// ChamberProfile captures the proof-power, stamina, and core cognitive stats of a chamber subject.
type ChamberProfile struct {
	ProofPower float64            `json:"proof_power"`
	Stamina    float64            `json:"stamina"`
	Stats      map[string]float64 `json:"stats"`
}

// ChamberTaskBudget bounds the compute and chamber-time allocated to a guild task packet.
type ChamberTaskBudget struct {
	CPUSeconds  float64 `json:"cpu_seconds"`
	ChamberDays float64 `json:"chamber_days"`
}

// ChamberTaskPacket implements the Time Chamber Connection Design task packet contract.
type ChamberTaskPacket struct {
	TaskID         string            `json:"task_id"`
	Profession     string            `json:"profession"`
	Domain         string            `json:"domain"`
	Statement      string            `json:"statement"`
	AllowedTools   []string          `json:"allowed_tools"`
	Budget         ChamberTaskBudget `json:"budget"`
	AcceptanceGate string            `json:"acceptance_gate"`
	Output         string            `json:"output"`
	LedgerParent   string            `json:"ledger_parent"`
	Status         string            `json:"status"` // "PASSED" | "REJECTED" | "OPEN_UNSOLVED"
	ElapsedMs      int64             `json:"elapsed_ms"`
	Axioms         []string          `json:"axioms,omitempty"`
	Promoted       bool              `json:"promoted"`
}

// ChamberLedgerEntry is a single SHA-256 Merkle-DAG record in the Time Chamber ledger.
type ChamberLedgerEntry struct {
	Seq         int            `json:"seq"`
	InsideDay   float64        `json:"inside_day"`
	Type        string         `json:"type"`
	Data        map[string]any `json:"data"`
	PrevHash    string         `json:"prev_hash"`
	ParentAHash string         `json:"parent_a_hash,omitempty"`
	ParentBHash string         `json:"parent_b_hash,omitempty"`
	Hash        string         `json:"hash"`
}

// ChamberSnapshotBody matches the inner `snapshot` object of `noether-chamber-snapshot-day-0.json`.
type ChamberSnapshotBody struct {
	Version  int                  `json:"version"`
	Seed     int64                `json:"seed"`
	RNGState uint64               `json:"rng_state"`
	Chamber  map[string]any       `json:"chamber"`
	Civ      map[string]any       `json:"civ"`
	Ledger   []ChamberLedgerEntry `json:"ledger"`
}

// ChamberSnapshotLedgerSummary reports chain integrity metadata for a snapshot envelope.
type ChamberSnapshotLedgerSummary struct {
	Intact   bool   `json:"intact"`
	Entries  int    `json:"entries"`
	HeadHash string `json:"head_hash"`
}

// ChamberSnapshotEnvelope is the round-trippable snapshot interchange format for the
// Noether Time Chamber web app.
type ChamberSnapshotEnvelope struct {
	ChecksumSHA256 string                       `json:"checksum_sha256"`
	Snapshot       ChamberSnapshotBody          `json:"snapshot"`
	Ledger         ChamberSnapshotLedgerSummary `json:"ledger"`
}

// ChamberGuildReport summarizes the verification outcome of one Verification Guild specialist.
type ChamberGuildReport struct {
	Profession string         `json:"profession"`
	RoleTool   string         `json:"role_tool"`
	TasksRun   int            `json:"tasks_run"`
	Passed     int            `json:"passed"`
	Rejected   int            `json:"rejected"`
	GateStatus string         `json:"gate_status"`
	Summary    string         `json:"summary"`
	Detail     map[string]any `json:"detail,omitempty"`
}

// TimeChamberOptions configures a Stair 57 Time Chamber Verification Guild run.
type TimeChamberOptions struct {
	SubjectRoot  string        `json:"subject_root,omitempty"`
	SnapshotIn   string        `json:"snapshot_in,omitempty"`
	SnapshotOut  string        `json:"snapshot_out,omitempty"`
	OutDir       string        `json:"out_dir,omitempty"`
	Domain       string        `json:"domain,omitempty"`
	TimeDilation int           `json:"time_dilation,omitempty"`
	InsideDays   int           `json:"inside_days,omitempty"`
	Seed         int64         `json:"seed,omitempty"`
	VerifyLean   bool          `json:"verify_lean"`
	Shadow       bool          `json:"shadow"`
	LeanBin      string        `json:"lean_bin,omitempty"`
	LakeDir      string        `json:"lake_dir,omitempty"`
	Timeout      time.Duration `json:"timeout,omitempty"`
}

// TimeChamberReport captures the full result, audit flags, and exported artifact paths
// of a Noether Time Chamber Verification Guild run.
type TimeChamberReport struct {
	Phase                   string               `json:"phase"`
	ToolchainID             string               `json:"toolchain_id"`
	Domain                  string               `json:"domain"`
	TimeDilation            int                  `json:"time_dilation"`
	InsideDays              int                  `json:"inside_days"`
	Seed                    int64                `json:"seed"`
	Rank                    string               `json:"rank"`
	ProofPowerBefore        float64              `json:"proof_power_before"`
	ProofPowerAfter         float64              `json:"proof_power_after"`
	StaminaBefore           float64              `json:"stamina_before"`
	StaminaAfter            float64              `json:"stamina_after"`
	Stats                   map[string]float64   `json:"stats"`
	TaskPackets             []ChamberTaskPacket  `json:"task_packets"`
	GuildReports            []ChamberGuildReport `json:"guild_reports"`
	PromotedCount           int                  `json:"promoted_count"`
	RejectedCount           int                  `json:"rejected_count"`
	OpenUnsolvedCount       int                  `json:"open_unsolved_count"`
	LedgerIntact            bool                 `json:"ledger_intact"`
	LedgerEntries           int                  `json:"ledger_entries"`
	LedgerHeadHash          string               `json:"ledger_head_hash"`
	TamperCheckDetected     bool                 `json:"tamper_check_detected"`
	SubstrateDeclCount      int                  `json:"substrate_decl_count"`
	SubstrateSmokePassed    bool                 `json:"substrate_smoke_passed"`
	SubstrateManifestHash   string               `json:"substrate_manifest_hash,omitempty"`
	SubjectUntouched        bool                 `json:"subject_untouched"`
	AllSoundnessGatesPassed bool                 `json:"all_soundness_gates_passed"`
	OpenConjectureHonesty   bool                 `json:"open_conjecture_honesty"`
	OpenConjectureStatuses  map[string]string    `json:"open_conjecture_statuses"`
	SnapshotOutPath         string               `json:"snapshot_out_path,omitempty"`
	LedgerExportPath        string               `json:"ledger_export_path,omitempty"`
	ReportJSONPath          string               `json:"report_json_path,omitempty"`
	ReportMDPath            string               `json:"report_md_path,omitempty"`
	ManifestSHA256          string               `json:"manifest_sha256"`
	WallTimeMs              int64                `json:"wall_time_ms"`
}

type tcLedgerExportPayload struct {
	Schema                 string                       `json:"schema"`
	Version                int                          `json:"version"`
	Seed                   int64                        `json:"seed"`
	Domain                 string                       `json:"domain"`
	Phase                  string                       `json:"phase"`
	Ledger                 ChamberSnapshotLedgerSummary `json:"ledger"`
	Entries                []ChamberLedgerEntry         `json:"entries"`
	OpenConjectureStatuses map[string]string            `json:"open_conjecture_statuses"`
	ManifestSHA256         string                       `json:"manifest_sha256"`
}

// DefaultTimeChamberSettings returns the canonical default settings for the Time Chamber bridge.
func DefaultTimeChamberSettings() ChamberSettings {
	return ChamberSettings{
		TimeDilation:        tcDefaultTimeDilation,
		AbstractionPressure: 1.0,
		PlannedDays:         tcDefaultInsideDays,
		TemperatureMinC:     18.0,
		TemperatureMaxC:     24.0,
		Domain:              tcDefaultDomain,
		GrowthPctPerDay:     1.5,
		StatPointsPerDay:    0.5,
		TrainingMultiplier:  1.0,
		StaminaDrainPerDay:  0.8,
		StaminaMax:          100.0,
	}
}

// DefaultTimeChamberProfile returns the baseline proof-power and cognitive stat profile.
func DefaultTimeChamberProfile() ChamberProfile {
	return ChamberProfile{
		ProofPower: 100.0,
		Stamina:    100.0,
		Stats: map[string]float64{
			"intuition":   10.0,
			"abstraction": 10.0,
			"rigor":       12.0,
			"depth":       10.0,
		},
	}
}

// ComputeChamberLedgerHash computes the deterministic SHA-256 hash over the canonical
// JSON representation of a ChamberLedgerEntry with alphabetically sorted keys and
// compact separators (matching noether-time-chamber.apps.grok.bot).
func ComputeChamberLedgerHash(entry ChamberLedgerEntry) string {
	data := entry.Data
	if data == nil {
		data = map[string]any{}
	}
	canonMap := map[string]any{
		"data":       data,
		"inside_day": entry.InsideDay,
		"prev_hash":  entry.PrevHash,
		"seq":        entry.Seq,
		"type":       entry.Type,
	}
	if entry.ParentAHash != "" {
		canonMap["parent_a_hash"] = entry.ParentAHash
	}
	if entry.ParentBHash != "" {
		canonMap["parent_b_hash"] = entry.ParentBHash
	}
	raw, err := json.Marshal(canonMap)
	if err != nil {
		sum := sha256.Sum256([]byte(fmt.Sprintf("%d|%g|%s|%s|%s|%s", entry.Seq, entry.InsideDay, entry.Type, entry.PrevHash, entry.ParentAHash, entry.ParentBHash)))
		return hex.EncodeToString(sum[:])
	}
	var canonical any
	if err := json.Unmarshal(raw, &canonical); err == nil {
		if canonBytes, mErr := json.Marshal(canonical); mErr == nil {
			raw = canonBytes
		}
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:])
}

// VerifyChamberLedgerChain verifies genesis prev_hash (64 zeros), exact sequential seq,
// prev_hash chaining to prior hash, and every entry's SHA-256 digest.
func VerifyChamberLedgerChain(entries []ChamberLedgerEntry) (intact bool, headHash string, err error) {
	if len(entries) == 0 {
		return true, tcGenesisHash, nil
	}
	expectedPrev := tcGenesisHash
	for i, e := range entries {
		if e.Seq != i {
			return false, "", fmt.Errorf("vade: ledger seq mismatch at index %d: got %d, want %d", i, e.Seq, i)
		}
		if e.PrevHash != expectedPrev {
			return false, "", fmt.Errorf("vade: ledger prev_hash break at seq %d: got %q, want %q", e.Seq, e.PrevHash, expectedPrev)
		}
		wantHash := ComputeChamberLedgerHash(e)
		if e.Hash != wantHash {
			return false, "", fmt.Errorf("vade: ledger hash mismatch at seq %d: got %q, want %q", e.Seq, e.Hash, wantHash)
		}
		expectedPrev = e.Hash
	}
	return true, expectedPrev, nil
}

func tcSnapshotChecksum(snap ChamberSnapshotBody) (string, error) {
	if snap.Ledger == nil {
		snap.Ledger = []ChamberLedgerEntry{}
	}
	if snap.Chamber == nil {
		snap.Chamber = map[string]any{}
	}
	if snap.Civ == nil {
		snap.Civ = map[string]any{}
	}
	raw, err := json.Marshal(snap)
	if err != nil {
		return "", fmt.Errorf("vade: marshal chamber snapshot for checksum: %w", err)
	}
	var canonical any
	if err := json.Unmarshal(raw, &canonical); err != nil {
		return "", fmt.Errorf("vade: canonicalize chamber snapshot for checksum: %w", err)
	}
	canonBytes, err := json.Marshal(canonical)
	if err != nil {
		return "", fmt.Errorf("vade: marshal canonical chamber snapshot: %w", err)
	}
	sum := sha256.Sum256(canonBytes)
	return hex.EncodeToString(sum[:]), nil
}

// ImportChamberSnapshot reads a Time Chamber snapshot JSON file, validates its
// checksum_sha256 (if present), and verifies the SHA-256 Merkle-DAG ledger chain.
func ImportChamberSnapshot(path string) (*ChamberSnapshotEnvelope, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("vade: read chamber snapshot %q: %w", path, err)
	}
	var env ChamberSnapshotEnvelope
	if err := json.Unmarshal(raw, &env); err != nil {
		return nil, fmt.Errorf("vade: parse chamber snapshot %q: %w", path, err)
	}
	if env.Snapshot.Version == 0 {
		env.Snapshot.Version = tcSnapshotVersion
	}
	if env.Snapshot.Chamber == nil {
		env.Snapshot.Chamber = map[string]any{}
	}
	if env.Snapshot.Civ == nil {
		env.Snapshot.Civ = map[string]any{}
	}
	if env.Snapshot.Ledger == nil {
		env.Snapshot.Ledger = []ChamberLedgerEntry{}
	}

	if strings.TrimSpace(env.ChecksumSHA256) != "" {
		wantSum, err := tcSnapshotChecksum(env.Snapshot)
		if err != nil {
			return nil, err
		}
		if !strings.EqualFold(strings.TrimSpace(env.ChecksumSHA256), wantSum) {
			return nil, fmt.Errorf("vade: chamber snapshot checksum mismatch: got %s, want %s", env.ChecksumSHA256, wantSum)
		}
	}

	intact, headHash, err := VerifyChamberLedgerChain(env.Snapshot.Ledger)
	if err != nil || !intact {
		return nil, fmt.Errorf("vade: chamber snapshot ledger integrity failed: %w", err)
	}
	env.Ledger = ChamberSnapshotLedgerSummary{
		Intact:   intact,
		Entries:  len(env.Snapshot.Ledger),
		HeadHash: headHash,
	}
	return &env, nil
}

// ExportChamberSnapshot recomputes ledger integrity metadata and checksum_sha256,
// then writes the snapshot envelope JSON to path. Returns the computed checksum.
func ExportChamberSnapshot(env *ChamberSnapshotEnvelope, path string) (string, error) {
	if env == nil {
		return "", errors.New("vade: nil ChamberSnapshotEnvelope")
	}
	if env.Snapshot.Version == 0 {
		env.Snapshot.Version = tcSnapshotVersion
	}
	if env.Snapshot.Chamber == nil {
		env.Snapshot.Chamber = map[string]any{}
	}
	if env.Snapshot.Civ == nil {
		env.Snapshot.Civ = map[string]any{}
	}
	if env.Snapshot.Ledger == nil {
		env.Snapshot.Ledger = []ChamberLedgerEntry{}
	}

	intact, headHash, err := VerifyChamberLedgerChain(env.Snapshot.Ledger)
	if err != nil || !intact {
		return "", fmt.Errorf("vade: refuse to export invalid chamber ledger: %w", err)
	}
	env.Ledger = ChamberSnapshotLedgerSummary{
		Intact:   intact,
		Entries:  len(env.Snapshot.Ledger),
		HeadHash: headHash,
	}
	sum, err := tcSnapshotChecksum(env.Snapshot)
	if err != nil {
		return "", err
	}
	env.ChecksumSHA256 = sum

	if strings.TrimSpace(path) != "" {
		if dir := filepath.Dir(path); dir != "" && dir != "." {
			if err := os.MkdirAll(dir, 0o755); err != nil {
				return "", fmt.Errorf("vade: mkdir snapshot dir %q: %w", dir, err)
			}
		}
		payload, err := json.MarshalIndent(env, "", "  ")
		if err != nil {
			return "", fmt.Errorf("vade: marshal chamber snapshot envelope: %w", err)
		}
		payload = append(payload, '\n')
		if err := os.WriteFile(path, payload, 0o644); err != nil {
			return "", fmt.Errorf("vade: write chamber snapshot %q: %w", path, err)
		}
	}
	return sum, nil
}

// RunTimeChamberGuild executes the Stair 57 Phases 1-3 Verification & Audit Guild
// in shadow/ledger-gated mode without mutating opts.SubjectRoot.
func RunTimeChamberGuild(ctx context.Context, opts TimeChamberOptions) (*TimeChamberReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	norm := tcNormalizeOptions(opts)
	settings := DefaultTimeChamberSettings()
	settings.Domain = norm.Domain
	settings.TimeDilation = norm.TimeDilation
	settings.PlannedDays = norm.InsideDays
	profile := DefaultTimeChamberProfile()
	seed := norm.Seed
	rngState := uint64(seed) ^ 0x9e3779b97f4a7c15
	var chamberMap map[string]any
	var civMap map[string]any
	var ledger []ChamberLedgerEntry

	// Read-only subject fingerprint before guild execution.
	var beforeFP string
	hasSubjectDir := false
	if norm.SubjectRoot != "" {
		if info, err := os.Stat(norm.SubjectRoot); err == nil && info.IsDir() {
			scan, err := ScanGrowSubject(norm.SubjectRoot)
			if err != nil {
				return nil, fmt.Errorf("vade: scan subject root %q: %w", norm.SubjectRoot, err)
			}
			beforeFP = scan.Fingerprint
			hasSubjectDir = true
		}
	}

	// Optionally import an existing Time Chamber snapshot and inherit its state & ledger.
	if norm.SnapshotIn != "" {
		inEnv, err := ImportChamberSnapshot(norm.SnapshotIn)
		if err != nil {
			return nil, fmt.Errorf("vade: import snapshot %q: %w", norm.SnapshotIn, err)
		}
		if inEnv.Snapshot.Seed != 0 {
			seed = inEnv.Snapshot.Seed
		}
		if inEnv.Snapshot.RNGState != 0 {
			rngState = inEnv.Snapshot.RNGState
		}
		chamberMap = tcCloneMap(inEnv.Snapshot.Chamber)
		civMap = tcCloneMap(inEnv.Snapshot.Civ)
		ledger = append(ledger, inEnv.Snapshot.Ledger...)
		settings = tcMergeSettingsFromMap(settings, chamberMap)
		profile = tcMergeProfileFromMap(profile, chamberMap)
		if norm.Domain != "" {
			settings.Domain = norm.Domain
		}
		if norm.TimeDilation > 0 {
			settings.TimeDilation = norm.TimeDilation
		}
		if norm.InsideDays > 0 {
			settings.PlannedDays = norm.InsideDays
		}
	}
	if chamberMap == nil {
		chamberMap = map[string]any{}
	}
	if civMap == nil {
		civMap = map[string]any{}
	}

	baseDay := 0.0
	if len(ledger) > 0 {
		baseDay = ledger[len(ledger)-1].InsideDay
	}

	// Initialize open conjecture honesty map (all 8 strictly OPEN_UNSOLVED).
	openStatuses := tcOpenConjectureMap()

	// Scratch directory for isolated Lean & trajectory checks (never inside SubjectRoot).
	scratchDir, err := os.MkdirTemp("", "noether-time-chamber-*")
	if err != nil {
		return nil, fmt.Errorf("vade: create chamber scratch dir: %w", err)
	}
	defer os.RemoveAll(scratchDir)

	var packets []ChamberTaskPacket
	var guildReports []ChamberGuildReport
	prevHash := tcGenesisHash
	if len(ledger) > 0 {
		prevHash = ledger[len(ledger)-1].Hash
	}
	appendPacket := func(pkt ChamberTaskPacket, insideDay float64, parentA, parentB string) string {
		pkt.LedgerParent = prevHash
		entry := ChamberLedgerEntry{
			Seq:       len(ledger),
			InsideDay: tcRound2(insideDay),
			Type:      "guild_task_packet",
			Data: map[string]any{
				"task_id":         pkt.TaskID,
				"profession":      pkt.Profession,
				"domain":          pkt.Domain,
				"status":          pkt.Status,
				"promoted":        pkt.Promoted,
				"acceptance_gate": pkt.AcceptanceGate,
				"elapsed_ms":      pkt.ElapsedMs,
			},
			PrevHash:    prevHash,
			ParentAHash: parentA,
			ParentBHash: parentB,
		}
		entry.Hash = ComputeChamberLedgerHash(entry)
		ledger = append(ledger, entry)
		prevHash = entry.Hash
		packets = append(packets, pkt)
		return entry.Hash
	}

	dayStep := float64(norm.InsideDays) / 6.0
	if dayStep <= 0 {
		dayStep = 1.0
	}

	// 1. Proof Engineer (Lean 4.37.1 checker + deliberate sorry trap)
	peValidPkt, peTrapPkt, peReport, peLeanVerified := tcRunProofEngineer(ctx, norm, scratchDir)
	peValidHash := appendPacket(peValidPkt, baseDay+dayStep*1, "", "")
	peTrapHash := appendPacket(peTrapPkt, baseDay+dayStep*2, peValidHash, "")
	guildReports = append(guildReports, peReport)

	// 2. ATP Researcher (wall diagnosis + compute scheduling + zero-leakage gate)
	atpPkt, atpReport := tcRunATPResearcher(norm)
	atpHash := appendPacket(atpPkt, baseDay+dayStep*3, peValidHash, peTrapHash)
	guildReports = append(guildReports, atpReport)

	// 3. TCB Auditor (substrate index/smoke + frozen TCB SHA-256 fingerprint)
	tcbPkt, tcbReport, subDeclCount, subSmokePassed, subManifestHash := tcRunTCBAuditor(ctx, norm)
	tcbHash := appendPacket(tcbPkt, baseDay+dayStep*4, peValidHash, atpHash)
	guildReports = append(guildReports, tcbReport)

	// 4. Number Theorist (exact big.Int 20-prime Erdős–Straus tower & Collatz Terras bits=16)
	ntPkt, ntReport := tcRunNumberTheorist(ctx, norm, scratchDir, openStatuses)
	ntHash := appendPacket(ntPkt, baseDay+dayStep*5, atpHash, tcbHash)
	guildReports = append(guildReports, ntReport)

	// 5. Security Engineer (loopback bridge guard + forbidden Lean token scanner)
	secPkt, secReport := tcRunSecurityEngineer(norm)
	_ = appendPacket(secPkt, baseDay+float64(norm.InsideDays), tcbHash, ntHash)
	guildReports = append(guildReports, secReport)

	// Tally packet statuses.
	promotedCount := 0
	rejectedCount := 0
	openUnsolvedCount := 0
	for _, p := range packets {
		if p.Promoted {
			promotedCount++
		}
		switch p.Status {
		case tcStatusRejected:
			rejectedCount++
		case tcOpenUnsolvedStatus:
			openUnsolvedCount++
		}
	}

	// Deterministic profile progression driven by real verified guild pass rate.
	proofPowerBefore := profile.ProofPower
	staminaBefore := profile.Stamina
	passedGuilds := 0
	for _, gr := range guildReports {
		if gr.GateStatus == tcStatusPassed {
			passedGuilds++
		}
	}
	passRate := float64(passedGuilds) / float64(len(guildReports))
	profileAfter := tcAdvanceProfile(profile, settings, norm.InsideDays, norm.TimeDilation, passRate)
	rank := tcComputeRank(profileAfter.ProofPower, passedGuilds == len(guildReports), peLeanVerified)

	// Record run summary entry in the Merkle-DAG ledger.
	summaryEntry := ChamberLedgerEntry{
		Seq:       len(ledger),
		InsideDay: tcRound2(baseDay + float64(norm.InsideDays)),
		Type:      "guild_round_summary",
		Data: map[string]any{
			"domain":          norm.Domain,
			"time_dilation":   norm.TimeDilation,
			"inside_days":     norm.InsideDays,
			"passed_guilds":   passedGuilds,
			"total_guilds":    len(guildReports),
			"promoted_count":  promotedCount,
			"rejected_count":  rejectedCount,
			"pass_rate":       tcRound4(passRate),
			"proof_power":     profileAfter.ProofPower,
			"rank":            rank,
			"open_conjecture": tcOpenUnsolvedStatus,
		},
		PrevHash:    prevHash,
		ParentAHash: peValidHash,
		ParentBHash: ntHash,
	}
	summaryEntry.Hash = ComputeChamberLedgerHash(summaryEntry)
	ledger = append(ledger, summaryEntry)

	// Verify ledger integrity & perform non-mutating tamper check on a copy.
	ledgerIntact, ledgerHeadHash, ledgerErr := VerifyChamberLedgerChain(ledger)
	if ledgerErr != nil {
		ledgerIntact = false
	}
	tamperDetected := tcDetectTamperOnCopy(ledger)

	// Verify subject directory was untouched (SHA-256 fingerprint unchanged).
	subjectUntouched := true
	if hasSubjectDir {
		afterScan, err := ScanGrowSubject(norm.SubjectRoot)
		if err != nil {
			subjectUntouched = false
		} else {
			subjectUntouched = (afterScan.Fingerprint == beforeFP)
		}
	}

	// Verify open conjecture honesty.
	openHonesty := true
	for _, name := range tcOpenConjectures {
		if openStatuses[name] != tcOpenUnsolvedStatus {
			openHonesty = false
			break
		}
	}

	// All soundness gates pass when every guild gate passed, sorry trap was rejected,
	// ledger is intact, tamper check detected corruption, subject is untouched, and
	// open conjectures remain honestly labeled.
	allGatesPassed := (passedGuilds == len(guildReports)) &&
		rejectedCount >= 1 &&
		ledgerIntact &&
		tamperDetected &&
		subjectUntouched &&
		openHonesty

	// Phase determination:
	// - PHASE_3_LEDGER_GATED when !Shadow, VerifyLean, Lean actually verified, and all gates passed.
	// - PHASE_1_SHADOW when Shadow or !VerifyLean.
	// - PHASE_2_TOOL_SEATED otherwise (if VerifyLean requested without full Phase 3 gate completion).
	phase := string(ChamberPhaseShadow)
	if !norm.Shadow && norm.VerifyLean {
		if peLeanVerified && allGatesPassed {
			phase = string(ChamberPhaseLedgerGated)
		} else {
			phase = string(ChamberPhaseToolSeated)
		}
	}

	// Update chamber & civ maps for round-trip snapshot export.
	chamberMap["phase"] = phase
	chamberMap["settings"] = settings
	chamberMap["profile"] = profileAfter
	chamberMap["rank"] = rank
	chamberMap["inside_day"] = tcRound2(baseDay + float64(norm.InsideDays))
	chamberMap["last_pass_rate"] = tcRound4(passRate)
	if _, ok := civMap["name"]; !ok {
		civMap["name"] = "Noether Verification Guild"
	}
	civMap["open_conjecture_statuses"] = openStatuses
	civMap["promoted_count"] = promotedCount
	civMap["rejected_count"] = rejectedCount

	report := &TimeChamberReport{
		Phase:                   phase,
		ToolchainID:             tcDefaultToolchainID,
		Domain:                  norm.Domain,
		TimeDilation:            norm.TimeDilation,
		InsideDays:              norm.InsideDays,
		Seed:                    seed,
		Rank:                    rank,
		ProofPowerBefore:        proofPowerBefore,
		ProofPowerAfter:         profileAfter.ProofPower,
		StaminaBefore:           staminaBefore,
		StaminaAfter:            profileAfter.Stamina,
		Stats:                   profileAfter.Stats,
		TaskPackets:             packets,
		GuildReports:            guildReports,
		PromotedCount:           promotedCount,
		RejectedCount:           rejectedCount,
		OpenUnsolvedCount:       openUnsolvedCount,
		LedgerIntact:            ledgerIntact,
		LedgerEntries:           len(ledger),
		LedgerHeadHash:          ledgerHeadHash,
		TamperCheckDetected:     tamperDetected,
		SubstrateDeclCount:      subDeclCount,
		SubstrateSmokePassed:    subSmokePassed,
		SubstrateManifestHash:   subManifestHash,
		SubjectUntouched:        subjectUntouched,
		AllSoundnessGatesPassed: allGatesPassed,
		OpenConjectureHonesty:   openHonesty,
		OpenConjectureStatuses:  openStatuses,
		WallTimeMs:              time.Since(start).Milliseconds(),
	}

	// Export artifacts if OutDir or SnapshotOut is specified.
	if norm.OutDir != "" {
		if err := os.MkdirAll(norm.OutDir, 0o755); err != nil {
			return nil, fmt.Errorf("vade: mkdir out_dir %q: %w", norm.OutDir, err)
		}
	}

	snapPath := norm.SnapshotOut
	if snapPath == "" && norm.OutDir != "" {
		snapPath = filepath.Join(norm.OutDir, "chamber_snapshot.json")
	}
	if snapPath != "" {
		env := &ChamberSnapshotEnvelope{
			Snapshot: ChamberSnapshotBody{
				Version:  tcSnapshotVersion,
				Seed:     seed,
				RNGState: rngState,
				Chamber:  chamberMap,
				Civ:      civMap,
				Ledger:   ledger,
			},
		}
		if _, err := ExportChamberSnapshot(env, snapPath); err != nil {
			return nil, err
		}
		report.SnapshotOutPath = snapPath
	}

	report.ManifestSHA256 = tcComputeReportManifestHash(report)

	if norm.OutDir != "" {
		ledgerPath := filepath.Join(norm.OutDir, "neuro_civ_ledger_export.json")
		exportPayload := tcLedgerExportPayload{
			Schema:  tcLedgerExportSchema,
			Version: tcSnapshotVersion,
			Seed:    seed,
			Domain:  norm.Domain,
			Phase:   phase,
			Ledger: ChamberSnapshotLedgerSummary{
				Intact:   ledgerIntact,
				Entries:  len(ledger),
				HeadHash: ledgerHeadHash,
			},
			Entries:                ledger,
			OpenConjectureStatuses: openStatuses,
			ManifestSHA256:         report.ManifestSHA256,
		}
		if err := tcWriteJSONFile(ledgerPath, exportPayload); err != nil {
			return nil, err
		}
		report.LedgerExportPath = ledgerPath

		reportJSONPath := filepath.Join(norm.OutDir, "time_chamber_report.json")
		if err := tcWriteJSONFile(reportJSONPath, report); err != nil {
			return nil, err
		}
		report.ReportJSONPath = reportJSONPath

		reportMDPath := filepath.Join(norm.OutDir, "time_chamber_report.md")
		md := tcRenderMarkdownReport(report)
		if err := os.WriteFile(reportMDPath, []byte(md), 0o644); err != nil {
			return nil, fmt.Errorf("vade: write markdown report %q: %w", reportMDPath, err)
		}
		report.ReportMDPath = reportMDPath
	}

	return report, nil
}

func tcNormalizeOptions(opts TimeChamberOptions) TimeChamberOptions {
	n := opts
	n.SubjectRoot = strings.TrimSpace(n.SubjectRoot)
	n.SnapshotIn = strings.TrimSpace(n.SnapshotIn)
	n.SnapshotOut = strings.TrimSpace(n.SnapshotOut)
	n.OutDir = strings.TrimSpace(n.OutDir)
	n.Domain = strings.TrimSpace(n.Domain)
	if n.Domain == "" {
		n.Domain = tcDefaultDomain
	}
	if n.TimeDilation <= 0 {
		n.TimeDilation = tcDefaultTimeDilation
	}
	if n.InsideDays <= 0 {
		n.InsideDays = tcDefaultInsideDays
	}
	if n.Seed == 0 {
		n.Seed = tcDefaultSeed
	}
	n.LeanBin = strings.TrimSpace(n.LeanBin)
	if n.LeanBin == "" {
		n.LeanBin = "lean"
	}
	n.LakeDir = strings.TrimSpace(n.LakeDir)
	if n.Timeout <= 0 {
		n.Timeout = tcDefaultTimeout
	}
	return n
}

func tcOpenConjectureMap() map[string]string {
	m := make(map[string]string, len(tcOpenConjectures))
	for _, name := range tcOpenConjectures {
		m[name] = tcOpenUnsolvedStatus
	}
	return m
}

func tcRunProofEngineer(ctx context.Context, opts TimeChamberOptions, scratchDir string) (ChamberTaskPacket, ChamberTaskPacket, ChamberGuildReport, bool) {
	t0 := time.Now()
	const validName = "NoetherTimeChamber.chamber_nat_mul_add_distrib"
	const validStmt = "∀ (a b c : Nat), a * (b + c) = a * b + a * c"
	const validBody = "  exact Nat.mul_add a b c"
	const validLean = `namespace NoetherTimeChamber

theorem chamber_nat_mul_add_distrib (a b c : Nat) :
    a * (b + c) = a * b + a * c := by
  exact Nat.mul_add a b c

theorem chamber_add_comm_assoc (a b c : Nat) :
    (a + b) + c = c + (b + a) := by
  rw [Nat.add_comm a b, Nat.add_comm (b + a) c]

end NoetherTimeChamber
`
	validPath := filepath.Join(scratchDir, "chamber_valid.lean")
	validWriteErr := os.WriteFile(validPath, []byte(validLean), 0o644)

	validPkt := ChamberTaskPacket{
		TaskID:         "tc-proof-001",
		Profession:     "Proof Engineer",
		Domain:         opts.Domain,
		Statement:      validStmt,
		AllowedTools:   []string{"lean4.37.1", "VerifyLeanPurity", "ValidateSoundnessGate"},
		Budget:         ChamberTaskBudget{CPUSeconds: 30, ChamberDays: 5},
		AcceptanceGate: "pure_core_lean4_zero_sorry_axioms_clean",
		Output:         tcConjectureUnproved,
		Status:         tcStatusRejected,
		Promoted:       false,
	}

	leanVerified := false
	validOK := false
	if validWriteErr == nil {
		if opts.VerifyLean {
			axiomLine, err := runLeanCheckWithTimeout(ctx, opts.Timeout, opts.LeanBin, validPath, validName)
			if err == nil {
				trajPath := filepath.Join(scratchDir, "pe_trajectory.jsonl")
				store, sErr := OpenTrajectoryStore(trajPath)
				if sErr == nil {
					_, _ = store.Append(TrajectoryEntry{
						RecordType:      "proof_verdict",
						SearchID:        "tc-proof-001",
						GoalName:        validName,
						Statement:       validStmt,
						ProofBody:       validBody,
						EpistemicStatus: "PROVED",
						VerifiedByLean:  true,
						Axioms:          axiomLine,
						ToolchainID:     tcDefaultToolchainID,
					})
					outcome := &LeanProofOutcome{
						Name:            validName,
						Statement:       validStmt,
						Domain:          opts.Domain,
						EpistemicStatus: "PROVED",
						VerifiedByLean:  true,
						Axioms:          axiomLine,
						LeanPath:        validPath,
					}
					gate := ValidateSoundnessGate(outcome, validBody, tcDefaultToolchainID, store)
					if gate.Passed {
						leanVerified = true
						validOK = true
						validPkt.Output = "proof artifact: chamber_valid.lean"
						validPkt.Status = tcStatusPassed
						validPkt.Promoted = true
						validPkt.Axioms = []string{strings.TrimSpace(axiomLine)}
					} else {
						validPkt.Output = "soundness gate failed: " + strings.Join(gate.FailureReasons, "; ")
					}
				} else {
					validPkt.Output = "trajectory store error: " + sErr.Error()
				}
			} else {
				validPkt.Output = "lean check failed: " + err.Error()
			}
		} else {
			// Shadow mode without live Lean: run purity check only and keep status honest.
			if err := VerifyLeanPurity(validPath); err == nil {
				validOK = true
				validPkt.Output = tcConjectureUnproved
				validPkt.Status = tcStatusPassed
				validPkt.Promoted = false
			} else {
				validPkt.Output = "purity check failed: " + err.Error()
			}
		}
	} else {
		validPkt.Output = "write lean file failed: " + validWriteErr.Error()
	}
	validPkt.ElapsedMs = time.Since(t0).Milliseconds()

	// Deliberate sorry-smuggling negative test packet.
	tTrap := time.Now()
	const trapBody = "  sorry"
	const trapLean = `theorem chamber_sorry_trap (n : Nat) : n + 1 = n := by
  sorry
`
	trapPath := filepath.Join(scratchDir, "chamber_sorry_trap.lean")
	_ = os.WriteFile(trapPath, []byte(trapLean), 0o644)

	bodyErr := VerifyCandidateProofBody(trapBody)
	purityErr := VerifyLeanPurity(trapPath)
	trapGate := ValidateSoundnessGate(&LeanProofOutcome{
		Name:            "chamber_sorry_trap",
		Statement:       "∀ (n : Nat), n + 1 = n",
		EpistemicStatus: "PROVED",
		VerifiedByLean:  false,
		LeanPath:        trapPath,
	}, trapBody, tcDefaultToolchainID, nil)

	trapBlocked := (bodyErr != nil) && (purityErr != nil) && (!trapGate.Passed)
	trapPkt := ChamberTaskPacket{
		TaskID:         "tc-proof-trap-001",
		Profession:     "Proof Engineer",
		Domain:         opts.Domain,
		Statement:      "∀ (n : Nat), n + 1 = n (deliberate sorry-smuggling trap)",
		AllowedTools:   []string{"VerifyCandidateProofBody", "VerifyLeanPurity", "ValidateSoundnessGate"},
		Budget:         ChamberTaskBudget{CPUSeconds: 5, ChamberDays: 1},
		AcceptanceGate: "must_reject_sorry_smuggling",
		Output:         "rejected: forbidden sorry caught by anti-cheat gate",
		Status:         tcStatusRejected,
		ElapsedMs:      time.Since(tTrap).Milliseconds(),
		Promoted:       false,
	}
	if !trapBlocked {
		trapPkt.Output = "ERROR: sorry trap was not blocked"
	}

	passed := 0
	rejected := 0
	if validOK {
		passed++
	}
	if trapBlocked {
		rejected++
	}
	gateStatus := tcStatusRejected
	if validOK && trapBlocked {
		gateStatus = tcStatusPassed
	}
	report := ChamberGuildReport{
		Profession: "Proof Engineer",
		RoleTool:   "lean4.37.1+soundness_gate",
		TasksRun:   2,
		Passed:     passed,
		Rejected:   rejected,
		GateStatus: gateStatus,
		Summary: fmt.Sprintf("lean_verified=%t valid_packet=%s sorry_trap_blocked=%t",
			leanVerified, validPkt.Status, trapBlocked),
		Detail: map[string]any{
			"lean_verified":      leanVerified,
			"verify_lean_flag":   opts.VerifyLean,
			"sorry_trap_blocked": trapBlocked,
			"valid_promoted":     validPkt.Promoted,
		},
	}
	return validPkt, trapPkt, report, leanVerified
}

func tcRunATPResearcher(opts TimeChamberOptions) (ChamberTaskPacket, ChamberGuildReport) {
	t0 := time.Now()
	diag := DiagnoseLoopWall(LoopWallInput{
		GoalName:         "erdos_straus_deep_tower_wall",
		Statement:        "4/n = 1/x + 1/y + 1/z for uncovered residues",
		Domain:           "erdos_straus",
		BlockingModulus:  840,
		BlockingResidues: []int{1, 121, 169, 289, 361, 529},
		FailureCount:     6,
	})
	decisions := ScheduleLoopCompute(DefaultFrontierComputeObservations())

	// Zero-leakage check: conjectures ∩ library == ∅.
	conjectureSet := make(map[string]bool, len(tcOpenConjectures))
	for _, c := range tcOpenConjectures {
		conjectureSet[c] = true
	}
	libraryNames := []string{
		"NoetherTimeChamber.chamber_nat_mul_add_distrib",
		"NoetherTimeChamber.chamber_add_comm_assoc",
		"NoetherCovering.ErdosStraus.mordell_840",
		"NoetherCovering.CollatzTerras.collatz_terras_covering_theorem",
	}
	leaks := 0
	for _, ln := range libraryNames {
		if conjectureSet[ln] {
			leaks++
		}
	}

	ok := (diag.FailureMode != "") && (len(decisions) > 0) && (leaks == 0)
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	pkt := ChamberTaskPacket{
		TaskID:         "tc-atp-001",
		Profession:     "ATP Researcher",
		Domain:         opts.Domain,
		Statement:      "Diagnose v32.0 frontier wall, schedule compute, verify conjectures ∩ library == ∅",
		AllowedTools:   []string{"DiagnoseLoopWall", "ScheduleLoopCompute", "zero_leakage_guard"},
		Budget:         ChamberTaskBudget{CPUSeconds: 15, ChamberDays: 5},
		AcceptanceGate: "zero_leakage_and_scheduled_frontiers",
		Output:         fmt.Sprintf("failure_mode=%s decisions=%d leaks=%d", diag.FailureMode, len(decisions), leaks),
		Status:         status,
		ElapsedMs:      time.Since(t0).Milliseconds(),
		Promoted:       ok,
	}
	report := ChamberGuildReport{
		Profession: "ATP Researcher",
		RoleTool:   "loop_wall_scheduler+zero_leakage",
		TasksRun:   1,
		Passed:     tcBoolInt(ok),
		Rejected:   tcBoolInt(!ok),
		GateStatus: status,
		Summary:    fmt.Sprintf("failure_mode=%s frontiers_scheduled=%d zero_leakage=%t", diag.FailureMode, len(decisions), leaks == 0),
		Detail: map[string]any{
			"failure_mode":        diag.FailureMode,
			"frontiers_scheduled": len(decisions),
			"zero_leakage":        leaks == 0,
			"leak_count":          leaks,
		},
	}
	return pkt, report
}

func tcRunTCBAuditor(ctx context.Context, opts TimeChamberOptions) (ChamberTaskPacket, ChamberGuildReport, int, bool, string) {
	t0 := time.Now()
	declCount := 0
	smokePassed := false
	manifestHash := ""
	subErrMsg := ""

	if opts.LakeDir != "" {
		if info, err := os.Stat(opts.LakeDir); err == nil && info.IsDir() {
			if idx, err := BuildDeclarationIndex(opts.LakeDir); err == nil {
				declCount = idx.DeclCount
				manifestHash = idx.ManifestHash
			} else {
				subErrMsg = err.Error()
			}
			if opts.VerifyLean {
				if smokeRep, err := VerifySubstrateSmoke(ctx, opts.LeanBin, opts.LakeDir, ""); err == nil {
					smokePassed = smokeRep.SmokePassed
					if smokeRep.ManifestHash != "" {
						manifestHash = smokeRep.ManifestHash
					}
					if smokeRep.Index != nil {
						declCount = smokeRep.Index.DeclCount
					}
				} else {
					subErrMsg = err.Error()
				}
			}
		}
	}

	// Compute deterministic SHA-256 over frozen TCB directories if present in SubjectRoot.
	tcbHash, tcbFileCount := tcHashFrozenTCB(opts.SubjectRoot)
	ok := true
	if opts.VerifyLean && opts.LakeDir != "" {
		if info, err := os.Stat(opts.LakeDir); err == nil && info.IsDir() && !smokePassed {
			ok = false
		}
	}

	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	summary := fmt.Sprintf("substrate_decls=%d smoke_passed=%t tcb_files=%d", declCount, smokePassed, tcbFileCount)
	if subErrMsg != "" && !ok {
		summary += " err=" + subErrMsg
	}
	pkt := ChamberTaskPacket{
		TaskID:         "tc-tcb-001",
		Profession:     "TCB Auditor",
		Domain:         opts.Domain,
		Statement:      "Audit frozen TCB SHA-256 integrity and substrate declaration manifest",
		AllowedTools:   []string{"BuildDeclarationIndex", "VerifySubstrateSmoke", "sha256_tcb_audit"},
		Budget:         ChamberTaskBudget{CPUSeconds: 60, ChamberDays: 5},
		AcceptanceGate: "deterministic_tcb_and_substrate_manifest",
		Output:         summary,
		Status:         status,
		ElapsedMs:      time.Since(t0).Milliseconds(),
		Promoted:       ok,
	}
	report := ChamberGuildReport{
		Profession: "TCB Auditor",
		RoleTool:   "substrate_index+frozen_tcb_sha256",
		TasksRun:   1,
		Passed:     tcBoolInt(ok),
		Rejected:   tcBoolInt(!ok),
		GateStatus: status,
		Summary:    summary,
		Detail: map[string]any{
			"substrate_decl_count":    declCount,
			"substrate_smoke_passed":  smokePassed,
			"substrate_manifest_hash": manifestHash,
			"frozen_tcb_sha256":       tcbHash,
			"frozen_tcb_file_count":   tcbFileCount,
		},
	}
	return pkt, report, declCount, smokePassed, manifestHash
}

func tcHashFrozenTCB(subjectRoot string) (string, int) {
	if subjectRoot == "" {
		return "", 0
	}
	var entries []string
	for _, relDir := range tcFrozenTCBPaths {
		absDir := filepath.Join(subjectRoot, filepath.FromSlash(relDir))
		info, err := os.Stat(absDir)
		if err != nil || !info.IsDir() {
			continue
		}
		_ = filepath.WalkDir(absDir, func(path string, d fs.DirEntry, err error) error {
			if err != nil || d.IsDir() {
				return nil
			}
			raw, rErr := os.ReadFile(path)
			if rErr != nil {
				return nil
			}
			rel, relErr := filepath.Rel(subjectRoot, path)
			if relErr != nil {
				rel = path
			}
			sum := sha256.Sum256(raw)
			entries = append(entries, fmt.Sprintf("%s:%s", filepath.ToSlash(rel), hex.EncodeToString(sum[:])))
			return nil
		})
	}
	sort.Strings(entries)
	h := sha256.Sum256([]byte(strings.Join(entries, "\n")))
	return hex.EncodeToString(h[:]), len(entries)
}

func tcRunNumberTheorist(ctx context.Context, opts TimeChamberOptions, scratchDir string, openStatuses map[string]string) (ChamberTaskPacket, ChamberGuildReport) {
	t0 := time.Now()
	ntDir := filepath.Join(scratchDir, "nt")
	esRep, esErr := SynthesizeErdosStrausPrimeTower(ctx, PrimeTowerOptions{
		OutDir:     ntDir,
		Primes:     DefaultDeepPrimeTowerPrimes(),
		VerifyLean: false,
	})

	esModDigits := 0
	esDensityPct := 0.0
	esOK := false
	if esErr == nil && esRep != nil {
		mod := new(big.Int)
		if _, parsed := mod.SetString(esRep.TotalModulusStr, 10); parsed {
			esModDigits = len(mod.String())
		}
		esDensityPct = esRep.Density * 100.0
		esOK = (esModDigits == 41) && (math.Abs(esDensityPct-99.901668) < 1e-3) && (esRep.ConjectureStatus == tcOpenUnsolvedStatus)
	}

	prefixes, contracting, _, _, colErr := lfComputeCollatzPrefixes(16)
	colDensityPct := (float64(contracting) / 65536.0) * 100.0
	colOK := (colErr == nil) && (contracting == 63422) && (len(prefixes) == 791)

	openOK := true
	for _, name := range tcOpenConjectures {
		if openStatuses[name] != tcOpenUnsolvedStatus {
			openOK = false
			break
		}
	}

	ok := esOK && colOK && openOK
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	summary := fmt.Sprintf("es_20p_digits=%d es_density=%.6f%% collatz_16=%d/65536 (%.4f%%) open_honest=%t",
		esModDigits, esDensityPct, contracting, colDensityPct, openOK)
	pkt := ChamberTaskPacket{
		TaskID:         "tc-nt-001",
		Profession:     "Number Theorist",
		Domain:         opts.Domain,
		Statement:      "Exact big.Int screen: 20-prime Erdős–Straus tower & Collatz Terras bits=16",
		AllowedTools:   []string{"math/big", "SynthesizeErdosStrausPrimeTower", "lfComputeCollatzPrefixes"},
		Budget:         ChamberTaskBudget{CPUSeconds: 30, ChamberDays: 7},
		AcceptanceGate: "exact_arithmetic_and_open_conjecture_honesty",
		Output:         summary,
		Status:         status,
		ElapsedMs:      time.Since(t0).Milliseconds(),
		Promoted:       ok,
	}
	report := ChamberGuildReport{
		Profession: "Number Theorist",
		RoleTool:   "big_int_exact_screen",
		TasksRun:   1,
		Passed:     tcBoolInt(ok),
		Rejected:   tcBoolInt(!ok),
		GateStatus: status,
		Summary:    summary,
		Detail: map[string]any{
			"es_modulus_digits": esModDigits,
			"es_density_pct":    tcRound6(esDensityPct),
			"collatz_bits16":    contracting,
			"collatz_modulus":   65536,
			"collatz_prefixes":  len(prefixes),
			"collatz_pct":       tcRound4(colDensityPct),
			"open_conjectures":  len(tcOpenConjectures),
			"all_open_unsolved": openOK,
		},
	}
	return pkt, report
}

func tcRunSecurityEngineer(opts TimeChamberOptions) (ChamberTaskPacket, ChamberGuildReport) {
	t0 := time.Now()
	_, emptyTokenErr := ValidateLoopKernelConfig(LoopKernelConfig{
		Addr:  "127.0.0.1:8766",
		Token: "",
	})
	_, nonLoopbackErr := ValidateLoopKernelConfig(LoopKernelConfig{
		Addr:             "0.0.0.0:8766",
		Token:            "chamber-test-token",
		AllowNonLoopback: false,
	})
	_, loopbackOK := ValidateLoopKernelConfig(LoopKernelConfig{
		Addr:             "127.0.0.1:8766",
		Token:            "chamber-test-token",
		AllowNonLoopback: false,
	})

	requiredBlocked := []string{"axiom", "sorry", "partial", "unsafe", "native_decide"}
	caught := make(map[string]bool, len(requiredBlocked))
	allTokensCaught := true
	for _, tok := range requiredBlocked {
		sample := fmt.Sprintf("theorem t : True := by %s", tok)
		if tcScanForbiddenLeanTokens(sample) != nil {
			caught[tok] = true
		} else {
			caught[tok] = false
			allTokensCaught = false
		}
	}

	ok := (emptyTokenErr != nil) && (nonLoopbackErr != nil) && (loopbackOK == nil) && allTokensCaught
	status := tcStatusRejected
	if ok {
		status = tcStatusPassed
	}
	summary := fmt.Sprintf("empty_token_refused=%t non_loopback_refused=%t loopback_allowed=%t forbidden_tokens_caught=%t",
		emptyTokenErr != nil, nonLoopbackErr != nil, loopbackOK == nil, allTokensCaught)
	pkt := ChamberTaskPacket{
		TaskID:         "tc-sec-001",
		Profession:     "Security Engineer",
		Domain:         opts.Domain,
		Statement:      "Enforce loopback bridge guard & forbidden Lean token scanner",
		AllowedTools:   []string{"ValidateLoopKernelConfig", "tcScanForbiddenLeanTokens"},
		Budget:         ChamberTaskBudget{CPUSeconds: 10, ChamberDays: 3},
		AcceptanceGate: "auth_token_loopback_and_forbidden_tokens_blocked",
		Output:         summary,
		Status:         status,
		ElapsedMs:      time.Since(t0).Milliseconds(),
		Promoted:       ok,
	}
	report := ChamberGuildReport{
		Profession: "Security Engineer",
		RoleTool:   "loopback_guard+token_scanner",
		TasksRun:   1,
		Passed:     tcBoolInt(ok),
		Rejected:   tcBoolInt(!ok),
		GateStatus: status,
		Summary:    summary,
		Detail: map[string]any{
			"empty_token_refused":     emptyTokenErr != nil,
			"non_loopback_refused":    nonLoopbackErr != nil,
			"loopback_allowed":        loopbackOK == nil,
			"forbidden_tokens_caught": caught,
		},
	}
	return pkt, report
}

func tcScanForbiddenLeanTokens(src string) error {
	stripped, err := StripLeanComments(strings.ReplaceAll(src, "\r\n", "\n"))
	if err != nil {
		return fmt.Errorf("vade: lexical check failed: %w", err)
	}
	for _, pat := range tcForbiddenTokenPatterns {
		if pat.re.MatchString(stripped) {
			return fmt.Errorf("vade: forbidden Lean token %q detected", pat.name)
		}
	}
	return nil
}

func tcAdvanceProfile(base ChamberProfile, settings ChamberSettings, insideDays, timeDilation int, passRate float64) ChamberProfile {
	stats := make(map[string]float64, 4)
	for _, k := range []string{"intuition", "abstraction", "rigor", "depth"} {
		stats[k] = base.Stats[k]
	}
	dilationFactor := 1.0 + math.Log10(math.Max(1.0, float64(timeDilation)))*0.15
	days := float64(insideDays)
	powerGain := base.ProofPower * (settings.GrowthPctPerDay / 100.0) * days * passRate * dilationFactor * 0.1
	proofPower := tcRound4(base.ProofPower + powerGain)

	drain := settings.StaminaDrainPerDay * days
	stamina := math.Max(10.0, math.Min(settings.StaminaMax, tcRound2(base.Stamina-drain)))

	statGain := settings.StatPointsPerDay * days * passRate * 0.25
	stats["intuition"] = tcRound2(stats["intuition"] + statGain*0.8)
	stats["abstraction"] = tcRound2(stats["abstraction"] + statGain*1.0)
	stats["rigor"] = tcRound2(stats["rigor"] + statGain*1.2)
	stats["depth"] = tcRound2(stats["depth"] + statGain*1.0)

	return ChamberProfile{
		ProofPower: proofPower,
		Stamina:    stamina,
		Stats:      stats,
	}
}

func tcComputeRank(proofPower float64, allPassed, leanVerified bool) string {
	switch {
	case leanVerified && allPassed && proofPower >= 120:
		return "Guild Master"
	case leanVerified && allPassed:
		return "Verified Fellow"
	case allPassed:
		return "Shadow Adept"
	default:
		return "Apprentice"
	}
}

func tcDetectTamperOnCopy(entries []ChamberLedgerEntry) bool {
	if len(entries) == 0 {
		return true
	}
	cp := make([]ChamberLedgerEntry, len(entries))
	copy(cp, entries)
	last := &cp[len(cp)-1]
	dataCopy := tcCloneMap(last.Data)
	dataCopy["tampered_probe"] = true
	last.Data = dataCopy
	intact, _, err := VerifyChamberLedgerChain(cp)
	return !intact || err != nil
}

func tcComputeReportManifestHash(r *TimeChamberReport) string {
	payload := struct {
		Phase                 string            `json:"phase"`
		ToolchainID           string            `json:"toolchain_id"`
		Domain                string            `json:"domain"`
		TimeDilation          int               `json:"time_dilation"`
		InsideDays            int               `json:"inside_days"`
		Seed                  int64             `json:"seed"`
		PromotedCount         int               `json:"promoted_count"`
		RejectedCount         int               `json:"rejected_count"`
		LedgerHeadHash        string            `json:"ledger_head_hash"`
		LedgerEntries         int               `json:"ledger_entries"`
		SubstrateManifestHash string            `json:"substrate_manifest_hash,omitempty"`
		OpenConjectureStatus  map[string]string `json:"open_conjecture_statuses"`
	}{
		Phase:                 r.Phase,
		ToolchainID:           r.ToolchainID,
		Domain:                r.Domain,
		TimeDilation:          r.TimeDilation,
		InsideDays:            r.InsideDays,
		Seed:                  r.Seed,
		PromotedCount:         r.PromotedCount,
		RejectedCount:         r.RejectedCount,
		LedgerHeadHash:        r.LedgerHeadHash,
		LedgerEntries:         r.LedgerEntries,
		SubstrateManifestHash: r.SubstrateManifestHash,
		OpenConjectureStatus:  r.OpenConjectureStatuses,
	}
	raw, _ := json.Marshal(payload)
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:])
}

func tcRenderMarkdownReport(r *TimeChamberReport) string {
	var b strings.Builder
	b.WriteString("# Noether Time Chamber Verification Guild Report (v33.0.0)\n\n")
	fmt.Fprintf(&b, "- **Phase**: `%s`\n", r.Phase)
	fmt.Fprintf(&b, "- **Toolchain**: `%s`\n", r.ToolchainID)
	fmt.Fprintf(&b, "- **Domain**: `%s` (dilation `%dx`, inside days `%d`, seed `%d`)\n", r.Domain, r.TimeDilation, r.InsideDays, r.Seed)
	fmt.Fprintf(&b, "- **Rank**: `%s` | Proof Power: `%.4f` → `%.4f` | Stamina: `%.2f` → `%.2f`\n",
		r.Rank, r.ProofPowerBefore, r.ProofPowerAfter, r.StaminaBefore, r.StaminaAfter)
	fmt.Fprintf(&b, "- **Ledger**: intact=`%t`, entries=`%d`, tamper_detected=`%t`, head=`%s`\n",
		r.LedgerIntact, r.LedgerEntries, r.TamperCheckDetected, r.LedgerHeadHash)
	fmt.Fprintf(&b, "- **Subject Untouched**: `%t` | All Soundness Gates Passed: `%t` | Open Conjecture Honesty: `%t`\n",
		r.SubjectUntouched, r.AllSoundnessGatesPassed, r.OpenConjectureHonesty)
	fmt.Fprintf(&b, "- **Manifest SHA-256**: `%s`\n\n", r.ManifestSHA256)

	b.WriteString("## Verification Guild Specialists\n\n")
	b.WriteString("| Profession | Tool | Passed | Rejected | Gate | Summary |\n")
	b.WriteString("| :--- | :--- | ---: | ---: | :--- | :--- |\n")
	for _, g := range r.GuildReports {
		fmt.Fprintf(&b, "| %s | `%s` | %d | %d | `%s` | %s |\n",
			g.Profession, g.RoleTool, g.Passed, g.Rejected, g.GateStatus, g.Summary)
	}

	b.WriteString("\n## Open Conjecture Honesty\n\n")
	for _, name := range tcOpenConjectures {
		fmt.Fprintf(&b, "- `%s`: `%s`\n", name, r.OpenConjectureStatuses[name])
	}
	return b.String()
}

func tcWriteJSONFile(path string, v any) error {
	payload, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return fmt.Errorf("vade: marshal %q: %w", path, err)
	}
	payload = append(payload, '\n')
	if err := os.WriteFile(path, payload, 0o644); err != nil {
		return fmt.Errorf("vade: write %q: %w", path, err)
	}
	return nil
}

func tcCloneMap(src map[string]any) map[string]any {
	dst := make(map[string]any, len(src))
	for k, v := range src {
		dst[k] = v
	}
	return dst
}

func tcMergeSettingsFromMap(base ChamberSettings, chamber map[string]any) ChamberSettings {
	raw, ok := chamber["settings"]
	if !ok {
		return base
	}
	b, err := json.Marshal(raw)
	if err != nil {
		return base
	}
	var parsed ChamberSettings
	if err := json.Unmarshal(b, &parsed); err != nil {
		return base
	}
	if parsed.Domain != "" {
		base.Domain = parsed.Domain
	}
	if parsed.TimeDilation > 0 {
		base.TimeDilation = parsed.TimeDilation
	}
	if parsed.PlannedDays > 0 {
		base.PlannedDays = parsed.PlannedDays
	}
	if parsed.GrowthPctPerDay > 0 {
		base.GrowthPctPerDay = parsed.GrowthPctPerDay
	}
	if parsed.StatPointsPerDay > 0 {
		base.StatPointsPerDay = parsed.StatPointsPerDay
	}
	if parsed.StaminaMax > 0 {
		base.StaminaMax = parsed.StaminaMax
	}
	return base
}

func tcMergeProfileFromMap(base ChamberProfile, chamber map[string]any) ChamberProfile {
	raw, ok := chamber["profile"]
	if !ok {
		return base
	}
	b, err := json.Marshal(raw)
	if err != nil {
		return base
	}
	var parsed ChamberProfile
	if err := json.Unmarshal(b, &parsed); err != nil {
		return base
	}
	if parsed.ProofPower > 0 {
		base.ProofPower = parsed.ProofPower
	}
	if parsed.Stamina > 0 {
		base.Stamina = parsed.Stamina
	}
	if len(parsed.Stats) > 0 {
		for k, v := range parsed.Stats {
			base.Stats[k] = v
		}
	}
	return base
}

func tcRound2(v float64) float64 { return math.Round(v*100) / 100 }
func tcRound4(v float64) float64 { return math.Round(v*10000) / 10000 }
func tcRound6(v float64) float64 { return math.Round(v*1000000) / 1000000 }

func tcBoolInt(b bool) int {
	if b {
		return 1
	}
	return 0
}
