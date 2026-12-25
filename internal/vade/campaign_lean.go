package vade

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

// LeanCampaignConfig controls a persistent, resumable multi-domain Stair 19
// mathematical research campaign inside WorkspaceDir.
type LeanCampaignConfig struct {
	WorkspaceDir       string      // required: persistent workspace directory
	Domains            []string    // domains to cycle through (default: number_theory, int, divisibility, algebra)
	CandidatesPerDomain int        // candidate conjectures per domain per session (default 3, max 12)
	MaxAttempts        int         // max repair attempts per conjecture (default 4)
	IncludePrelude     bool        // preload 41 verified NoetherPrelude lemmas on fresh workspace
	SealBundle         bool        // export & SHA-256 seal theory.lean + theory.lean.bundle.json at end
	Batch              BatchConfig // parallel verifier/prover config
}

type campaignPersistedState struct {
	SchemaVersion string           `json:"schema_version"`
	SessionCount  int              `json:"session_count"`
	UpdatedAt     string           `json:"updated_at"`
	Refuted       []string         `json:"refuted"`
	Frontier      []LeanConjecture `json:"frontier"`
}

// LeanCampaignReport summarizes one resumable session of RunLeanResearchCampaign.
type LeanCampaignReport struct {
	WorkspaceDir        string              `json:"workspace_dir"`
	SessionNumber       int                 `json:"session_number"`
	DomainsRun          []string            `json:"domains_run"`
	NewTheorems         []string            `json:"new_theorems"`
	FrontierRescued     []string            `json:"frontier_rescued,omitempty"`
	RefutedThisSession  int                 `json:"refuted_this_session"`
	ZeroCallRefutations int                 `json:"zero_call_refutations"`
	FrontierRemaining   int                 `json:"frontier_remaining"`
	LibrarySizeBefore   int                 `json:"library_size_before"`
	LibrarySizeAfter    int                 `json:"library_size_after"`
	BundleSHA256        string              `json:"bundle_sha256,omitempty"`
	BundleVerified      bool                `json:"bundle_verified,omitempty"`
	Escalation          *EscalationStats    `json:"escalation,omitempty"`
	ElapsedMs           int64               `json:"elapsed_ms"`
}

func loadCampaignState(path string) (*campaignPersistedState, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return &campaignPersistedState{SchemaVersion: "noether-lean-campaign/v1"}, nil
		}
		return nil, err
	}
	var st campaignPersistedState
	if err := json.Unmarshal(raw, &st); err != nil {
		return nil, err
	}
	if st.SchemaVersion == "" {
		st.SchemaVersion = "noether-lean-campaign/v1"
	}
	return &st, nil
}

func saveCampaignState(path string, st *campaignPersistedState) error {
	st.UpdatedAt = time.Now().UTC().Format(time.RFC3339)
	b, err := json.MarshalIndent(st, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

func appendCampaignJournal(path string, rep *LeanCampaignReport) error {
	b, err := json.Marshal(rep)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return err
	}
	defer f.Close()
	_, err = f.Write(append(b, '\n'))
	return err
}

// RunLeanResearchCampaign executes one resumable session of Stair 19:
//  1. Loads persistent LemmaLibrary, StrategyMemory, refuted statements, and
//     previously stuck Frontier conjectures from cfg.WorkspaceDir.
//  2. Cycles through cfg.Domains, inventing novel conjectures, refuting false
//     ones at 0 cost, and proving true ones into the shared library.
//  3. Runs a Wake-Sleep Frontier Carryover pass on previously stuck conjectures
//     whenever the library grew during the session.
//  4. Persists updated library, strategy memory, state, and append-only journal.
//  5. Optionally exports and zero-trust verifies a SHA-256 theory bundle.
func RunLeanResearchCampaign(
	ctx context.Context,
	cfg LeanCampaignConfig,
	generator LeanConjectureGenerator,
	proposer LeanProposer,
	decomposer LeanDecomposer,
	stratMem *StrategyMemory,
) (*LeanCampaignReport, error) {
	if strings.TrimSpace(cfg.WorkspaceDir) == "" {
		return nil, errors.New("RunLeanResearchCampaign: WorkspaceDir is required")
	}
	if generator == nil {
		return nil, errors.New("RunLeanResearchCampaign: generator is required")
	}
	if proposer == nil {
		return nil, errors.New("RunLeanResearchCampaign: proposer is required")
	}
	if err := os.MkdirAll(cfg.WorkspaceDir, 0o755); err != nil {
		return nil, fmt.Errorf("RunLeanResearchCampaign: mkdir workspace: %w", err)
	}

	proofsDir := filepath.Join(cfg.WorkspaceDir, "proofs")
	if err := os.MkdirAll(proofsDir, 0o755); err != nil {
		return nil, fmt.Errorf("RunLeanResearchCampaign: mkdir proofs: %w", err)
	}

	libPath := filepath.Join(cfg.WorkspaceDir, "lemmas.jsonl")
	stratPath := filepath.Join(cfg.WorkspaceDir, "strategy.jsonl")
	statePath := filepath.Join(cfg.WorkspaceDir, "campaign_state.json")
	journalPath := filepath.Join(cfg.WorkspaceDir, "journal.jsonl")

	lib := NewLemmaLibrary()
	if _, err := os.Stat(libPath); err == nil {
		if err := lib.LoadJSONL(libPath); err != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: load lemmas: %w", err)
		}
	}
	if cfg.IncludePrelude {
		LoadPreludeInto(lib)
	}

	if stratMem != nil {
		if _, err := os.Stat(stratPath); err == nil {
			if err := stratMem.LoadJSONL(stratPath); err != nil {
				return nil, fmt.Errorf("RunLeanResearchCampaign: load strategy memory: %w", err)
			}
		}
	}

	state, err := loadCampaignState(statePath)
	if err != nil {
		return nil, fmt.Errorf("RunLeanResearchCampaign: load state: %w", err)
	}

	domains := cfg.Domains
	if len(domains) == 0 {
		domains = []string{"number_theory", "int", "divisibility", "algebra"}
	}
	perDomain := cfg.CandidatesPerDomain
	if perDomain <= 0 {
		perDomain = 3
	}
	if perDomain > 12 {
		perDomain = 12
	}
	maxAttempts := cfg.MaxAttempts
	if maxAttempts <= 0 {
		maxAttempts = 4
	}

	start := time.Now()
	libBefore := len(lib.Names())
	state.SessionCount++

	rep := &LeanCampaignReport{
		WorkspaceDir:      cfg.WorkspaceDir,
		SessionNumber:     state.SessionCount,
		DomainsRun:        append([]string(nil), domains...),
		NewTheorems:       make([]string, 0),
		LibrarySizeBefore: libBefore,
	}

	seenNames := make(map[string]struct{})
	seenStmts := make(map[string]struct{})
	for _, l := range lib.All() {
		seenNames[l.Name] = struct{}{}
		seenStmts[normalizeStatementKey(l.Statement)] = struct{}{}
	}
	for _, r := range state.Refuted {
		seenStmts[normalizeStatementKey(r)] = struct{}{}
	}
	for _, f := range state.Frontier {
		seenNames[f.Name] = struct{}{}
		seenStmts[normalizeStatementKey(f.Statement)] = struct{}{}
	}

	batchCfg := cfg.Batch
	batchCfg.OutDir = proofsDir

	// Phase 1: Explore each domain in sequence, compounding the shared library.
	for roundIdx, dom := range domains {
		if err := ctx.Err(); err != nil {
			break
		}
		roundNum := (state.SessionCount-1)*len(domains) + roundIdx + 1
		cands, gerr := generator.Generate(ctx, dom, roundNum, lib.All(), state.Refuted, perDomain)
		if gerr != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: generate domain %q: %w", dom, gerr)
		}

		filtered := make([]LeanConjecture, 0, len(cands))
		for _, c := range cands {
			name := strings.TrimSpace(c.Name)
			stmt := strings.TrimSpace(c.Statement)
			key := normalizeStatementKey(stmt)
			if name == "" || stmt == "" || strings.Contains(name, ".") {
				continue
			}
			if ValidateLeanQualifiedIdent(name) != nil || ValidateLeanStatement(stmt) != nil {
				continue
			}
			if _, ok := seenNames[name]; ok {
				continue
			}
			if _, ok := seenStmts[key]; ok {
				continue
			}
			seenNames[name] = struct{}{}
			seenStmts[key] = struct{}{}
			c.Name = name
			c.Statement = stmt
			if c.Domain == "" {
				c.Domain = dom
			}
			if c.MaxAttempts <= 0 {
				c.MaxAttempts = maxAttempts
			}
			filtered = append(filtered, c)
		}
		if len(filtered) == 0 {
			continue
		}

		outcomes, berr := RunProofBatch(ctx, filtered, lib, proposer, decomposer, batchCfg)
		if berr != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: batch domain %q: %w", dom, berr)
		}
		for i, o := range outcomes {
			switch {
			case o.EpistemicStatus == "PROVED" && o.VerifiedByLean:
				rep.NewTheorems = append(rep.NewTheorems, o.Name)
			case o.EpistemicStatus == "REFUTED" && o.VerifiedByLean:
				rep.RefutedThisSession++
				if o.Attempts == 0 {
					rep.ZeroCallRefutations++
				}
				state.Refuted = append(state.Refuted, o.Statement)
			default:
				state.Frontier = append(state.Frontier, filtered[i])
			}
		}
	}

	// Phase 2: Wake-Sleep Frontier Carryover if the library grew and stuck items exist.
	if len(state.Frontier) > 0 && len(lib.Names()) > libBefore && ctx.Err() == nil {
		carryCfg := batchCfg
		carryCfg.TreeSearch = true
		outcomes, ferr := RunProofBatch(ctx, state.Frontier, lib, proposer, decomposer, carryCfg)
		if ferr != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: frontier carryover: %w", ferr)
		}
		remaining := make([]LeanConjecture, 0, len(state.Frontier))
		for i, o := range outcomes {
			switch {
			case o.EpistemicStatus == "PROVED" && o.VerifiedByLean:
				rep.NewTheorems = append(rep.NewTheorems, o.Name)
				rep.FrontierRescued = append(rep.FrontierRescued, o.Name)
			case o.EpistemicStatus == "REFUTED" && o.VerifiedByLean:
				rep.RefutedThisSession++
				if o.Attempts == 0 {
					rep.ZeroCallRefutations++
				}
				state.Refuted = append(state.Refuted, o.Statement)
			default:
				remaining = append(remaining, state.Frontier[i])
			}
		}
		state.Frontier = remaining
	}

	// Phase 3: Persist library, strategy memory, and campaign state.
	if len(lib.Names()) > 0 {
		if err := lib.SaveJSONL(libPath); err != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: save lemmas: %w", err)
		}
	}
	if stratMem != nil && stratMem.Len() > 0 {
		if err := stratMem.SaveJSONL(stratPath); err != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: save strategy memory: %w", err)
		}
	}
	if err := saveCampaignState(statePath, state); err != nil {
		return nil, fmt.Errorf("RunLeanResearchCampaign: save state: %w", err)
	}

	// Phase 4: Optional SHA-256 tamper-evident bundle export & verification.
	if cfg.SealBundle && len(lib.Names()) > 0 {
		theoryPath := filepath.Join(cfg.WorkspaceDir, "theory.lean")
		manifestPath := theoryPath + ".bundle.json"
		manifest, eerr := ExportTheoryBundle(ctx, lib, cfg.Batch.LeanBin, theoryPath, manifestPath)
		if eerr != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: seal bundle: %w", eerr)
		}
		vrep, verr := VerifyTheoryBundle(ctx, manifestPath, cfg.Batch.LeanBin)
		if verr != nil {
			return nil, fmt.Errorf("RunLeanResearchCampaign: verify sealed bundle: %w", verr)
		}
		rep.BundleSHA256 = manifest.TheorySHA256
		rep.BundleVerified = vrep.SHA256Match && vrep.LeanVerified && vrep.AxiomsClean
	}

	rep.FrontierRemaining = len(state.Frontier)
	rep.LibrarySizeAfter = len(lib.Names())
	rep.ElapsedMs = time.Since(start).Milliseconds()
	if esc, ok := proposer.(*EscalatingProposer); ok {
		st := esc.Stats()
		rep.Escalation = &st
	}
	if err := appendCampaignJournal(journalPath, rep); err != nil {
		return nil, fmt.Errorf("RunLeanResearchCampaign: append journal: %w", err)
	}
	return rep, nil
}
