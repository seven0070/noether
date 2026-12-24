package vade

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

// SinkTheorem summarizes a Lean-4-proved infinite theorem for the pinned truth sink.
type SinkTheorem struct {
	Family           string `json:"family"`
	Formula          string `json:"formula"`
	MinShift         int    `json:"min_shift"`
	LeanVerified     bool   `json:"lean_verified"`
	LiteratureStatus string `json:"literature_status"`
	LeanAxioms       string `json:"lean_axioms,omitempty"`
}

// SinkAlgebra summarizes a frozen-kernel verified algebraic proof or refutation.
type SinkAlgebra struct {
	Name            string `json:"name"`
	Goal            string `json:"goal"`
	EpistemicStatus string `json:"epistemic_status"`
	Detail          string `json:"detail"`
}

// TruthSink is a compact, deterministic "Pinned Attention Sink" packet (inspired by
// PersonaPlex's pinned system prompt) designed to stay permanently at the front of
// an AI/MCP session so long discovery runs never drift or repeat refuted dead ends.
type TruthSink struct {
	GeneratedAt            string                 `json:"generated_at"`
	WorkspaceDir           string                 `json:"workspace_dir"`
	LedgerEntries          int                    `json:"ledger_entries"`
	LedgerHeadHash         string                 `json:"ledger_head_hash"`
	HashChainOK            bool                   `json:"hash_chain_ok"`
	PinnedRules            []string               `json:"pinned_rules"`
	ProvedInfinite         []SinkTheorem          `json:"proved_infinite"`
	ProvedExact            map[string]map[int]int `json:"proved_exact"`
	ProvedAlgebra          []SinkAlgebra          `json:"proved_algebra"`
	RefutedCounterexamples []Counterexample       `json:"refuted_counterexamples"`
	PromptBlock            string                 `json:"prompt_block"`
}

// BuildTruthSink constructs a verified Pinned Truth & Failure Sink from a VADE
// workspace directory (reading ledger.jsonl and memory.json if present).
func BuildTruthSink(outDir string, maxCounterexamples int) (*TruthSink, error) {
	if maxCounterexamples <= 0 {
		maxCounterexamples = 32
	}
	sink := &TruthSink{
		GeneratedAt:  time.Now().UTC().Format(time.RFC3339),
		WorkspaceDir: outDir,
		HashChainOK:  true,
		PinnedRules: []string{
			"GENERATOR != JUDGE: Only Noether's frozen TCB (internal/drat, internal/kernel, pure-kernel Lean 4) may stamp PROVED or REFUTED.",
			"HONEST EPISTEMIC LABELS: Never upgrade BOUNDED or UNKNOWN to PROVED without a verified infinite proof or finite counterexample.",
			"NO SHORTCUTS: Lean 4 theorems must have zero sorry, zero native_decide, and axioms strictly within [propext, Classical.choice, Quot.sound].",
			"HONEST NOVELTY: Mark unconfirmed discoveries as candidate-novel-unconfirmed; never claim literature novelty without expert confirmation.",
			"NEVER REPEAT REFUTED FORMULAS: Check the pinned FailureMemory counterexamples below before proposing any conjecture.",
		},
		ProvedExact: make(map[string]map[int]int),
	}

	ledgerPath := filepath.Join(outDir, "ledger.jsonl")
	if _, err := os.Stat(ledgerPath); err == nil {
		entries, err := LoadLedger(ledgerPath)
		if err != nil {
			return nil, err
		}
		if err := VerifyHashChain(entries); err != nil {
			sink.HashChainOK = false
			return sink, fmt.Errorf("vade sink: ledger hash chain invalid: %w", err)
		}
		sink.LedgerEntries = len(entries)
		if len(entries) > 0 {
			sink.LedgerHeadHash = entries[len(entries)-1].EntryHash
		}
		for _, e := range entries {
			switch e.Kind {
			case "exact_value":
				if e.EpistemicStatus == "PROVED" && e.VerifiedByTCB {
					if sink.ProvedExact[e.Family] == nil {
						sink.ProvedExact[e.Family] = make(map[int]int)
					}
					sink.ProvedExact[e.Family][e.Shift] = e.ExactValue
				}
			case "infinite_theorem":
				if e.EpistemicStatus == "PROVED" && e.LeanVerified {
					sink.ProvedInfinite = append(sink.ProvedInfinite, SinkTheorem{
						Family:           e.Family,
						Formula:          e.Formula,
						MinShift:         e.MinShift,
						LeanVerified:     e.LeanVerified,
						LiteratureStatus: e.LiteratureStatus,
						LeanAxioms:       e.LeanAxioms,
					})
				}
			case "algebra_cert":
				if e.VerifiedByTCB && (e.EpistemicStatus == "PROVED" || e.EpistemicStatus == "REFUTED") {
					sink.ProvedAlgebra = append(sink.ProvedAlgebra, SinkAlgebra{
						Name:            e.Family,
						Goal:            e.Formula,
						EpistemicStatus: e.EpistemicStatus,
						Detail:          e.Detail,
					})
				}
			}
		}
	}

	memPath := filepath.Join(outDir, "memory.json")
	if _, err := os.Stat(memPath); err == nil {
		mem, err := OpenFailureMemory(memPath)
		if err != nil {
			return nil, err
		}
		all := mem.All()
		if len(all) > maxCounterexamples {
			all = all[len(all)-maxCounterexamples:]
		}
		sink.RefutedCounterexamples = all
	}

	sink.PromptBlock = renderTruthSinkPrompt(sink)
	return sink, nil
}

func renderTruthSinkPrompt(s *TruthSink) string {
	var sb strings.Builder
	sb.WriteString("=== NOETHER PINNED TRUTH & FAILURE SINK ===\n")
	head := s.LedgerHeadHash
	if len(head) > 16 {
		head = head[:16] + "..."
	}
	if head == "" {
		head = "empty"
	}
	fmt.Fprintf(&sb, "Ledger: %d entries (hash_chain_ok=%v, head=%s)\n\n", s.LedgerEntries, s.HashChainOK, head)

	sb.WriteString("[PINNED AXIOMS & TCB RULES]\n")
	for i, r := range s.PinnedRules {
		fmt.Fprintf(&sb, "%d. %s\n", i+1, r)
	}

	if len(s.ProvedInfinite) > 0 {
		sb.WriteString("\n[PROVED INFINITE THEOREMS (PURE-KERNEL LEAN 4)]\n")
		for _, th := range s.ProvedInfinite {
			fmt.Fprintf(&sb, "- %s: ∀ c >= %d, R = %s [%s]\n", th.Family, th.MinShift, th.Formula, th.LiteratureStatus)
		}
	}

	if len(s.ProvedExact) > 0 {
		sb.WriteString("\n[VERIFIED FINITE FRONTIER]\n")
		fams := make([]string, 0, len(s.ProvedExact))
		for f := range s.ProvedExact {
			fams = append(fams, f)
		}
		sort.Strings(fams)
		for _, f := range fams {
			m := s.ProvedExact[f]
			shifts := make([]int, 0, len(m))
			for sh := range m {
				shifts = append(shifts, sh)
			}
			sort.Ints(shifts)
			pairs := make([]string, len(shifts))
			for i, sh := range shifts {
				pairs[i] = fmt.Sprintf("c=%d:%d", sh, m[sh])
			}
			fmt.Fprintf(&sb, "- %s: %s\n", f, strings.Join(pairs, ", "))
		}
	}

	if len(s.ProvedAlgebra) > 0 {
		sb.WriteString("\n[VERIFIED ALGEBRA & Q-SOS CERTIFICATES]\n")
		for _, a := range s.ProvedAlgebra {
			fmt.Fprintf(&sb, "- [%s] %s: %s\n", a.EpistemicStatus, a.Name, a.Goal)
		}
	}

	if len(s.RefutedCounterexamples) > 0 {
		sb.WriteString("\n[REFUTED DEAD ENDS — DO NOT RE-PROPOSE]\n")
		for _, cx := range s.RefutedCounterexamples {
			fmt.Fprintf(&sb, "- %s | %s -> %s\n", cx.Family, cx.FormulaDesc, cx.Reason)
		}
	}
	sb.WriteString("=== END PINNED TRUTH SINK ===\n")
	return sb.String()
}
