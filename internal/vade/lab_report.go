package vade

import (
	"bufio"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

// WorkspaceSummary aggregates the full state of a Stair 19 Research Lab
// workspace (`lemmas.jsonl`, `campaign_state.json`, `journal.jsonl`, and
// `theory.lean.bundle.json`).
type WorkspaceSummary struct {
	WorkspaceDir       string               `json:"workspace_dir"`
	SessionsCompleted  int                  `json:"sessions_completed"`
	TotalTheorems      int                  `json:"total_theorems"`
	PreludeTheorems    int                  `json:"prelude_theorems"`
	DiscoveredTheorems int                  `json:"discovered_theorems"`
	RefutedCount       int                  `json:"refuted_count"`
	FrontierCount      int                  `json:"frontier_count"`
	ByDomain           map[string]int       `json:"by_domain"`
	Discovered         []VerifiedLemma      `json:"discovered,omitempty"`
	BundleSHA256       string               `json:"bundle_sha256,omitempty"`
	BundleLeanVersion  string               `json:"bundle_lean_version,omitempty"`
	BundleTheoremCount int                  `json:"bundle_theorem_count,omitempty"`
	Journal            []LeanCampaignReport `json:"journal,omitempty"`
}

// InspectResearchWorkspace reads and summarizes a Stair 19 campaign workspace.
func InspectResearchWorkspace(workspaceDir string) (*WorkspaceSummary, error) {
	if strings.TrimSpace(workspaceDir) == "" {
		return nil, errors.New("InspectResearchWorkspace: workspaceDir is required")
	}
	if _, err := os.Stat(workspaceDir); err != nil {
		return nil, fmt.Errorf("InspectResearchWorkspace: stat %q: %w", workspaceDir, err)
	}

	preludeNames := make(map[string]bool)
	for _, p := range NoetherPrelude() {
		preludeNames[p.Name] = true
	}

	summary := &WorkspaceSummary{
		WorkspaceDir: workspaceDir,
		ByDomain:     make(map[string]int),
	}

	libPath := filepath.Join(workspaceDir, "lemmas.jsonl")
	if _, err := os.Stat(libPath); err == nil {
		lib := NewLemmaLibrary()
		if err := lib.LoadJSONL(libPath); err != nil {
			return nil, fmt.Errorf("InspectResearchWorkspace: load lemmas: %w", err)
		}
		for _, l := range lib.All() {
			summary.TotalTheorems++
			dom := l.Domain
			if dom == "" {
				dom = "unspecified"
			}
			summary.ByDomain[dom]++
			if preludeNames[l.Name] {
				summary.PreludeTheorems++
			} else {
				summary.DiscoveredTheorems++
				summary.Discovered = append(summary.Discovered, l)
			}
		}
	}

	statePath := filepath.Join(workspaceDir, "campaign_state.json")
	if _, err := os.Stat(statePath); err == nil {
		st, err := loadCampaignState(statePath)
		if err != nil {
			return nil, fmt.Errorf("InspectResearchWorkspace: load state: %w", err)
		}
		summary.SessionsCompleted = st.SessionCount
		summary.RefutedCount = len(st.Refuted)
		summary.FrontierCount = len(st.Frontier)
	}

	bundlePath := filepath.Join(workspaceDir, "theory.lean.bundle.json")
	if raw, err := os.ReadFile(bundlePath); err == nil {
		var m TheoryBundleManifest
		if err := json.Unmarshal(raw, &m); err == nil {
			summary.BundleSHA256 = m.TheorySHA256
			summary.BundleLeanVersion = m.LeanVersion
			summary.BundleTheoremCount = m.TheoremCount
		}
	}

	journalPath := filepath.Join(workspaceDir, "journal.jsonl")
	if f, err := os.Open(journalPath); err == nil {
		defer f.Close()
		sc := bufio.NewScanner(f)
		sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
		for sc.Scan() {
			line := strings.TrimSpace(sc.Text())
			if line == "" {
				continue
			}
			var entry LeanCampaignReport
			if err := json.Unmarshal([]byte(line), &entry); err == nil {
				summary.Journal = append(summary.Journal, entry)
			}
		}
	}

	return summary, nil
}

// RenderResearchReportMarkdown formats summary as a clean, publication-ready
// Markdown report documenting verified theorems, domain coverage, session
// progression, and the tamper-evident SHA-256 bundle digest.
func RenderResearchReportMarkdown(s *WorkspaceSummary) string {
	if s == nil {
		return ""
	}
	var sb strings.Builder
	sb.WriteString("# Noether Research Lab Report\n\n")
	fmt.Fprintf(&sb, "- **Workspace:** `%s`\n", s.WorkspaceDir)
	fmt.Fprintf(&sb, "- **Sessions Completed:** `%d`\n", s.SessionsCompleted)
	fmt.Fprintf(&sb, "- **Total Verified Theorems:** `%d` (`%d` Prelude + `%d` Newly Discovered)\n",
		s.TotalTheorems, s.PreludeTheorems, s.DiscoveredTheorems)
	fmt.Fprintf(&sb, "- **Refuted False Conjectures:** `%d`\n", s.RefutedCount)
	fmt.Fprintf(&sb, "- **Frontier Queue Remaining:** `%d`\n", s.FrontierCount)
	if s.BundleSHA256 != "" {
		fmt.Fprintf(&sb, "- **Sealed Theory Bundle SHA-256:** `%s` (`%d` theorems, `%s`)\n",
			s.BundleSHA256, s.BundleTheoremCount, s.BundleLeanVersion)
	}
	sb.WriteString("\n## Coverage by Domain\n\n")
	sb.WriteString("| Domain | Verified Theorems |\n|---|---:|\n")
	domains := make([]string, 0, len(s.ByDomain))
	for d := range s.ByDomain {
		domains = append(domains, d)
	}
	sort.Strings(domains)
	for _, d := range domains {
		fmt.Fprintf(&sb, "| `%s` | %d |\n", d, s.ByDomain[d])
	}

	if len(s.Journal) > 0 {
		sb.WriteString("\n## Session Journal\n\n")
		sb.WriteString("| Session | Domains | New | Rescued | Refuted | Library | Bundle Verified | Elapsed |\n")
		sb.WriteString("|---:|---|---:|---:|---:|---:|:---:|---:|\n")
		for _, j := range s.Journal {
			fmt.Fprintf(&sb, "| #%d | `%s` | %d | %d | %d | %d → %d | %v | %dms |\n",
				j.SessionNumber, strings.Join(j.DomainsRun, ","), len(j.NewTheorems),
				len(j.FrontierRescued), j.RefutedThisSession,
				j.LibrarySizeBefore, j.LibrarySizeAfter, j.BundleVerified, j.ElapsedMs)
		}
	}

	if len(s.Discovered) > 0 {
		sb.WriteString("\n## Newly Discovered Verified Theorems\n\n")
		for _, l := range s.Discovered {
			fmt.Fprintf(&sb, "- **`%s`** (`%s`): `%s`\n", l.Name, l.Domain, l.Statement)
		}
	}

	if s.BundleSHA256 != "" {
		sb.WriteString("\n## Independent Zero-Trust Verification\n\n")
		sb.WriteString("```bash\n")
		fmt.Fprintf(&sb, "noether vade lean-verify-bundle --manifest %s\n", filepath.Join(s.WorkspaceDir, "theory.lean.bundle.json"))
		sb.WriteString("```\n")
	}

	return sb.String()
}
