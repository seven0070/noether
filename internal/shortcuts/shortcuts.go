package shortcuts

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"time"

	"noether/internal/kernel"
)

const SchemaV1 = "noether.shortcuts/v1"

// Shortcut is a reusable, kernel-verified proof lemma or formula shortcut
// mined from PROVED or CERTIFIED obligations. Never stores REFUTED/UNKNOWN.
type Shortcut struct {
	ID           string        `json:"id"`
	GoalNorm     string        `json:"goal_norm"`
	Rule         kernel.Rule   `json:"rule"`
	Status       kernel.Status `json:"status"`
	CertDigest   string        `json:"cert_digest"`
	SourceTarget string        `json:"source_target"`
	SavedAt      string        `json:"saved_at"`
	Hits         int           `json:"hits"`
}

// Library holds content-addressed verified shortcuts.
type Library struct {
	Schema    string     `json:"schema"`
	Shortcuts []Shortcut `json:"shortcuts"`
}

func normGoal(g string) string {
	return strings.Join(strings.Fields(strings.TrimSpace(g)), " ")
}

func shortcutID(goalNorm string, rule kernel.Rule) string {
	h := sha256.Sum256([]byte(string(rule) + "::" + goalNorm))
	return hex.EncodeToString(h[:8])
}

// Load reads a shortcut library from disk (returns empty library if missing).
func Load(path string) (*Library, error) {
	b, err := os.ReadFile(path)
	if os.IsNotExist(err) {
		return &Library{Schema: SchemaV1}, nil
	}
	if err != nil {
		return nil, err
	}
	var lib Library
	if err := json.Unmarshal(b, &lib); err != nil {
		return nil, fmt.Errorf("shortcuts: invalid JSON: %w", err)
	}
	if lib.Schema == "" {
		lib.Schema = SchemaV1
	}
	return &lib, nil
}

// Save writes the shortcut library to disk.
func Save(path string, lib *Library) error {
	lib.Schema = SchemaV1
	b, err := json.MarshalIndent(lib, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

// HarvestCert verifies a certificate against internal/kernel and mines every
// PROVED or CERTIFIED obligation as a reusable shortcut.
func (l *Library) HarvestCert(sourceTarget string, cert *kernel.Cert) (int, error) {
	if cert == nil {
		return 0, fmt.Errorf("shortcuts: nil cert")
	}
	if err := kernel.Verify(cert); err != nil {
		return 0, fmt.Errorf("shortcuts: refusing unverified cert: %w", err)
	}
	existing := make(map[string]int, len(l.Shortcuts))
	for i, s := range l.Shortcuts {
		existing[s.ID] = i
	}
	added := 0
	for _, ob := range cert.Obligations {
		if ob.Status != kernel.StatusProved && ob.Status != kernel.StatusCertified {
			continue
		}
		gn := normGoal(ob.Goal)
		if gn == "" {
			continue
		}
		id := shortcutID(gn, ob.Rule)
		if _, ok := existing[id]; ok {
			continue
		}
		l.Shortcuts = append(l.Shortcuts, Shortcut{
			ID:           id,
			GoalNorm:     gn,
			Rule:         ob.Rule,
			Status:       ob.Status,
			CertDigest:   cert.KernelDigestSHA256,
			SourceTarget: sourceTarget,
			SavedAt:      time.Now().UTC().Format(time.RFC3339),
		})
		existing[id] = len(l.Shortcuts) - 1
		added++
	}
	return added, nil
}

// Lookup finds a verified shortcut matching a normalized goal string.
func (l *Library) Lookup(goal string) (*Shortcut, bool) {
	gn := normGoal(goal)
	for i := range l.Shortcuts {
		if l.Shortcuts[i].GoalNorm == gn {
			l.Shortcuts[i].Hits++
			return &l.Shortcuts[i], true
		}
	}
	return nil, false
}
