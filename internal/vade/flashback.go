package vade

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

// FlashbackMeta describes a saved point-in-time checkpoint of VADE workspace state
// (inspired by ALIEN's Flashbacks for safe branching and instant rollback).
type FlashbackMeta struct {
	ID              string            `json:"id"`
	Label           string            `json:"label"`
	CreatedAt       string            `json:"created_at"`
	LedgerEntries   int               `json:"ledger_entries"`
	LedgerHeadHash  string            `json:"ledger_head_hash,omitempty"`
	Counterexamples int               `json:"counterexamples"`
	FileHashes      map[string]string `json:"file_hashes"`
}

var flashbackTrackedFiles = []string{"ledger.jsonl", "memory.json", "genomes.json"}

func flashbacksDir(outDir string) string {
	return filepath.Join(outDir, ".flashbacks")
}

// SaveFlashback creates an integrity-hashed checkpoint of ledger.jsonl, memory.json,
// and genomes.json inside <outDir>/.flashbacks/<id>/.
func SaveFlashback(outDir, label string) (*FlashbackMeta, error) {
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade flashback: mkdir workspace: %w", err)
	}
	now := time.Now().UTC()
	slug := sanitizeIdent(label)
	if slug == "" {
		slug = "checkpoint"
	}
	id := fmt.Sprintf("%s_%s", now.Format("20060102T150405.000000000Z"), slug)
	snapDir := filepath.Join(flashbacksDir(outDir), id)
	if err := os.MkdirAll(snapDir, 0o755); err != nil {
		return nil, fmt.Errorf("vade flashback: mkdir snapshot: %w", err)
	}

	meta := &FlashbackMeta{
		ID:         id,
		Label:      label,
		CreatedAt:  now.Format(time.RFC3339),
		FileHashes: make(map[string]string),
	}

	for _, name := range flashbackTrackedFiles {
		src := filepath.Join(outDir, name)
		data, err := os.ReadFile(src)
		if os.IsNotExist(err) {
			continue
		}
		if err != nil {
			return nil, fmt.Errorf("vade flashback: read %s: %w", name, err)
		}
		dst := filepath.Join(snapDir, name)
		if err := os.WriteFile(dst, data, 0o644); err != nil {
			return nil, fmt.Errorf("vade flashback: write %s: %w", name, err)
		}
		h, err := HashFile(dst)
		if err != nil {
			return nil, err
		}
		meta.FileHashes[name] = h
	}

	if _, ok := meta.FileHashes["ledger.jsonl"]; ok {
		entries, err := LoadLedger(filepath.Join(snapDir, "ledger.jsonl"))
		if err != nil {
			return nil, fmt.Errorf("vade flashback: ledger unreadable: %w", err)
		}
		if err := VerifyHashChain(entries); err != nil {
			return nil, fmt.Errorf("vade flashback: refusing to snapshot corrupt ledger: %w", err)
		}
		meta.LedgerEntries = len(entries)
		if len(entries) > 0 {
			meta.LedgerHeadHash = entries[len(entries)-1].EntryHash
		}
	}
	if _, ok := meta.FileHashes["memory.json"]; ok {
		if mem, err := OpenFailureMemory(filepath.Join(snapDir, "memory.json")); err == nil {
			meta.Counterexamples = len(mem.All())
		}
	}

	b, err := json.MarshalIndent(meta, "", "  ")
	if err != nil {
		return nil, err
	}
	if err := os.WriteFile(filepath.Join(snapDir, "meta.json"), append(b, '\n'), 0o644); err != nil {
		return nil, err
	}
	return meta, nil
}

// ListFlashbacks returns all saved flashbacks in <outDir>/.flashbacks/, newest first.
func ListFlashbacks(outDir string) ([]FlashbackMeta, error) {
	dir := flashbacksDir(outDir)
	ents, err := os.ReadDir(dir)
	if os.IsNotExist(err) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	var out []FlashbackMeta
	for _, de := range ents {
		if !de.IsDir() {
			continue
		}
		raw, err := os.ReadFile(filepath.Join(dir, de.Name(), "meta.json"))
		if err != nil {
			continue
		}
		var m FlashbackMeta
		if err := json.Unmarshal(raw, &m); err == nil {
			out = append(out, m)
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].ID > out[j].ID })
	return out, nil
}

// RestoreFlashback verifies the snapshot's SHA-256 hashes and restores ledger.jsonl,
// memory.json, and genomes.json in outDir back to that exact checkpoint.
func RestoreFlashback(outDir, id string) (*FlashbackMeta, error) {
	if strings.Contains(id, "/") || strings.Contains(id, "\\") || strings.Contains(id, "..") || id == "" {
		return nil, fmt.Errorf("vade flashback: invalid id %q", id)
	}
	snapDir := filepath.Join(flashbacksDir(outDir), id)
	raw, err := os.ReadFile(filepath.Join(snapDir, "meta.json"))
	if err != nil {
		return nil, fmt.Errorf("vade flashback: snapshot %q not found: %w", id, err)
	}
	var meta FlashbackMeta
	if err := json.Unmarshal(raw, &meta); err != nil {
		return nil, fmt.Errorf("vade flashback: corrupt meta.json: %w", err)
	}

	// Verify integrity of every snapshot file BEFORE mutating workspace.
	payloads := make(map[string][]byte, len(meta.FileHashes))
	for name, wantHash := range meta.FileHashes {
		p := filepath.Join(snapDir, name)
		gotHash, herr := HashFile(p)
		if herr != nil {
			return nil, fmt.Errorf("vade flashback: missing file %s: %w", name, herr)
		}
		if gotHash != wantHash {
			return nil, fmt.Errorf("vade flashback: digest mismatch for %s (snapshot tampered)", name)
		}
		b, rerr := os.ReadFile(p)
		if rerr != nil {
			return nil, rerr
		}
		payloads[name] = b
	}

	// Restore tracked files (removing any tracked file that did not exist at snapshot time).
	for _, name := range flashbackTrackedFiles {
		dst := filepath.Join(outDir, name)
		if data, ok := payloads[name]; ok {
			if err := os.WriteFile(dst, data, 0o644); err != nil {
				return nil, fmt.Errorf("vade flashback: restore %s: %w", name, err)
			}
		} else {
			_ = os.Remove(dst)
		}
	}
	return &meta, nil
}
