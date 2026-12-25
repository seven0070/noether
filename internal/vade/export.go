package vade

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

// TheoryExportReport summarizes a standalone Lean 4 theory file exported and
// independently kernel-verified by ExportVerifiedTheory.
type TheoryExportReport struct {
	OutPath        string   `json:"out_path"`
	TheoremCount   int      `json:"theorem_count"`
	CoreDefs       []string `json:"core_defs,omitempty"`
	VerifiedByLean bool     `json:"verified_by_lean"`
	CleanAxioms    bool     `json:"clean_axioms"`
	ElapsedMs      int64    `json:"elapsed_ms"`
	TheoremNames   []string `json:"theorem_names"`
}

// ExportVerifiedTheory compiles all verified lemmas in lib into a single
// standalone, zero-Mathlib Lean 4 `.lean` theory file at outPath and verifies
// the entire file end-to-end with Lean 4 (including `#print axioms` anti-cheat
// checking on every single exported theorem).
func ExportVerifiedTheory(ctx context.Context, lib *LemmaLibrary, leanBin, outPath string) (*TheoryExportReport, error) {
	if lib == nil {
		return nil, errors.New("ExportVerifiedTheory: library is nil")
	}
	lemmas := lib.All()
	if len(lemmas) == 0 {
		return nil, errors.New("ExportVerifiedTheory: library is empty")
	}
	if strings.TrimSpace(outPath) == "" {
		return nil, errors.New("ExportVerifiedTheory: outPath is required")
	}
	if leanBin == "" {
		resolved, err := exec.LookPath("lean")
		if err != nil {
			return nil, fmt.Errorf("ExportVerifiedTheory: lean not found on PATH: %w", err)
		}
		leanBin = resolved
	}

	start := time.Now()

	// Validate every lemma before emitting.
	names := make([]string, 0, len(lemmas))
	var body strings.Builder
	for _, l := range lemmas {
		if err := ValidateLeanIdent(l.Name); err != nil {
			return nil, fmt.Errorf("ExportVerifiedTheory: invalid lemma name %q: %w", l.Name, err)
		}
		if err := ValidateLeanStatement(l.Statement); err != nil {
			return nil, fmt.Errorf("ExportVerifiedTheory: invalid statement for %q: %w", l.Name, err)
		}
		if err := VerifyCandidateProofBody(l.ProofBody); err != nil {
			return nil, fmt.Errorf("ExportVerifiedTheory: anti-cheat rejected %q: %w", l.Name, err)
		}
		names = append(names, l.Name)
		body.WriteString(renderLeanTheorem(l.Name, l.Statement, l.ProofBody))
		body.WriteByte('\n')
	}

	theoryBody := EnsureCoreDefs(body.String())

	var usedDefs []string
	for _, d := range noetherCoreLeanDefs {
		if strings.Contains(theoryBody, d.Header) {
			usedDefs = append(usedDefs, d.Symbol)
		}
	}

	header := fmt.Sprintf("-- Auto-generated standalone verified Noether theory (%d theorems, zero Mathlib)\n\n", len(lemmas))
	standaloneSrc := header + theoryBody

	// Build a temporary audit copy with `#print axioms <name>` for every theorem.
	var auditSrc strings.Builder
	auditSrc.WriteString(standaloneSrc)
	auditSrc.WriteByte('\n')
	for _, name := range names {
		fmt.Fprintf(&auditSrc, "#print axioms %s\n", name)
	}

	tmpFile, err := os.CreateTemp("", "noether-export-purity-*.lean")
	if err != nil {
		return nil, fmt.Errorf("ExportVerifiedTheory: temp file: %w", err)
	}
	tmpPath := tmpFile.Name()
	defer os.Remove(tmpPath)
	if _, err := tmpFile.WriteString(standaloneSrc); err != nil {
		_ = tmpFile.Close()
		return nil, fmt.Errorf("ExportVerifiedTheory: write temp: %w", err)
	}
	if err := tmpFile.Close(); err != nil {
		return nil, fmt.Errorf("ExportVerifiedTheory: close temp: %w", err)
	}
	if err := VerifyLeanPurity(tmpPath); err != nil {
		return nil, fmt.Errorf("ExportVerifiedTheory: purity check failed: %w", err)
	}

	cmd := exec.CommandContext(ctx, leanBin, "--stdin")
	cmd.Stdin = strings.NewReader(auditSrc.String())
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("ExportVerifiedTheory: lean verification failed: %v (%s%s)", err, strings.TrimSpace(stdout.String()), strings.TrimSpace(stderr.String()))
	}

	// Strictly verify `#print axioms` output line for every single exported theorem.
	lines := strings.Split(stdout.String(), "\n")
	lineByName := make(map[string]string, len(names))
	for _, rawLine := range lines {
		trimmed := strings.TrimSpace(rawLine)
		for _, name := range names {
			prefix := "'" + name + "' "
			if strings.HasPrefix(trimmed, prefix) {
				lineByName[name] = trimmed
			}
		}
	}
	for _, name := range names {
		axLine, ok := lineByName[name]
		if !ok {
			return nil, fmt.Errorf("ExportVerifiedTheory: missing #print axioms output for %q", name)
		}
		if _, err := VerifyLeanAxiomOutput(axLine, name); err != nil {
			return nil, fmt.Errorf("ExportVerifiedTheory: axiom audit failed for %q: %w", name, err)
		}
	}

	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		return nil, fmt.Errorf("ExportVerifiedTheory: mkdir: %w", err)
	}
	if err := os.WriteFile(outPath, []byte(standaloneSrc), 0o644); err != nil {
		return nil, fmt.Errorf("ExportVerifiedTheory: write %q: %w", outPath, err)
	}

	return &TheoryExportReport{
		OutPath:        outPath,
		TheoremCount:   len(lemmas),
		CoreDefs:       usedDefs,
		VerifiedByLean: true,
		CleanAxioms:    true,
		ElapsedMs:      time.Since(start).Milliseconds(),
		TheoremNames:   names,
	}, nil
}
