package vade

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

// BundledTheorem records cryptographic identity and Lean 4 axiom provenance
// for one theorem inside a tamper-evident Noether Lean theory bundle.
type BundledTheorem struct {
	Name      string `json:"name"`
	Statement string `json:"statement"`
	Domain    string `json:"domain,omitempty"`
	Axioms    string `json:"axioms"`
}

// TheoryBundleManifest is a self-describing, SHA-256-sealed manifest pairing a
// standalone zero-Mathlib `.lean` theory file with its verified theorem index.
type TheoryBundleManifest struct {
	SchemaVersion string           `json:"schema_version"`
	GeneratedAt   string           `json:"generated_at"`
	LeanVersion   string           `json:"lean_version"`
	TheoryFile    string           `json:"theory_file"`
	TheorySHA256  string           `json:"theory_sha256"`
	CoreDefs      []string         `json:"core_defs,omitempty"`
	TheoremCount  int              `json:"theorem_count"`
	Theorems      []BundledTheorem `json:"theorems"`
}

// BundleVerifyReport summarizes an independent zero-trust verification of a
// TheoryBundleManifest and its `.lean` file.
type BundleVerifyReport struct {
	ManifestPath    string `json:"manifest_path"`
	TheoryPath      string `json:"theory_path"`
	SHA256Match     bool   `json:"sha256_match"`
	PurityPassed    bool   `json:"purity_passed"`
	LeanVerified    bool   `json:"lean_verified"`
	AxiomsClean     bool   `json:"axioms_clean"`
	TheoremCount    int    `json:"theorem_count"`
	ElapsedMs       int64  `json:"elapsed_ms"`
}

func sha256Hex(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

func detectLeanVersion(ctx context.Context, leanBin string) string {
	cmd := exec.CommandContext(ctx, leanBin, "--version")
	out, err := cmd.Output()
	if err != nil {
		return "unknown"
	}
	line := strings.TrimSpace(strings.Split(string(out), "\n")[0])
	if line == "" {
		return "unknown"
	}
	return line
}

// ExportTheoryBundle exports lib to outPath (via ExportVerifiedTheory) and
// writes a tamper-evident SHA-256 manifest at manifestPath containing the Lean
// version, file digest, and per-theorem `#print axioms` audit lines.
func ExportTheoryBundle(ctx context.Context, lib *LemmaLibrary, leanBin, outPath, manifestPath string) (*TheoryBundleManifest, error) {
	if leanBin == "" {
		resolved, err := exec.LookPath("lean")
		if err != nil {
			return nil, fmt.Errorf("ExportTheoryBundle: lean not found on PATH: %w", err)
		}
		leanBin = resolved
	}
	rep, err := ExportVerifiedTheory(ctx, lib, leanBin, outPath)
	if err != nil {
		return nil, err
	}

	raw, err := os.ReadFile(outPath)
	if err != nil {
		return nil, fmt.Errorf("ExportTheoryBundle: read exported file: %w", err)
	}

	// Capture exact per-theorem axiom lines via Lean 4.
	var auditSrc strings.Builder
	auditSrc.Write(raw)
	auditSrc.WriteByte('\n')
	for _, name := range rep.TheoremNames {
		fmt.Fprintf(&auditSrc, "#print axioms %s\n", name)
	}
	cmd := exec.CommandContext(ctx, leanBin, "--stdin")
	cmd.Stdin = strings.NewReader(auditSrc.String())
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("ExportTheoryBundle: axiom capture failed: %v (%s%s)", err, strings.TrimSpace(stdout.String()), strings.TrimSpace(stderr.String()))
	}

	axByName := make(map[string]string, len(rep.TheoremNames))
	for _, line := range strings.Split(stdout.String(), "\n") {
		trimmed := strings.TrimSpace(line)
		for _, name := range rep.TheoremNames {
			if strings.HasPrefix(trimmed, "'"+name+"' ") {
				axByName[name] = trimmed
			}
		}
	}

	lemmas := lib.All()
	bundled := make([]BundledTheorem, 0, len(lemmas))
	for _, l := range lemmas {
		axLine, ok := axByName[l.Name]
		if !ok {
			return nil, fmt.Errorf("ExportTheoryBundle: missing axiom line for %q", l.Name)
		}
		if _, err := VerifyLeanAxiomOutput(axLine, l.Name); err != nil {
			return nil, fmt.Errorf("ExportTheoryBundle: axiom check failed for %q: %w", l.Name, err)
		}
		bundled = append(bundled, BundledTheorem{
			Name:      l.Name,
			Statement: l.Statement,
			Domain:    l.Domain,
			Axioms:    axLine,
		})
	}

	if strings.TrimSpace(manifestPath) == "" {
		manifestPath = outPath + ".bundle.json"
	}
	manifest := &TheoryBundleManifest{
		SchemaVersion: "noether-lean-bundle/v1",
		GeneratedAt:   time.Now().UTC().Format(time.RFC3339),
		LeanVersion:   detectLeanVersion(ctx, leanBin),
		TheoryFile:    filepath.Base(outPath),
		TheorySHA256:  sha256Hex(raw),
		CoreDefs:      rep.CoreDefs,
		TheoremCount:  len(bundled),
		Theorems:      bundled,
	}

	encoded, err := json.MarshalIndent(manifest, "", "  ")
	if err != nil {
		return nil, fmt.Errorf("ExportTheoryBundle: marshal manifest: %w", err)
	}
	if err := os.WriteFile(manifestPath, append(encoded, '\n'), 0o644); err != nil {
		return nil, fmt.Errorf("ExportTheoryBundle: write manifest %q: %w", manifestPath, err)
	}
	return manifest, nil
}

// VerifyTheoryBundle independently verifies a TheoryBundleManifest and its
// sibling `.lean` file:
//  1. Validates manifest schema and non-empty theorem list.
//  2. Recomputes SHA-256 of the `.lean` file and rejects any tamper/mismatch.
//  3. Runs VerifyLeanPurity on the `.lean` file.
//  4. Re-compiles the `.lean` file in Lean 4 with `#print axioms` on every
//     manifested theorem and verifies clean standard axioms only.
func VerifyTheoryBundle(ctx context.Context, manifestPath, leanBin string) (*BundleVerifyReport, error) {
	if strings.TrimSpace(manifestPath) == "" {
		return nil, errors.New("VerifyTheoryBundle: manifestPath is required")
	}
	if leanBin == "" {
		resolved, err := exec.LookPath("lean")
		if err != nil {
			return nil, fmt.Errorf("VerifyTheoryBundle: lean not found on PATH: %w", err)
		}
		leanBin = resolved
	}

	start := time.Now()
	rawManifest, err := os.ReadFile(manifestPath)
	if err != nil {
		return nil, fmt.Errorf("VerifyTheoryBundle: read manifest: %w", err)
	}
	var m TheoryBundleManifest
	if err := json.Unmarshal(rawManifest, &m); err != nil {
		return nil, fmt.Errorf("VerifyTheoryBundle: parse manifest: %w", err)
	}
	if m.SchemaVersion != "noether-lean-bundle/v1" {
		return nil, fmt.Errorf("VerifyTheoryBundle: unsupported schema_version %q", m.SchemaVersion)
	}
	if m.TheoryFile == "" || filepath.Base(m.TheoryFile) != m.TheoryFile {
		return nil, fmt.Errorf("VerifyTheoryBundle: invalid theory_file %q", m.TheoryFile)
	}
	if len(m.Theorems) == 0 || m.TheoremCount != len(m.Theorems) {
		return nil, fmt.Errorf("VerifyTheoryBundle: invalid theorem_count (%d vs %d)", m.TheoremCount, len(m.Theorems))
	}

	theoryPath := filepath.Join(filepath.Dir(manifestPath), m.TheoryFile)
	rawTheory, err := os.ReadFile(theoryPath)
	if err != nil {
		return nil, fmt.Errorf("VerifyTheoryBundle: read theory %q: %w", theoryPath, err)
	}

	actualHash := sha256Hex(rawTheory)
	if actualHash != m.TheorySHA256 {
		return nil, fmt.Errorf("VerifyTheoryBundle: SHA-256 mismatch (tampered theory file): expected %s, got %s", m.TheorySHA256, actualHash)
	}

	if err := VerifyLeanPurity(theoryPath); err != nil {
		return nil, fmt.Errorf("VerifyTheoryBundle: purity check failed: %w", err)
	}

	var auditSrc strings.Builder
	auditSrc.Write(rawTheory)
	auditSrc.WriteByte('\n')
	for _, th := range m.Theorems {
		if err := ValidateLeanIdent(th.Name); err != nil {
			return nil, fmt.Errorf("VerifyTheoryBundle: invalid theorem name %q: %w", th.Name, err)
		}
		fmt.Fprintf(&auditSrc, "#print axioms %s\n", th.Name)
	}

	cmd := exec.CommandContext(ctx, leanBin, "--stdin")
	cmd.Stdin = strings.NewReader(auditSrc.String())
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("VerifyTheoryBundle: lean verification failed: %v (%s%s)", err, strings.TrimSpace(stdout.String()), strings.TrimSpace(stderr.String()))
	}

	axByName := make(map[string]string, len(m.Theorems))
	for _, line := range strings.Split(stdout.String(), "\n") {
		trimmed := strings.TrimSpace(line)
		for _, th := range m.Theorems {
			if strings.HasPrefix(trimmed, "'"+th.Name+"' ") {
				axByName[th.Name] = trimmed
			}
		}
	}
	for _, th := range m.Theorems {
		axLine, ok := axByName[th.Name]
		if !ok {
			return nil, fmt.Errorf("VerifyTheoryBundle: missing #print axioms output for %q", th.Name)
		}
		if _, err := VerifyLeanAxiomOutput(axLine, th.Name); err != nil {
			return nil, fmt.Errorf("VerifyTheoryBundle: axiom audit failed for %q: %w", th.Name, err)
		}
	}

	return &BundleVerifyReport{
		ManifestPath: manifestPath,
		TheoryPath:   theoryPath,
		SHA256Match:  true,
		PurityPassed: true,
		LeanVerified: true,
		AxiomsClean:  true,
		TheoremCount: len(m.Theorems),
		ElapsedMs:    time.Since(start).Milliseconds(),
	}, nil
}
