package pkgcert

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"

	"noether/internal/kernel"
)

const SchemaV1 = "noether.pkg/v1"

// Package is a self-contained, content-addressed Proof-Carrying Artifact (Level 10)
// that anyone can verify offline against internal/kernel in milliseconds.
type Package struct {
	Schema         string              `json:"schema"`
	Name           string              `json:"name"`
	Source         string              `json:"source"`
	SourceSHA256   string              `json:"source_sha256"`
	ArtifactSHA256 string              `json:"artifact_sha256,omitempty"`
	OverallStatus  kernel.Status       `json:"overall_status"`
	Cert           *kernel.Cert `json:"cert"`
}

func sha256Hex(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

// Build assembles a Proof-Carrying Package from .noe source, an optional compiled
// artifact's bytes, and a kernel-verified Certificate.
func Build(name string, source []byte, artifact []byte, cert *kernel.Cert) (*Package, error) {
	if cert == nil {
		return nil, fmt.Errorf("pkgcert: certificate is required")
	}
	if err := kernel.Verify(cert); err != nil {
		return nil, fmt.Errorf("pkgcert: certificate failed kernel verification: %w", err)
	}
	pkg := &Package{
		Schema:        SchemaV1,
		Name:          name,
		Source:        string(source),
		SourceSHA256:  sha256Hex(source),
		OverallStatus: cert.OverallStatus,
		Cert:          cert,
	}
	if len(artifact) > 0 {
		pkg.ArtifactSHA256 = sha256Hex(artifact)
	}
	return pkg, nil
}

// WriteJSON serializes a package to disk.
func WriteJSON(path string, pkg *Package) error {
	b, err := json.MarshalIndent(pkg, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

// ReadJSON loads a package from disk.
func ReadJSON(path string) (*Package, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var pkg Package
	if err := json.Unmarshal(b, &pkg); err != nil {
		return nil, fmt.Errorf("pkgcert: invalid JSON: %w", err)
	}
	return &pkg, nil
}

// Verify performs offline zero-trust verification of a Proof-Carrying Package:
// checks schema, source SHA-256, status agreement, and full kernel proof verification.
func Verify(pkg *Package) error {
	if pkg == nil {
		return fmt.Errorf("pkgcert: nil package")
	}
	if pkg.Schema != SchemaV1 {
		return fmt.Errorf("pkgcert: unsupported schema %q", pkg.Schema)
	}
	if got := sha256Hex([]byte(pkg.Source)); got != pkg.SourceSHA256 {
		return fmt.Errorf("pkgcert: source SHA-256 mismatch (got %s, want %s)", got, pkg.SourceSHA256)
	}
	if pkg.Cert == nil {
		return fmt.Errorf("pkgcert: missing embedded certificate")
	}
	if err := kernel.Verify(pkg.Cert); err != nil {
		return fmt.Errorf("pkgcert: embedded certificate invalid: %w", err)
	}
	if pkg.OverallStatus != pkg.Cert.OverallStatus {
		return fmt.Errorf("pkgcert: overall_status %q disagrees with cert %q", pkg.OverallStatus, pkg.Cert.OverallStatus)
	}
	return nil
}
