package envelope

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"strings"

	"noether/internal/drat"
	"noether/internal/kernel"
)

const SchemaV1 = "noether.envelope/v1"

// Envelope is the canonical zero-trust Proof-Carrying Envelope for untrusted
// external actors (external SAT/SMT solvers, AI conjecture engines, Pi,
// OpenSandbox workers, or partner bots). Origin metadata is NEVER trusted:
// only internal/kernel or internal/drat decides the verified epistemic rank.
type Envelope struct {
	Schema       string        `json:"schema"`
	Origin       string        `json:"origin"`        // e.g. "cadical", "z3", "aibridge", "opensandbox", "fish"
	Claim        string        `json:"claim"`         // human-readable claim
	SourceSHA256 string        `json:"source_sha256"` // sha256 of input problem/program
	Kind         string        `json:"kind"`          // "cert" or "drat"
	Cert         *kernel.Cert  `json:"cert,omitempty"`
	CNF          string        `json:"cnf,omitempty"`  // DIMACS CNF (when kind=="drat")
	DRAT         string        `json:"drat,omitempty"` // DRAT proof text (when kind=="drat")
}

// Verdict is the independent TCB verification outcome for an Envelope.
type Verdict struct {
	Valid          bool          `json:"valid"`
	Origin         string        `json:"origin"`
	Kind           string        `json:"kind"`
	VerifiedStatus kernel.Status `json:"verified_status"`
	DigestSHA256   string        `json:"digest_sha256,omitempty"`
	Error          string        `json:"error,omitempty"`
}

func sha256Hex(b []byte) string {
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

// ReadJSON reads an Envelope from a JSON file.
func ReadJSON(path string) (*Envelope, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var env Envelope
	if err := json.Unmarshal(b, &env); err != nil {
		return nil, fmt.Errorf("envelope: invalid JSON: %w", err)
	}
	return &env, nil
}

// WriteJSON writes an Envelope to a JSON file.
func WriteJSON(path string, env *Envelope) error {
	b, err := json.MarshalIndent(env, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

// Verify independently verifies an untrusted Envelope against the minimal TCB.
func Verify(env *Envelope) Verdict {
	if env == nil {
		return Verdict{Valid: false, VerifiedStatus: kernel.StatusRefuted, Error: "nil envelope"}
	}
	v := Verdict{Origin: env.Origin, Kind: env.Kind}
	if env.Schema != SchemaV1 {
		v.VerifiedStatus = kernel.StatusRefuted
		v.Error = fmt.Sprintf("unsupported schema %q", env.Schema)
		return v
	}
	switch env.Kind {
	case "cert":
		if env.Cert == nil {
			v.VerifiedStatus = kernel.StatusRefuted
			v.Error = "missing cert payload"
			return v
		}
		if err := kernel.Verify(env.Cert); err != nil {
			v.VerifiedStatus = kernel.StatusRefuted
			v.Error = err.Error()
			return v
		}
		v.Valid = true
		v.VerifiedStatus = env.Cert.OverallStatus
		v.DigestSHA256 = env.Cert.KernelDigestSHA256
		return v

	case "drat":
		if strings.TrimSpace(env.CNF) == "" || strings.TrimSpace(env.DRAT) == "" {
			v.VerifiedStatus = kernel.StatusRefuted
			v.Error = "missing cnf or drat payload"
			return v
		}
		if env.SourceSHA256 != "" {
			if got := sha256Hex([]byte(env.CNF)); got != env.SourceSHA256 {
				v.VerifiedStatus = kernel.StatusRefuted
				v.Error = fmt.Sprintf("cnf sha256 mismatch (got %s, want %s)", got, env.SourceSHA256)
				return v
			}
		}
		dopts := drat.Options{}
		maxVar, clauses, err := drat.ParseDIMACS(strings.NewReader(env.CNF), dopts)
		if err != nil {
			v.VerifiedStatus = kernel.StatusRefuted
			v.Error = fmt.Sprintf("invalid DIMACS: %v", err)
			return v
		}
		steps, err := drat.ParseDRAT(strings.NewReader(env.DRAT), maxVar, dopts)
		if err != nil {
			v.VerifiedStatus = kernel.StatusRefuted
			v.Error = fmt.Sprintf("invalid DRAT: %v", err)
			return v
		}
		if _, err := drat.Verify(maxVar, clauses, steps, dopts); err != nil {
			v.VerifiedStatus = kernel.StatusRefuted
			v.Error = fmt.Sprintf("DRAT verification failed: %v", err)
			return v
		}
		v.Valid = true
		v.VerifiedStatus = kernel.StatusProved
		v.DigestSHA256 = sha256Hex([]byte(env.CNF + "\n---\n" + env.DRAT))
		return v

	default:
		v.VerifiedStatus = kernel.StatusRefuted
		v.Error = fmt.Sprintf("unsupported envelope kind %q", env.Kind)
		return v
	}
}
