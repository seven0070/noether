package aibridge

import (
	"noether/internal/diag"
)

// Limits caps sandboxed AI verification execution resources.
type Limits struct {
	MaxSteps  int64 `json:"max_steps,omitempty"`
	MaxDepth  int   `json:"max_depth,omitempty"`
	MaxMemMB  int   `json:"max_mem_mb,omitempty"`
	TimeoutMS int   `json:"timeout_ms,omitempty"`
}

// Request is a structured verification request from an AI proposer.
type Request struct {
	ID       string `json:"id"`
	Mode     string `json:"mode"` // "program" | "conjecture" | "witness"
	Source   string `json:"source"`
	CertJSON string `json:"cert_json,omitempty"`
	Strategy string `json:"strategy,omitempty"`
	Limits   Limits `json:"limits,omitempty"`
	Strict   bool   `json:"strict,omitempty"`
}

// Metrics records execution timing and engine details.
type Metrics struct {
	WallMS float64 `json:"wall_ms"`
	Steps  int64   `json:"steps"`
	Engine string  `json:"engine"`
}

// Response is a machine-readable TCB-verified verdict returned to the AI proposer.
type Response struct {
	ID             string            `json:"id"`
	Status         string            `json:"status"` // "PROVED"|"REFUTED"|"CERTIFIED"|"BOUNDED"|"CHECKED"|"UNKNOWN"|"INVALID"
	CertValid      bool              `json:"cert_valid"`
	CertDigest     string            `json:"cert_digest,omitempty"`
	TCBVerified    bool              `json:"tcb_verified"`
	Counterexample map[string]string `json:"counterexample,omitempty"`
	Witness        string            `json:"witness,omitempty"`
	StdoutExcerpt  string            `json:"stdout_excerpt,omitempty"`
	Diagnostics    []diag.Diagnostic `json:"diagnostics,omitempty"`
	RepairHints    []string          `json:"repair_hints,omitempty"`
	Metrics        Metrics           `json:"metrics"`
}
