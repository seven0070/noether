package kernel

import (
	"encoding/json"

	"noether/internal/diag"
)

// Status represents the honest epistemic status of an obligation or result.
type Status string

const (
	StatusProved    Status = "PROVED"
	StatusRefuted   Status = "REFUTED"
	StatusCertified Status = "CERTIFIED"
	StatusBounded   Status = "BOUNDED"
	StatusChecked   Status = "CHECKED"
	StatusUnknown   Status = "UNKNOWN"
)

// Rule identifies a kernel-verified proof rule.
type Rule string

const (
	RuleRefl          Rule = "Refl"
	RuleSym           Rule = "Sym"
	RuleTrans         Rule = "Trans"
	RuleCong          Rule = "Cong"
	RulePolyEq        Rule = "PolyEq"
	RuleLinArith      Rule = "LinArith"
	RuleIntervalBound Rule = "IntervalBound"
	RuleSatUnsatRup   Rule = "SatUnsatRup"
	RuleSatModel      Rule = "SatModel"
	RuleBoundedForall Rule = "BoundedForall"
	RuleInduction1D   Rule = "Induction1D"
	RulePrimeCert     Rule = "PrimeCert"
	RuleSOS           Rule = "SOS"
	RuleBuckinghamPi  Rule = "BuckinghamPi"
	RuleCheckedSim    Rule = "CheckedSim"
	RuleRuntimeCheck  Rule = "RuntimeCheck"
	RuleCollatzSieve  Rule = "CollatzSieve"
	RuleCollatzRange  Rule = "CollatzRange"

	// cert/v2 proof rules.
	RuleGrobnerIdeal    Rule = "GrobnerIdeal"
	RuleNullstellensatz Rule = "Nullstellensatz"
	RuleSmtUnsat        Rule = "SmtUnsat"
	RuleSmtModel        Rule = "SmtModel"
	RuleMatCert         Rule = "MatCert"
	RuleOdeEnclosure    Rule = "OdeEnclosure"
	RuleQuantumCert     Rule = "QuantumCert"
	RulePdeMonitor      Rule = "PdeMonitor"
	RuleBmcCert         Rule = "BmcCert"
	RuleSynthCert       Rule = "SynthCert"
	RuleLoopInvariant   Rule = "LoopInvariant"
)

// Obligation is a single kernel-verifiable proof entry inside a Cert.
type Obligation struct {
	ID        string          `json:"id"`
	Span      diag.Span       `json:"span"`
	Status    Status          `json:"status"`
	Rule      Rule            `json:"rule"`
	Goal      string          `json:"goal"`
	Evidence  json.RawMessage `json:"evidence,omitempty"`
	SubProofs []Obligation    `json:"sub_proofs,omitempty"`
}

// Cert is the canonical cert/v1 JSON proof certificate.
type Cert struct {
	Schema             string       `json:"schema"`
	Lang               string       `json:"lang"`
	SourceSHA256       string       `json:"source_sha256"`
	GeneratedAt        string       `json:"generated_at"`
	OverallStatus      Status       `json:"overall_status"`
	Obligations        []Obligation `json:"obligations"`
	KernelDigestSHA256 string       `json:"kernel_digest_sha256"`
}
