package sandbox

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"strings"
)

// ---------------------------------------------------------------------------
// STRICT SANDBOX POLICY
//
// Modelled on the strict Claude Code sandbox settings (sandbox.enabled = true,
// allowUnsandboxedCommands = false, excludedCommands = [], enableWeakerNestedSandbox = false,
// empty network allow-lists). Re-implemented here in Go; no Anthropic code is used.
//
//   - the sandbox is MANDATORY: nothing runs when it is unavailable (no unsandboxed fallback);
//   - no command may be excluded from the sandbox;
//   - a WEAKER sandbox is refused: only the minimal-rootfs bubblewrap modes (ModeBwrapFSNetPid[Prlimit])
//     satisfy the policy -- not the unshare-only modes, not bwrap over the host's read-only root,
//     and never the tempdir fallback (this is what "weaker nested sandbox" means here: a nested/
//     degraded environment cannot silently downgrade isolation);
//   - the network is off (a fresh net namespace); the allow-lists must stay empty.
//
// The policy can only be tightened: a policy file that loosens any of these is rejected as a whole.
// ---------------------------------------------------------------------------

// PolicySchema identifies the recorded policy document.
const PolicySchema = "noether.sandbox-policy/v1"

// Network mirrors the Claude Code sandbox.network block. In a strict policy everything is empty/false.
type Network struct {
	AllowUnixSockets    []string `json:"allowUnixSockets"`
	AllowAllUnixSockets bool     `json:"allowAllUnixSockets"`
	AllowLocalBinding   bool     `json:"allowLocalBinding"`
	AllowedDomains      []string `json:"allowedDomains"`
	HTTPProxyPort       *int     `json:"httpProxyPort"`
	SocksProxyPort      *int     `json:"socksProxyPort"`
}

// Policy is the sandbox policy. Field names follow the Claude Code settings keys.
type Policy struct {
	Enabled                   bool     `json:"enabled"`
	AutoAllowBashIfSandboxed  bool     `json:"autoAllowBashIfSandboxed"`
	AllowUnsandboxedCommands  bool     `json:"allowUnsandboxedCommands"`
	ExcludedCommands          []string `json:"excludedCommands"`
	Network                   Network  `json:"network"`
	EnableWeakerNestedSandbox bool     `json:"enableWeakerNestedSandbox"`
}

// StrictPolicy is the one policy repair (and any caller that opts in) runs under.
func StrictPolicy() Policy {
	return Policy{Enabled: true, ExcludedCommands: []string{}, Network: Network{AllowUnixSockets: []string{}, AllowedDomains: []string{}}}
}

// MinMode is the weakest isolation mode the strict policy accepts.
const MinMode = ModeBwrapFSNetPid

// ModeRank orders isolation modes by strength. Unknown modes rank 0 (refused).
func ModeRank(m IsolationMode) int {
	switch m {
	case ModeBwrapFSNetPidPrlimit:
		return 5
	case ModeBwrapFSNetPid:
		return 4
	case ModeBwrapPrlimit:
		return 3
	case ModeBwrap:
		return 2
	case ModeUserNetPidPrlimit:
		return 2
	case ModeUserNetPid:
		return 1
	}
	return 0 // tempdir-fallback, "" and anything unrecognised
}

// PolicyError is returned when the policy refuses to run something. It never means "retry without
// the sandbox".
type PolicyError struct{ Reason string }

func (e *PolicyError) Error() string { return "sandbox policy: " + e.Reason }

// Validate reports why p is weaker than the strict policy. A weaker policy is never honoured.
func (p Policy) Validate() error {
	var bad []string
	if !p.Enabled {
		bad = append(bad, "sandbox.enabled must be true (the sandbox is mandatory)")
	}
	if p.AllowUnsandboxedCommands {
		bad = append(bad, "allowUnsandboxedCommands must be false (no unsandboxed fallback)")
	}
	if len(p.ExcludedCommands) > 0 {
		bad = append(bad, "excludedCommands must be empty (no command may bypass the sandbox)")
	}
	if p.EnableWeakerNestedSandbox {
		bad = append(bad, "enableWeakerNestedSandbox must be false (no weaker nested sandbox)")
	}
	if p.AutoAllowBashIfSandboxed {
		bad = append(bad, "autoAllowBashIfSandboxed must be false (being sandboxed is not an approval)")
	}
	n := p.Network
	if len(n.AllowUnixSockets) > 0 || n.AllowAllUnixSockets || n.AllowLocalBinding || len(n.AllowedDomains) > 0 || n.HTTPProxyPort != nil || n.SocksProxyPort != nil {
		bad = append(bad, "network allow-lists must be empty (the sandbox has no network)")
	}
	if len(bad) > 0 {
		return &PolicyError{Reason: "refusing a weaker policy: " + strings.Join(bad, "; ")}
	}
	return nil
}

// Admit enforces the policy for the isolation mode a command is about to run in. It returns a
// *PolicyError when the mode is weaker than the policy allows (the caller must then NOT execute).
func (p Policy) Admit(mode IsolationMode) error {
	if err := p.Validate(); err != nil {
		return err
	}
	if ModeRank(mode) < ModeRank(MinMode) {
		m := string(mode)
		if m == "" {
			m = "none"
		}
		return &PolicyError{Reason: fmt.Sprintf("isolation mode %q is weaker than the required %q; refusing to run unsandboxed or in a weaker sandbox", m, MinMode)}
	}
	return nil
}

// ParsePolicy parses a policy document in the Claude Code settings shape: either a bare sandbox
// object or {"sandbox": {...}}. Unknown keys are an error (fail closed). Omitted keys take the
// strict value. A document that loosens anything is rejected by Validate.
func ParsePolicy(data []byte) (Policy, error) {
	var wrapper struct {
		Sandbox json.RawMessage `json:"sandbox"`
	}
	body := bytes.TrimSpace(data)
	probe := json.NewDecoder(bytes.NewReader(body))
	if err := probe.Decode(&wrapper); err != nil {
		return Policy{}, &PolicyError{Reason: "unreadable policy: " + err.Error()}
	}
	if len(wrapper.Sandbox) > 0 {
		body = wrapper.Sandbox
	}
	p := StrictPolicy()
	dec := json.NewDecoder(bytes.NewReader(body))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&p); err != nil {
		return Policy{}, &PolicyError{Reason: "unreadable policy: " + err.Error()}
	}
	if err := p.Validate(); err != nil {
		return Policy{}, err
	}
	return p, nil
}

// LoadPolicy reads a policy file (see ParsePolicy).
func LoadPolicy(path string) (Policy, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return Policy{}, &PolicyError{Reason: "cannot read policy: " + err.Error()}
	}
	return ParsePolicy(b)
}

// JSON renders the policy as a Claude-Code-style settings document.
func (p Policy) JSON() []byte {
	b, _ := json.MarshalIndent(map[string]any{"sandbox": p}, "", "  ")
	return append(b, '\n')
}

// Digest is the SHA-256 of the canonical policy document.
func (p Policy) Digest() string {
	h := sha256.Sum256(p.JSON())
	return hex.EncodeToString(h[:])
}

// PolicyRecord is what gets recorded next to a result: which policy was enforced, in which mode.
type PolicyRecord struct {
	Schema                    string `json:"schema"`
	Name                      string `json:"name"`
	SHA256                    string `json:"sha256"`
	Enforced                  bool   `json:"enforced"`
	Mode                      string `json:"mode"`
	RequiredMode              string `json:"required_mode"`
	AllowUnsandboxedCommands  bool   `json:"allow_unsandboxed_commands"`
	EnableWeakerNestedSandbox bool   `json:"enable_weaker_nested_sandbox"`
	NetworkAllowed            bool   `json:"network_allowed"`
}

// Record builds the record for a run that was admitted in mode.
func (p Policy) Record(mode IsolationMode) PolicyRecord {
	return PolicyRecord{
		Schema: PolicySchema, Name: "strict (modelled on Claude Code sandbox settings)", SHA256: p.Digest(), Enforced: true,
		Mode: string(mode), RequiredMode: string(MinMode),
		AllowUnsandboxedCommands: p.AllowUnsandboxedCommands, EnableWeakerNestedSandbox: p.EnableWeakerNestedSandbox,
		NetworkAllowed: len(p.Network.AllowedDomains) > 0 || p.Network.AllowAllUnixSockets || p.Network.AllowLocalBinding,
	}
}
