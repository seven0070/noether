package vade

import (
	"encoding/json"
	"os"
	"path/filepath"
	"testing"
)

func TestIdentitySignVerifyRoundTripAndTamper(t *testing.T) {
	key, err := GenerateIdentityKey("auditor")
	if err != nil {
		t.Fatalf("GenerateIdentityKey: %v", err)
	}
	if err := key.Validate(); err != nil {
		t.Fatalf("Validate: %v", err)
	}

	att, err := SignHumanGatePromotion(key, "reviewer-a", "lean-4.37.1", "abc123", "promote HelperA")
	if err != nil {
		t.Fatalf("SignHumanGatePromotion: %v", err)
	}
	if err := VerifyAttestation(*att); err != nil {
		t.Fatalf("VerifyAttestation: %v", err)
	}

	tampered := *att
	tampered.Approver = "attacker"
	if err := VerifyAttestation(tampered); err == nil {
		t.Fatal("expected tampered approver to fail verification")
	}
	tampered = *att
	tampered.Signature = att.Signature[:len(att.Signature)-2] + "00"
	if err := VerifyAttestation(tampered); err == nil {
		t.Fatal("expected tampered signature to fail verification")
	}

	bundleAtt, err := SignAuditBundleAttestation(key, "noether-verify", "deadbeef", "bundle")
	if err != nil {
		t.Fatalf("SignAuditBundleAttestation: %v", err)
	}
	if err := VerifyAttestation(*bundleAtt); err != nil {
		t.Fatalf("verify audit bundle attestation: %v", err)
	}

	workerAtt, err := SignWorkerResultAttestation(key, "worker-01", "job1", "arthash", "job1|arthash")
	if err != nil {
		t.Fatalf("SignWorkerResultAttestation: %v", err)
	}
	if err := VerifyAttestation(*workerAtt); err != nil {
		t.Fatalf("verify worker attestation: %v", err)
	}
}

func TestIdentityKeyStorageRoundTrip(t *testing.T) {
	home := t.TempDir()
	key, err := EnsureIdentityKey(home, "node-a")
	if err != nil {
		t.Fatalf("EnsureIdentityKey: %v", err)
	}
	loaded, err := LoadIdentityKey(IdentityKeyPath(home))
	if err != nil {
		t.Fatalf("LoadIdentityKey: %v", err)
	}
	if loaded.KeyID != key.KeyID || loaded.PublicKey != key.PublicKey {
		t.Fatalf("loaded key mismatch: %+v vs %+v", loaded.PublicOnly(), key.PublicOnly())
	}
	info, err := os.Stat(IdentityKeyPath(home))
	if err != nil {
		t.Fatalf("stat identity: %v", err)
	}
	if info.Mode().Perm()&0o077 != 0 {
		t.Fatalf("identity key permissions too open: %o", info.Mode().Perm())
	}
}

func TestUnsignedLibraryLedgerStillVerifiesAndSignedLedgerDetectsTamper(t *testing.T) {
	home := t.TempDir()
	libRoot := VerifiedLibraryRoot(home)
	if err := os.MkdirAll(libRoot, 0o755); err != nil {
		t.Fatalf("mkdir library: %v", err)
	}

	// Historical unsigned entry: no signature fields.
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:                "PROMOTE",
		LibraryHash:           "aa",
		ParentHash:            "",
		ModuleHashes:          map[string]string{"HelperA": "bb"},
		LeanToolchain:         "leanprover/lean4:v4.37.1",
		SubstrateManifestHash: "cc",
		Timestamp:             "2026-01-01T00:00:00Z",
	}); err != nil {
		t.Fatalf("append unsigned ledger: %v", err)
	}
	count, intact, _, err := vlVerifyLedger(libRoot)
	if err != nil || !intact || count != 1 {
		t.Fatalf("unsigned ledger should verify: count=%d intact=%v err=%v", count, intact, err)
	}
	rep, err := VerifyLibraryLedgerCustody(home)
	if err != nil {
		t.Fatalf("VerifyLibraryLedgerCustody unsigned: %v", err)
	}
	if rep.UnsignedEntries != 1 || rep.SignedEntries != 0 {
		t.Fatalf("expected 1 unsigned entry, got %+v", rep)
	}

	if _, err := EnsureIdentityKey(home, "lib-signer"); err != nil {
		t.Fatalf("EnsureIdentityKey: %v", err)
	}
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:                "PROMOTE",
		LibraryHash:           "dd",
		ParentHash:            "aa",
		ModuleHashes:          map[string]string{"HelperA": "bb", "HelperB": "ee"},
		LeanToolchain:         "leanprover/lean4:v4.37.1",
		SubstrateManifestHash: "cc",
		Timestamp:             "2026-01-02T00:00:00Z",
		Approver:              "human-reviewer",
		VerifierID:            "lean-4.37.1",
	}); err != nil {
		t.Fatalf("append signed ledger: %v", err)
	}
	rep, err = VerifyLibraryLedgerCustody(home)
	if err != nil {
		t.Fatalf("VerifyLibraryLedgerCustody signed: %v", err)
	}
	if !rep.HashChainIntact || !rep.SignaturesValid || rep.SignedEntries != 1 || rep.UnsignedEntries != 1 {
		t.Fatalf("expected mixed signed/unsigned custody, got %+v", rep)
	}

	ledgerPath := filepath.Join(libRoot, "ledger.jsonl")
	raw, err := os.ReadFile(ledgerPath)
	if err != nil {
		t.Fatalf("read ledger: %v", err)
	}
	var lines [][]byte
	start := 0
	for i, b := range raw {
		if b == '\n' {
			if i > start {
				lines = append(lines, append([]byte(nil), raw[start:i]...))
			}
			start = i + 1
		}
	}
	if len(lines) != 2 {
		t.Fatalf("expected 2 ledger lines, got %d", len(lines))
	}
	var signed LibraryLedgerEntry
	if err := json.Unmarshal(lines[1], &signed); err != nil {
		t.Fatalf("parse signed entry: %v", err)
	}
	if signed.Signature == "" || signed.Approver != "human-reviewer" {
		t.Fatalf("expected signed promotion with approver, got %+v", signed)
	}
	signed.Approver = "forged-approver"
	tampered, err := json.Marshal(signed)
	if err != nil {
		t.Fatalf("marshal tampered: %v", err)
	}
	out := append(append(lines[0], '\n'), append(tampered, '\n')...)
	if err := os.WriteFile(ledgerPath, out, 0o644); err != nil {
		t.Fatalf("write tampered ledger: %v", err)
	}
	if _, intact, _, err := vlVerifyLedger(libRoot); err == nil && intact {
		t.Fatal("expected tampered signed ledger to fail closed")
	}
}

func TestUnsignedCoverageLedgerStillVerifies(t *testing.T) {
	home := t.TempDir()
	path := coverageLedgerPath(home)
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir coverage dir: %v", err)
	}
	entry := FrontierCoverageEntry{
		Seq:                   1,
		Timestamp:             "2026-01-01T00:00:00Z",
		ESPrimes:              []int{137},
		ESVerifiedModules:     []string{"ES137"},
		CollatzMaxK:           2,
		CollatzModulus:        4,
		CollatzCoveredClasses: 1,
		CollatzCoveredPct:     25,
		LeanVerified:          false,
		OpenConjectureCount:   12,
		OpenConjectureHonesty: true,
		PrevHash:              fsGenesisPrev,
	}
	entry.EntryHash = computeCoverageEntryHash(entry)
	raw, err := json.Marshal(entry)
	if err != nil {
		t.Fatalf("marshal coverage: %v", err)
	}
	if err := os.WriteFile(path, append(raw, '\n'), 0o644); err != nil {
		t.Fatalf("write coverage ledger: %v", err)
	}
	count, intact, err := VerifyFrontierCoverageLedger(home)
	if err != nil || !intact || count != 1 {
		t.Fatalf("unsigned coverage ledger should verify: count=%d intact=%v err=%v", count, intact, err)
	}

	if _, err := EnsureIdentityKey(home, "cov-signer"); err != nil {
		t.Fatalf("EnsureIdentityKey: %v", err)
	}
	if _, _, err := appendCoverageLedgerEntry(home, FrontierCoverageEntry{
		Timestamp:             "2026-01-02T00:00:00Z",
		ESPrimes:              []int{137, 149},
		ESVerifiedModules:     []string{"ES137", "ES149"},
		CollatzMaxK:           3,
		CollatzModulus:        8,
		OpenConjectureCount:   12,
		OpenConjectureHonesty: true,
	}); err != nil {
		t.Fatalf("append signed coverage: %v", err)
	}
	count, intact, err = VerifyFrontierCoverageLedger(home)
	if err != nil || !intact || count != 2 {
		t.Fatalf("mixed coverage ledger should verify: count=%d intact=%v err=%v", count, intact, err)
	}
}

func TestAuditBundleManifestSignVerifyAndTamper(t *testing.T) {
	key, err := GenerateIdentityKey("bundle")
	if err != nil {
		t.Fatalf("GenerateIdentityKey: %v", err)
	}
	m := AuditBundleManifest{
		Schema:                abBundleSchema,
		GeneratedAt:           "2026-01-01T00:00:00Z",
		ActiveLibraryHash:     "aa",
		SubstrateManifestHash: "bb",
		LeanToolchain:         "leanprover/lean4:v4.37.1",
		ModuleCount:           1,
		FileHashes:            map[string]string{"modules/A.lean": "cc"},
		OpenConjectureHonesty: true,
	}
	if err := signAuditBundleManifest(key, &m, "lean-4.37.1"); err != nil {
		t.Fatalf("signAuditBundleManifest: %v", err)
	}
	if err := verifyAuditBundleManifestSignature(m); err != nil {
		t.Fatalf("verifyAuditBundleManifestSignature: %v", err)
	}
	m.ModuleCount = 99
	if err := verifyAuditBundleManifestSignature(m); err == nil {
		t.Fatal("expected tampered audit bundle manifest to fail signature verification")
	}

	unsigned := AuditBundleManifest{Schema: abBundleSchema, OpenConjectureHonesty: true}
	if err := verifyAuditBundleManifestSignature(unsigned); err != nil {
		t.Fatalf("unsigned historical bundle must still verify: %v", err)
	}
}

func TestQuarantineHumanGateAttestation(t *testing.T) {
	home := t.TempDir()
	qs, err := OpenQuarantineStore(home)
	if err != nil {
		t.Fatalf("OpenQuarantineStore: %v", err)
	}
	item := ExternalItem{
		ID:            "ext-1",
		Kind:          "web",
		Title:         "note",
		Body:          "untrusted",
		URL:           "https://example.invalid/x",
		SourceHost:    "example.invalid",
		SHA256:        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
		ContentSHA256: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
		Label:         ExternalUnverifiedLabel,
		Status:        QuarantineStatusPending,
	}
	if err := qs.Put(item); err != nil {
		t.Fatalf("Put: %v", err)
	}
	key, err := GenerateIdentityKey("gate")
	if err != nil {
		t.Fatalf("GenerateIdentityKey: %v", err)
	}
	att, err := PromoteQuarantinedItemAttested(qs, "ext-1", true, true, "alice", "lean-4.37.1", key)
	if err != nil {
		t.Fatalf("PromoteQuarantinedItemAttested: %v", err)
	}
	if att == nil {
		t.Fatal("expected attestation")
	}
	if err := VerifyAttestation(*att); err != nil {
		t.Fatalf("VerifyAttestation: %v", err)
	}
	got, ok := qs.Get("ext-1")
	if !ok || got.Attestation == nil || got.Reviewer != "alice" {
		t.Fatalf("expected stored attestation, got %+v", got)
	}
}
