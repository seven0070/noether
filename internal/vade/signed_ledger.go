package vade

import (
	"bufio"
	"crypto/ed25519"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

// LedgerCustodyReport summarizes hash-chain and optional Ed25519 signature checks.
type LedgerCustodyReport struct {
	Path            string `json:"path"`
	Entries         int    `json:"entries"`
	HashChainIntact bool   `json:"hash_chain_intact"`
	SignedEntries   int    `json:"signed_entries"`
	UnsignedEntries int    `json:"unsigned_entries"`
	SignaturesValid bool   `json:"signatures_valid"`
	HeadHash        string `json:"head_hash,omitempty"`
	Error           string `json:"error,omitempty"`
}

func libraryLedgerSignPayload(e LibraryLedgerEntry) (string, error) {
	cp := e
	cp.EntryHash = ""
	cp.Signature = ""
	raw, err := json.Marshal(cp)
	if err != nil {
		return "", fmt.Errorf("vade: marshal library ledger sign payload: %w", err)
	}
	return string(raw), nil
}

func coverageLedgerSignPayload(e FrontierCoverageEntry) (string, error) {
	cp := e
	cp.EntryHash = ""
	cp.Signature = ""
	raw, err := json.Marshal(cp)
	if err != nil {
		return "", fmt.Errorf("vade: marshal coverage ledger sign payload: %w", err)
	}
	return string(raw), nil
}

func signLibraryLedgerEntry(key *IdentityKey, e *LibraryLedgerEntry) error {
	if key == nil || e == nil {
		return nil
	}
	e.SignerKeyID = key.KeyID
	e.SignerPub = key.PublicKey
	e.Approver = strings.TrimSpace(e.Approver)
	e.VerifierID = strings.TrimSpace(e.VerifierID)
	payload, err := libraryLedgerSignPayload(*e)
	if err != nil {
		return err
	}
	sig, err := key.SignBytes([]byte(payload))
	if err != nil {
		return err
	}
	e.Signature = sig
	return nil
}

func signCoverageLedgerEntry(key *IdentityKey, e *FrontierCoverageEntry) error {
	if key == nil || e == nil {
		return nil
	}
	e.SignerKeyID = key.KeyID
	e.SignerPub = key.PublicKey
	payload, err := coverageLedgerSignPayload(*e)
	if err != nil {
		return err
	}
	sig, err := key.SignBytes([]byte(payload))
	if err != nil {
		return err
	}
	e.Signature = sig
	return nil
}

func verifyOptionalLedgerSignature(signerPub, signerKeyID, signature, payload string) error {
	signature = strings.TrimSpace(signature)
	if signature == "" {
		// Unsigned historical entries remain valid.
		if strings.TrimSpace(signerPub) != "" || strings.TrimSpace(signerKeyID) != "" {
			return errors.New("vade: ledger signer fields present without signature")
		}
		return nil
	}
	pubRaw, err := decodeFixedHex(signerPub, identityPublicKeyBytes)
	if err != nil {
		return fmt.Errorf("vade: ledger signer_pub: %w", err)
	}
	pub := ed25519.PublicKey(pubRaw)
	wantID := ComputeIdentityKeyID(pub)
	if strings.TrimSpace(signerKeyID) != "" && signerKeyID != wantID {
		return fmt.Errorf("vade: ledger signer_key_id mismatch: got %s want %s", signerKeyID, wantID)
	}
	return VerifyEd25519Hex(pub, []byte(payload), signature)
}

func verifyLibraryLedgerEntrySignature(e LibraryLedgerEntry) error {
	payload, err := libraryLedgerSignPayload(e)
	if err != nil {
		return err
	}
	return verifyOptionalLedgerSignature(e.SignerPub, e.SignerKeyID, e.Signature, payload)
}

func verifyCoverageLedgerEntrySignature(e FrontierCoverageEntry) error {
	payload, err := coverageLedgerSignPayload(e)
	if err != nil {
		return err
	}
	return verifyOptionalLedgerSignature(e.SignerPub, e.SignerKeyID, e.Signature, payload)
}

func maybeSignLibraryLedgerEntry(libRoot string, entry *LibraryLedgerEntry) error {
	if entry == nil {
		return errors.New("vade: nil library ledger entry")
	}
	home := filepath.Dir(libRoot)
	key, err := LoadIdentityIfPresent(home)
	if err != nil {
		return err
	}
	if key == nil {
		return nil
	}
	return signLibraryLedgerEntry(key, entry)
}

func maybeSignCoverageLedgerEntry(home string, entry *FrontierCoverageEntry) error {
	if entry == nil {
		return errors.New("vade: nil coverage ledger entry")
	}
	key, err := LoadIdentityIfPresent(home)
	if err != nil {
		return err
	}
	if key == nil {
		return nil
	}
	return signCoverageLedgerEntry(key, entry)
}

// VerifyLibraryLedgerCustody verifies the library ledger hash chain and any Ed25519 signatures.
// Unsigned historical entries are accepted.
func VerifyLibraryLedgerCustody(home string) (*LedgerCustodyReport, error) {
	libRoot := VerifiedLibraryRoot(home)
	path := filepath.Join(libRoot, "ledger.jsonl")
	rep := &LedgerCustodyReport{Path: path, SignaturesValid: true}
	count, intact, head, err := vlVerifyLedger(libRoot)
	rep.Entries = count
	rep.HashChainIntact = intact && err == nil
	rep.HeadHash = head
	if err != nil {
		rep.Error = err.Error()
		rep.SignaturesValid = false
		return rep, err
	}
	if !intact {
		rep.Error = "library ledger hash chain invalid"
		rep.SignaturesValid = false
		return rep, errors.New("vade: " + rep.Error)
	}
	signed, unsigned, sigErr := countLibraryLedgerSignatures(path)
	rep.SignedEntries = signed
	rep.UnsignedEntries = unsigned
	if sigErr != nil {
		rep.SignaturesValid = false
		rep.Error = sigErr.Error()
		return rep, sigErr
	}
	return rep, nil
}

// VerifyCoverageLedgerCustody verifies frontier_coverage.jsonl hash chain and signatures.
func VerifyCoverageLedgerCustody(home string) (*LedgerCustodyReport, error) {
	path := coverageLedgerPath(home)
	rep := &LedgerCustodyReport{Path: path, SignaturesValid: true}
	count, intact, err := VerifyFrontierCoverageLedger(home)
	rep.Entries = count
	rep.HashChainIntact = intact && err == nil
	if err != nil {
		rep.Error = err.Error()
		rep.SignaturesValid = false
		return rep, err
	}
	if !intact {
		rep.Error = "coverage ledger hash chain invalid"
		rep.SignaturesValid = false
		return rep, errors.New("vade: " + rep.Error)
	}
	signed, unsigned, sigErr := countCoverageLedgerSignatures(path)
	rep.SignedEntries = signed
	rep.UnsignedEntries = unsigned
	if sigErr != nil {
		rep.SignaturesValid = false
		rep.Error = sigErr.Error()
		return rep, sigErr
	}
	return rep, nil
}

func countLibraryLedgerSignatures(path string) (signed, unsigned int, err error) {
	f, err := os.Open(path)
	if os.IsNotExist(err) {
		return 0, 0, nil
	}
	if err != nil {
		return 0, 0, err
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var entry LibraryLedgerEntry
		if uerr := json.Unmarshal([]byte(line), &entry); uerr != nil {
			return signed, unsigned, uerr
		}
		if strings.TrimSpace(entry.Signature) == "" {
			unsigned++
			continue
		}
		signed++
	}
	return signed, unsigned, sc.Err()
}

func countCoverageLedgerSignatures(path string) (signed, unsigned int, err error) {
	f, err := os.Open(path)
	if os.IsNotExist(err) {
		return 0, 0, nil
	}
	if err != nil {
		return 0, 0, err
	}
	defer f.Close()
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if line == "" {
			continue
		}
		var entry FrontierCoverageEntry
		if uerr := json.Unmarshal([]byte(line), &entry); uerr != nil {
			return signed, unsigned, uerr
		}
		if strings.TrimSpace(entry.Signature) == "" {
			unsigned++
			continue
		}
		signed++
	}
	return signed, unsigned, sc.Err()
}

// PromoteQuarantinedItemAttested promotes a quarantined item and attaches a signed human-gate attestation.
func PromoteQuarantinedItemAttested(q *QuarantineStore, id string, verifierPassed bool, humanApproved bool, reviewer, verifierID string, key *IdentityKey) (*SignedAttestation, error) {
	if q == nil {
		return nil, errors.New("vade: nil QuarantineStore")
	}
	if err := q.PromoteQuarantinedItem(id, verifierPassed, humanApproved, reviewer); err != nil {
		return nil, err
	}
	it, ok := q.Get(id)
	if !ok {
		return nil, fmt.Errorf("vade: promoted item %q missing after promotion", id)
	}
	if key == nil {
		return nil, nil
	}
	payload := fmt.Sprintf("id:%s|sha256:%s|reviewer:%s|verifier:%s", it.ID, it.SHA256, strings.TrimSpace(reviewer), strings.TrimSpace(verifierID))
	att, err := SignHumanGatePromotion(key, reviewer, verifierID, it.SHA256, payload)
	if err != nil {
		return nil, err
	}
	if err := q.attachAttestation(id, att); err != nil {
		return att, err
	}
	return att, nil
}

func (q *QuarantineStore) attachAttestation(id string, att *SignedAttestation) error {
	if q == nil {
		return errors.New("vade: nil QuarantineStore")
	}
	q.mu.Lock()
	defer q.mu.Unlock()
	it, ok := q.items[id]
	if !ok {
		return fmt.Errorf("vade: unknown quarantined item %q", id)
	}
	it.Attestation = att
	q.items[id] = it
	return q.saveLocked()
}

func auditBundleSignPayload(m AuditBundleManifest) (string, error) {
	cp := m
	cp.BundleSHA256 = ""
	cp.Signature = ""
	raw, err := json.Marshal(cp)
	if err != nil {
		return "", err
	}
	return string(raw), nil
}

func signAuditBundleManifest(key *IdentityKey, m *AuditBundleManifest, verifierID string) error {
	if key == nil || m == nil {
		return nil
	}
	m.SignerKeyID = key.KeyID
	m.SignerPub = key.PublicKey
	m.VerifierID = strings.TrimSpace(verifierID)
	payload, err := auditBundleSignPayload(*m)
	if err != nil {
		return err
	}
	sig, err := key.SignBytes([]byte(payload))
	if err != nil {
		return err
	}
	m.Signature = sig
	return nil
}

func verifyAuditBundleManifestSignature(m AuditBundleManifest) error {
	if strings.TrimSpace(m.Signature) == "" {
		if strings.TrimSpace(m.SignerPub) != "" || strings.TrimSpace(m.SignerKeyID) != "" {
			return errors.New("vade: audit bundle signer fields present without signature")
		}
		return nil
	}
	payload, err := auditBundleSignPayload(m)
	if err != nil {
		return err
	}
	return verifyOptionalLedgerSignature(m.SignerPub, m.SignerKeyID, m.Signature, payload)
}
