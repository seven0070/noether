package vade

import (
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

const (
	identitySchema          = "noether.identity/v1"
	attestationSchema       = "noether.attestation/v1"
	identityKeyFileName     = "ed25519.json"
	identityDirName         = "identity"
	AttestKindHumanGate     = "human_gate_promotion"
	AttestKindAuditBundle   = "audit_bundle"
	AttestKindWorkerResult  = "worker_result"
	AttestKindLedgerEntry   = "ledger_entry"
	identityPrivateKeyBytes = ed25519.PrivateKeySize
	identityPublicKeyBytes  = ed25519.PublicKeySize
	identitySignatureBytes  = ed25519.SignatureSize
)

// IdentityKey is an Ed25519 node/human identity stored under $NOETHER_HOME/identity/.
type IdentityKey struct {
	Schema     string `json:"schema"`
	KeyID      string `json:"key_id"`
	PublicKey  string `json:"public_key"`
	PrivateKey string `json:"private_key,omitempty"`
	CreatedAt  string `json:"created_at"`
	Label      string `json:"label,omitempty"`
}

// SignedAttestation is a portable Ed25519 attestation over a canonical payload.
// External auditors verify Signature against PublicKey without contacting the signer.
type SignedAttestation struct {
	Schema      string `json:"schema"`
	Kind        string `json:"kind"`
	SubjectHash string `json:"subject_hash"`
	Approver    string `json:"approver,omitempty"`
	VerifierID  string `json:"verifier_id,omitempty"`
	WorkerID    string `json:"worker_id,omitempty"`
	Payload     string `json:"payload"`
	KeyID       string `json:"key_id"`
	PublicKey   string `json:"public_key"`
	Signature   string `json:"signature"`
	SignedAt    string `json:"signed_at"`
}

// IdentityDir returns $NOETHER_HOME/identity for the resolved home.
func IdentityDir(home string) string {
	return filepath.Join(ResolveNoetherHome(home), identityDirName)
}

// IdentityKeyPath returns the default on-disk Ed25519 identity path.
func IdentityKeyPath(home string) string {
	return filepath.Join(IdentityDir(home), identityKeyFileName)
}

// ComputeIdentityKeyID returns SHA-256 hex of the raw Ed25519 public key.
func ComputeIdentityKeyID(pub ed25519.PublicKey) string {
	sum := sha256.Sum256(pub)
	return hex.EncodeToString(sum[:])
}

// GenerateIdentityKey creates a new Ed25519 identity using crypto/ed25519 and crypto/rand.
func GenerateIdentityKey(label string) (*IdentityKey, error) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return nil, fmt.Errorf("vade: generate ed25519 key: %w", err)
	}
	return &IdentityKey{
		Schema:     identitySchema,
		KeyID:      ComputeIdentityKeyID(pub),
		PublicKey:  hex.EncodeToString(pub),
		PrivateKey: hex.EncodeToString(priv),
		CreatedAt:  time.Now().UTC().Format(time.RFC3339Nano),
		Label:      strings.TrimSpace(label),
	}, nil
}

// SaveIdentityKey writes the identity to path with 0600 permissions.
func SaveIdentityKey(path string, key *IdentityKey) error {
	if key == nil {
		return errors.New("vade: nil identity key")
	}
	if strings.TrimSpace(path) == "" {
		return errors.New("vade: identity key path is empty")
	}
	if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
		return fmt.Errorf("vade: mkdir identity dir: %w", err)
	}
	raw, err := json.MarshalIndent(key, "", "  ")
	if err != nil {
		return fmt.Errorf("vade: marshal identity key: %w", err)
	}
	if err := os.WriteFile(path, append(raw, '\n'), 0o600); err != nil {
		return fmt.Errorf("vade: write identity key: %w", err)
	}
	return nil
}

// LoadIdentityKey loads an Ed25519 identity from path and checks key material.
func LoadIdentityKey(path string) (*IdentityKey, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("vade: read identity key %q: %w", path, err)
	}
	var key IdentityKey
	if err := json.Unmarshal(raw, &key); err != nil {
		return nil, fmt.Errorf("vade: parse identity key %q: %w", path, err)
	}
	if err := key.Validate(); err != nil {
		return nil, err
	}
	return &key, nil
}

// LoadIdentityIfPresent loads $NOETHER_HOME/identity/ed25519.json when it exists.
func LoadIdentityIfPresent(home string) (*IdentityKey, error) {
	path := IdentityKeyPath(home)
	if _, err := os.Stat(path); err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, err
	}
	return LoadIdentityKey(path)
}

// EnsureIdentityKey loads the home identity or generates and stores a new one.
func EnsureIdentityKey(home, label string) (*IdentityKey, error) {
	if key, err := LoadIdentityIfPresent(home); err != nil {
		return nil, err
	} else if key != nil {
		return key, nil
	}
	key, err := GenerateIdentityKey(label)
	if err != nil {
		return nil, err
	}
	if err := SaveIdentityKey(IdentityKeyPath(home), key); err != nil {
		return nil, err
	}
	return key, nil
}

// Validate checks schema, hex lengths, and that KeyID matches the public key.
func (k *IdentityKey) Validate() error {
	if k == nil {
		return errors.New("vade: nil identity key")
	}
	if k.Schema != "" && k.Schema != identitySchema {
		return fmt.Errorf("vade: unexpected identity schema %q", k.Schema)
	}
	pub, err := decodeFixedHex(k.PublicKey, identityPublicKeyBytes)
	if err != nil {
		return fmt.Errorf("vade: identity public_key: %w", err)
	}
	wantID := ComputeIdentityKeyID(ed25519.PublicKey(pub))
	if k.KeyID != "" && k.KeyID != wantID {
		return fmt.Errorf("vade: identity key_id mismatch: got %s want %s", k.KeyID, wantID)
	}
	if strings.TrimSpace(k.PrivateKey) != "" {
		priv, err := decodeFixedHex(k.PrivateKey, identityPrivateKeyBytes)
		if err != nil {
			return fmt.Errorf("vade: identity private_key: %w", err)
		}
		derived := ed25519.PrivateKey(priv).Public().(ed25519.PublicKey)
		if hex.EncodeToString(derived) != hex.EncodeToString(pub) {
			return errors.New("vade: identity private_key does not match public_key")
		}
	}
	return nil
}

func (k *IdentityKey) publicKey() (ed25519.PublicKey, error) {
	if err := k.Validate(); err != nil {
		return nil, err
	}
	pub, err := decodeFixedHex(k.PublicKey, identityPublicKeyBytes)
	if err != nil {
		return nil, err
	}
	return ed25519.PublicKey(pub), nil
}

func (k *IdentityKey) privateKey() (ed25519.PrivateKey, error) {
	if k == nil {
		return nil, errors.New("vade: nil identity key")
	}
	if strings.TrimSpace(k.PrivateKey) == "" {
		return nil, errors.New("vade: identity private_key is missing")
	}
	priv, err := decodeFixedHex(k.PrivateKey, identityPrivateKeyBytes)
	if err != nil {
		return nil, fmt.Errorf("vade: identity private_key: %w", err)
	}
	return ed25519.PrivateKey(priv), nil
}

// PublicOnly returns a copy of the identity with the private key stripped.
func (k *IdentityKey) PublicOnly() *IdentityKey {
	if k == nil {
		return nil
	}
	cp := *k
	cp.PrivateKey = ""
	return &cp
}

// SignBytes signs msg with the identity private key.
func (k *IdentityKey) SignBytes(msg []byte) (string, error) {
	priv, err := k.privateKey()
	if err != nil {
		return "", err
	}
	sig := ed25519.Sign(priv, msg)
	return hex.EncodeToString(sig), nil
}

// VerifyBytes checks an Ed25519 signature over msg using the identity public key.
func (k *IdentityKey) VerifyBytes(msg []byte, sigHex string) error {
	pub, err := k.publicKey()
	if err != nil {
		return err
	}
	return VerifyEd25519Hex(pub, msg, sigHex)
}

// VerifyEd25519Hex verifies a hex-encoded Ed25519 signature.
func VerifyEd25519Hex(pub ed25519.PublicKey, msg []byte, sigHex string) error {
	if len(pub) != identityPublicKeyBytes {
		return fmt.Errorf("vade: ed25519 public key length %d, want %d", len(pub), identityPublicKeyBytes)
	}
	sig, err := decodeFixedHex(sigHex, identitySignatureBytes)
	if err != nil {
		return fmt.Errorf("vade: ed25519 signature: %w", err)
	}
	if !ed25519.Verify(pub, msg, sig) {
		return errors.New("vade: ed25519 signature verification failed")
	}
	return nil
}

// CanonicalAttestationPayload builds the length-prefixed bytes that are signed.
func CanonicalAttestationPayload(a SignedAttestation) string {
	return fmt.Sprintf(
		"v1|schema:%d:%s|kind:%d:%s|subject:%d:%s|approver:%d:%s|verifier:%d:%s|worker:%d:%s|payload:%d:%s|key:%d:%s|pub:%d:%s|at:%d:%s",
		len(a.Schema), a.Schema,
		len(a.Kind), a.Kind,
		len(a.SubjectHash), a.SubjectHash,
		len(a.Approver), a.Approver,
		len(a.VerifierID), a.VerifierID,
		len(a.WorkerID), a.WorkerID,
		len(a.Payload), a.Payload,
		len(a.KeyID), a.KeyID,
		len(a.PublicKey), a.PublicKey,
		len(a.SignedAt), a.SignedAt,
	)
}

// SignAttestation fills KeyID/PublicKey/Signature for a prepared attestation.
func SignAttestation(key *IdentityKey, att SignedAttestation) (*SignedAttestation, error) {
	if key == nil {
		return nil, errors.New("vade: nil identity key")
	}
	if err := key.Validate(); err != nil {
		return nil, err
	}
	if strings.TrimSpace(att.Kind) == "" {
		return nil, errors.New("vade: attestation kind is empty")
	}
	if strings.TrimSpace(att.Payload) == "" {
		return nil, errors.New("vade: attestation payload is empty")
	}
	if att.Schema == "" {
		att.Schema = attestationSchema
	}
	if att.SignedAt == "" {
		att.SignedAt = time.Now().UTC().Format(time.RFC3339Nano)
	}
	if att.KeyID == "" {
		att.KeyID = key.KeyID
	}
	if att.PublicKey == "" {
		att.PublicKey = key.PublicKey
	}
	if att.KeyID != key.KeyID {
		return nil, errors.New("vade: attestation key_id does not match signer")
	}
	if att.PublicKey != key.PublicKey {
		return nil, errors.New("vade: attestation public_key does not match signer")
	}
	sig, err := key.SignBytes([]byte(CanonicalAttestationPayload(att)))
	if err != nil {
		return nil, err
	}
	att.Signature = sig
	return &att, nil
}

// VerifyAttestation checks schema, key-id binding, and the Ed25519 signature.
func VerifyAttestation(att SignedAttestation) error {
	if att.Schema != "" && att.Schema != attestationSchema {
		return fmt.Errorf("vade: unexpected attestation schema %q", att.Schema)
	}
	if strings.TrimSpace(att.Kind) == "" {
		return errors.New("vade: attestation kind is empty")
	}
	if strings.TrimSpace(att.Signature) == "" {
		return errors.New("vade: attestation signature is empty")
	}
	pub, err := decodeFixedHex(att.PublicKey, identityPublicKeyBytes)
	if err != nil {
		return fmt.Errorf("vade: attestation public_key: %w", err)
	}
	wantID := ComputeIdentityKeyID(ed25519.PublicKey(pub))
	if att.KeyID != wantID {
		return fmt.Errorf("vade: attestation key_id mismatch: got %s want %s", att.KeyID, wantID)
	}
	return VerifyEd25519Hex(ed25519.PublicKey(pub), []byte(CanonicalAttestationPayload(att)), att.Signature)
}

// SignHumanGatePromotion attests that approver authorized a verifier-passed promotion.
func SignHumanGatePromotion(key *IdentityKey, approver, verifierID, subjectHash, payload string) (*SignedAttestation, error) {
	approver = strings.TrimSpace(approver)
	if approver == "" {
		return nil, errors.New("vade: human-gate approver is empty")
	}
	if strings.TrimSpace(subjectHash) == "" {
		return nil, errors.New("vade: human-gate subject_hash is empty")
	}
	if strings.TrimSpace(payload) == "" {
		payload = subjectHash
	}
	return SignAttestation(key, SignedAttestation{
		Kind:        AttestKindHumanGate,
		SubjectHash: subjectHash,
		Approver:    approver,
		VerifierID:  strings.TrimSpace(verifierID),
		Payload:     payload,
	})
}

// SignAuditBundleAttestation attests who produced/exported an audit bundle and which verifier sealed it.
func SignAuditBundleAttestation(key *IdentityKey, verifierID, bundleSHA256, payload string) (*SignedAttestation, error) {
	if strings.TrimSpace(bundleSHA256) == "" {
		return nil, errors.New("vade: audit bundle sha256 is empty")
	}
	if strings.TrimSpace(payload) == "" {
		payload = bundleSHA256
	}
	return SignAttestation(key, SignedAttestation{
		Kind:        AttestKindAuditBundle,
		SubjectHash: bundleSHA256,
		VerifierID:  strings.TrimSpace(verifierID),
		Payload:     payload,
	})
}

// SignWorkerResultAttestation attests a worker-produced verification artifact.
func SignWorkerResultAttestation(key *IdentityKey, workerID, jobID, artifactHash, payload string) (*SignedAttestation, error) {
	workerID = strings.TrimSpace(workerID)
	if workerID == "" {
		return nil, errors.New("vade: worker_id is empty")
	}
	if strings.TrimSpace(artifactHash) == "" {
		return nil, errors.New("vade: artifact_hash is empty")
	}
	if strings.TrimSpace(payload) == "" {
		payload = jobID + "|" + artifactHash
	}
	return SignAttestation(key, SignedAttestation{
		Kind:        AttestKindWorkerResult,
		SubjectHash: artifactHash,
		WorkerID:    workerID,
		Payload:     payload,
	})
}

func decodeFixedHex(s string, want int) ([]byte, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, errors.New("empty hex")
	}
	raw, err := hex.DecodeString(s)
	if err != nil {
		return nil, err
	}
	if len(raw) != want {
		return nil, fmt.Errorf("decoded length %d, want %d", len(raw), want)
	}
	return raw, nil
}
