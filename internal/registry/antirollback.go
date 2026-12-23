package registry

// Anti-rollback, anti-deletion and key-revocation layer.
//
// Threat: an attacker who can write the registry directory (but holds no signing key and cannot write
// the separate local pin file) replays an OLDER, individually valid, signed index, or silently deletes
// an entry/blob. Per-entry signatures cannot see either of those, so v2 indexes add:
//
//   - a monotonic sequence number, signed together with a digest of the whole entry set and of the
//     tombstone set in an Ed25519 "head" record (the head covers membership, so removing an entry
//     from index.json while keeping the head breaks the head's entries_digest);
//   - a locally pinned high-water mark (pin file, by default a SIBLING of the registry directory so
//     restoring the directory from a backup does not also restore the pin). Every authenticated read
//     or write verifies seq >= pinned seq, that an index at the same seq has the same head, and that
//     every pinned entry is still present with the same digest or is covered by a signed tombstone;
//   - explicit, signed removal (Remove) so a legitimate yank is a tombstone, never a silent delete;
//   - optional, local key revocation (Revoke / WithRevokedKeys): a revoked key can neither publish
//     nor be used to authenticate reads. Revocation lives in the pin file, outside the registry
//     directory, so it cannot be rolled back with the index.
//
// Residual trust: the pin file is the local trust root (like known_hosts). Whoever can write it can
// lower it; the first authenticated read of a registry is trust-on-first-use; legacy v1 indexes carry no
// head, so deletion from a legacy index is undetectable until its first v2 write (after which a v1
// replay is a detected downgrade).

import (
	"crypto/ed25519"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

// IndexSchemaV2 is the index.json format carrying a signed head.
const IndexSchemaV2 = "noether.registry/v2"

const (
	headDomain  = "noether.registry.head/v2"
	pinSchema   = "noether.registry.pin/v1"
	revokeIDLen = 16
)

// More sentinel errors (use errors.Is).
var (
	ErrRollback      = errors.New("registry: index is older than (or forks from) the locally pinned high-water mark")
	ErrDeleted       = errors.New("registry: an entry, blob or index that was previously seen has been deleted")
	ErrIndexTampered = errors.New("registry: index contents do not match the signed head")
	ErrKeyRevoked    = errors.New("registry: signing key is revoked")
)

// Head is the signed summary of an index state.
type Head struct {
	Seq              uint64 `json:"seq"`
	Count            int    `json:"count"`
	EntriesDigest    string `json:"entries_digest"`
	TombstonesDigest string `json:"tombstones_digest"`
	KeyID            string `json:"key_id"`    // hint only
	Signature        string `json:"signature"` // hex Ed25519 over headPayload
}

// Tombstone records a signed, deliberate removal.
type Tombstone struct {
	Name    string `json:"name"`
	Version string `json:"version"`
	Digest  string `json:"digest"`
	Seq     uint64 `json:"seq"`
	Reason  string `json:"reason,omitempty"`
}

type revocation struct {
	KeyID  string `json:"key_id"`
	Reason string `json:"reason,omitempty"`
}

type pinState struct {
	Schema   string            `json:"schema"`
	Seq      uint64            `json:"seq"`
	HeadHash string            `json:"head_hash,omitempty"`
	Entries  map[string]string `json:"entries,omitempty"` // name@version -> blob digest at the high-water mark
	Revoked  []revocation      `json:"revoked,omitempty"`
}

// WithPinFile stores the local high-water mark and revocation list at path.
func WithPinFile(path string) Option { return func(r *Registry) { r.pinPath = path; r.noPin = false } }

// WithoutPin disables the local pin (rollback to an old index is then only detectable within one
// process via the signed head). Intended for tests and throw-away registries.
func WithoutPin() Option { return func(r *Registry) { r.noPin = true } }

// WithRevokedKeys marks key IDs (see KeyID) as revoked for this handle, in addition to the pin file.
func WithRevokedKeys(ids ...string) Option {
	return func(r *Registry) {
		if r.revoked == nil {
			r.revoked = map[string]bool{}
		}
		for _, id := range ids {
			r.revoked[id] = true
		}
	}
}

func defaultPinPath(dir string) string {
	return filepath.Join(filepath.Dir(dir), "."+filepath.Base(dir)+".pin.json")
}

// PinPath returns the pin file in use ("" if the pin is disabled).
func (r *Registry) PinPath() string {
	if r.noPin {
		return ""
	}
	return r.pinPath
}

func (r *Registry) loadPin() (*pinState, error) {
	p := &pinState{Schema: pinSchema}
	if r.noPin {
		return p, nil
	}
	b, err := os.ReadFile(r.pinPath)
	if errors.Is(err, os.ErrNotExist) {
		return p, nil
	}
	if err != nil {
		return nil, fmt.Errorf("registry: pin file: %w", err)
	}
	if err := json.Unmarshal(b, p); err != nil || p.Schema != pinSchema {
		return nil, fmt.Errorf("registry: corrupt pin file %s (refusing to continue unpinned)", r.pinPath)
	}
	return p, nil
}

func (r *Registry) savePin(p *pinState) error {
	if r.noPin {
		return nil
	}
	p.Schema = pinSchema
	b, err := json.MarshalIndent(p, "", "  ")
	if err != nil {
		return err
	}
	return writeAtomic(r.pinPath, append(b, '\n'))
}

func (p *pinState) revoked(id string) bool {
	for _, v := range p.Revoked {
		if v.KeyID == id {
			return true
		}
	}
	return false
}

func (r *Registry) isRevoked(p *pinState, id string) bool { return r.revoked[id] || p.revoked(id) }

// Revoke permanently (until the pin file is edited) distrusts the key with the given KeyID: it can no
// longer publish, and no read authenticated with it is accepted.
func (r *Registry) Revoke(keyID, reason string) error {
	if len(keyID) != revokeIDLen {
		return fmt.Errorf("%w: key id must be %d hex characters", ErrBadKey, revokeIDLen)
	}
	if _, err := hex.DecodeString(keyID); err != nil {
		return fmt.Errorf("%w: key id: %v", ErrBadKey, err)
	}
	if r.noPin {
		return fmt.Errorf("registry: Revoke needs a pin file (registry opened WithoutPin)")
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	p, err := r.loadPin()
	if err != nil {
		return err
	}
	if !p.revoked(keyID) {
		p.Revoked = append(p.Revoked, revocation{KeyID: keyID, Reason: reason})
		sort.Slice(p.Revoked, func(i, j int) bool { return p.Revoked[i].KeyID < p.Revoked[j].KeyID })
	}
	return r.savePin(p)
}

// ResetPin deletes the pin file. It is a deliberate operator action (for example restoring from a
// trusted backup) and it also forgets revocations.
func (r *Registry) ResetPin() error {
	if r.noPin {
		return nil
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if err := os.Remove(r.pinPath); err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	return nil
}

func entryLine(e Entry) string {
	return strings.Join([]string{e.Name, e.Version, e.Digest, string(e.Status), e.SourceSHA256, e.KeyID, e.Signature}, "|")
}

func entriesDigest(es []Entry) string {
	lines := make([]string, len(es))
	for i, e := range es {
		lines[i] = entryLine(e)
	}
	sort.Strings(lines)
	return sha([]byte(strings.Join(lines, "\n")))
}

func tombstonesDigest(ts []Tombstone) string {
	lines := make([]string, len(ts))
	for i, t := range ts {
		lines[i] = strings.Join([]string{t.Name, t.Version, t.Digest, strconv.FormatUint(t.Seq, 10), t.Reason}, "|")
	}
	sort.Strings(lines)
	return sha([]byte(strings.Join(lines, "\n")))
}

func headPayload(h Head) []byte {
	return []byte(strings.Join([]string{headDomain, strconv.FormatUint(h.Seq, 10), strconv.Itoa(h.Count), h.EntriesDigest, h.TombstonesDigest, h.KeyID}, "\n"))
}

func headHash(h Head) string { return sha(append(headPayload(h), []byte("\n"+h.Signature)...)) }

func entryKey(name, version string) string { return name + "@" + version }

// loadIndexFile is loadIndex that also reports whether index.json exists.
func (r *Registry) loadIndexFile() (*index, bool, error) {
	if _, err := os.Stat(r.indexPath()); errors.Is(err, os.ErrNotExist) {
		return &index{Schema: IndexSchemaV2}, false, nil
	}
	ix, err := r.loadIndex()
	return ix, true, err
}

// authIndexLocked loads the index and authenticates it with pub: key not revoked, head signature,
// head covers exactly the entries and tombstones present, and no rollback/deletion relative to the
// local pin. On success the pin is advanced. The caller holds r.mu.
func (r *Registry) authIndexLocked(pub ed25519.PublicKey) (*index, error) {
	if len(pub) != ed25519.PublicKeySize {
		return nil, fmt.Errorf("%w: public key must be %d bytes", ErrBadKey, ed25519.PublicKeySize)
	}
	pin, err := r.loadPin()
	if err != nil {
		return nil, err
	}
	if id := KeyID(pub); r.isRevoked(pin, id) {
		return nil, fmt.Errorf("%w: %s", ErrKeyRevoked, id)
	}
	ix, existed, err := r.loadIndexFile()
	if err != nil {
		return nil, err
	}
	if !existed {
		if pin.Seq > 0 {
			return nil, fmt.Errorf("%w: index.json is missing but the pin records sequence %d", ErrDeleted, pin.Seq)
		}
		return ix, nil
	}
	if ix.Head == nil { // legacy v1 index: no head, no sequence
		if pin.Seq > 0 {
			return nil, fmt.Errorf("%w: unsigned legacy index presented but the pin records sequence %d (downgrade)", ErrRollback, pin.Seq)
		}
		if ix.Schema == IndexSchemaV2 {
			return nil, fmt.Errorf("%w: v2 index without a head", ErrIndexTampered)
		}
		return ix, nil
	}
	if ix.Schema != IndexSchemaV2 {
		return nil, fmt.Errorf("%w: head present on a %s index", ErrIndexTampered, ix.Schema)
	}
	h := *ix.Head
	sig, derr := hex.DecodeString(h.Signature)
	if derr != nil || !ed25519.Verify(pub, headPayload(h), sig) {
		return nil, fmt.Errorf("%w: index head", ErrBadSignature)
	}
	if h.Seq == 0 {
		return nil, fmt.Errorf("%w: head sequence must be >= 1", ErrIndexTampered)
	}
	if entriesDigest(ix.Entries) != h.EntriesDigest || len(ix.Entries) != h.Count || tombstonesDigest(ix.Tombstones) != h.TombstonesDigest {
		for _, e := range ix.Entries { // a forged entry is reported as such first
			s, e2 := hex.DecodeString(e.Signature)
			if e2 != nil || !ed25519.Verify(pub, signingPayload(e), s) {
				return nil, fmt.Errorf("%w: %s@%s", ErrBadSignature, e.Name, e.Version)
			}
		}
		if len(ix.Entries) < h.Count {
			return nil, fmt.Errorf("%w: index has %d entries but the signed head covers %d", ErrDeleted, len(ix.Entries), h.Count)
		}
		return nil, fmt.Errorf("%w: entry set differs from the signed head", ErrIndexTampered)
	}
	if h.Seq < pin.Seq {
		return nil, fmt.Errorf("%w: index sequence %d < pinned %d", ErrRollback, h.Seq, pin.Seq)
	}
	hh := headHash(h)
	if h.Seq == pin.Seq && pin.HeadHash != "" && hh != pin.HeadHash {
		return nil, fmt.Errorf("%w: a different index claims the pinned sequence %d", ErrRollback, h.Seq)
	}
	cur := map[string]string{}
	for _, e := range ix.Entries {
		cur[entryKey(e.Name, e.Version)] = e.Digest
	}
	tomb := map[string]string{}
	for _, t := range ix.Tombstones {
		tomb[entryKey(t.Name, t.Version)] = t.Digest
	}
	var missing []string
	for k, d := range pin.Entries {
		if got, ok := cur[k]; ok {
			if got != d {
				return nil, fmt.Errorf("%w: %s was rewritten (pinned digest %.12s, now %.12s)", ErrIndexTampered, k, d, got)
			}
			continue
		}
		if td, ok := tomb[k]; ok && td == d {
			continue
		}
		missing = append(missing, k)
	}
	if len(missing) > 0 {
		sort.Strings(missing)
		return nil, fmt.Errorf("%w: pinned entries vanished without a signed tombstone: %s", ErrDeleted, strings.Join(missing, ", "))
	}
	if h.Seq > pin.Seq || pin.HeadHash == "" {
		pin.Seq, pin.HeadHash, pin.Entries = h.Seq, hh, cur
		if err := r.savePin(pin); err != nil {
			return nil, fmt.Errorf("registry: cannot persist pin: %w", err)
		}
	}
	return ix, nil
}

// commitLocked signs a new head over ix (seq = previous+1), writes index.json atomically and then
// advances the pin. The caller holds r.mu and has already authenticated the previous state.
func (r *Registry) commitLocked(ix *index, priv ed25519.PrivateKey) error {
	var prev uint64
	if ix.Head != nil {
		prev = ix.Head.Seq
	}
	pin, err := r.loadPin()
	if err != nil {
		return err
	}
	if pin.Seq > prev {
		prev = pin.Seq
	}
	pub := priv.Public().(ed25519.PublicKey)
	h := Head{Seq: prev + 1, Count: len(ix.Entries), EntriesDigest: entriesDigest(ix.Entries), TombstonesDigest: tombstonesDigest(ix.Tombstones), KeyID: KeyID(pub)}
	h.Signature = hex.EncodeToString(ed25519.Sign(priv, headPayload(h)))
	ix.Schema, ix.Head = IndexSchemaV2, &h
	out, err := json.MarshalIndent(ix, "", "  ")
	if err != nil {
		return err
	}
	if err := writeAtomic(r.indexPath(), append(out, '\n')); err != nil {
		return fmt.Errorf("registry: write index: %w", err)
	}
	cur := map[string]string{}
	for _, e := range ix.Entries {
		cur[entryKey(e.Name, e.Version)] = e.Digest
	}
	pin.Seq, pin.HeadHash, pin.Entries = h.Seq, headHash(h), cur
	if err := r.savePin(pin); err != nil {
		return fmt.Errorf("registry: index written at sequence %d but the pin could not be updated: %w", h.Seq, err)
	}
	return nil
}

// Remove deliberately withdraws name@version: the entry moves to a signed tombstone under a new
// sequence number, so every verifier that pinned it sees a legitimate removal rather than a deletion.
// The blob stays on disk and is reported as an orphan by VerifyAll.
func (r *Registry) Remove(name, version, reason string, priv ed25519.PrivateKey) error {
	if len(priv) != ed25519.PrivateKeySize {
		return fmt.Errorf("%w: private key must be %d bytes", ErrBadKey, ed25519.PrivateKeySize)
	}
	pub := priv.Public().(ed25519.PublicKey)
	r.mu.Lock()
	defer r.mu.Unlock()
	ix, err := r.authIndexLocked(pub)
	if err != nil {
		return err
	}
	idx := -1
	for i, e := range ix.Entries {
		if e.Name == name && e.Version == version {
			idx = i
		}
	}
	if idx < 0 {
		return fmt.Errorf("%w: %s@%s", ErrNotFound, name, version)
	}
	e := ix.Entries[idx]
	var seq uint64
	if ix.Head != nil {
		seq = ix.Head.Seq + 1
	} else {
		seq = 1
	}
	ix.Entries = append(append([]Entry(nil), ix.Entries[:idx]...), ix.Entries[idx+1:]...)
	ix.Tombstones = append(ix.Tombstones, Tombstone{Name: e.Name, Version: e.Version, Digest: e.Digest, Seq: seq, Reason: reason})
	return r.commitLocked(ix, priv)
}
