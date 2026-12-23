// Package registry is Noether's local, signed, content-addressed Proof-Carrying Package Registry.
//
// Layout of a registry directory:
//
//	index.json                  signed index entries (name, version, digest, status, key id, signature)
//	blobs/<sha256>.pkg.json     the package bytes; the file name IS the SHA-256 of the file content
//
// Trust model (everything is verified offline, nothing is trusted from disk):
//
//   - Admission gate (Publish AND Install): the package must pass pkgcert.Verify (schema, source
//     SHA-256, embedded certificate re-checked by internal/kernel, status agreement); its overall
//     status must not be REFUTED or UNKNOWN; and, when an external verifier is configured or
//     discovered, the standalone minimal-TCB binary bin/noether-verify must independently accept the
//     embedded certificate (--cert). RequireExternalVerifier makes a missing verifier fail closed.
//   - Integrity: Install re-hashes the blob and compares it with the signed digest.
//   - Authenticity: every index entry carries an Ed25519 signature (Go stdlib crypto/ed25519) over
//     name, version, blob digest, status and source SHA-256. The caller supplies the public key; the
//     registry never trusts a key stored next to the data.
//
// Anti-rollback / anti-deletion / revocation (see antirollback.go): index.json is a v2 index with a
// monotonic sequence number and an Ed25519-signed head that covers the exact entry and tombstone sets;
// readers keep a locally pinned high-water mark (default: a sibling file of the registry directory) and
// reject an older signed index (ErrRollback), a same-sequence fork (ErrRollback), an entry deleted from
// index.json or a deleted blob (ErrDeleted), and a head that does not match the entries
// (ErrIndexTampered). A legitimate removal is a signed tombstone (Remove). Keys can be revoked locally.
//
// HONEST SCOPE: this is a single-machine, single-writer registry (in-process mutex, atomic renames,
// no cross-process locking, no network protocol, no key rotation). The pin file is the local trust
// root: its first creation is trust-on-first-use, and anyone who can edit it can lower it. Legacy v1
// indexes have no head, so deletion from a v1 index is undetectable until the first v2 write. A
// signature proves who published the bytes; the epistemic status (PROVED, CHECKED, ...) comes only from
// the re-verified embedded certificate.
package registry

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

// IndexSchema identifies the index.json format.
const IndexSchema = "noether.registry/v1"

// Sentinel errors (use errors.Is).
var (
	ErrNotFound       = errors.New("registry: package not found")
	ErrBadSignature   = errors.New("registry: Ed25519 signature verification failed")
	ErrDigestMismatch = errors.New("registry: blob SHA-256 does not match the signed digest")
	ErrAdmission      = errors.New("registry: admission gate rejected the package")
	ErrBadKey         = errors.New("registry: invalid Ed25519 key")
	ErrConflict       = errors.New("registry: version already published with different content")
	ErrBadName        = errors.New("registry: invalid package name or version")
)

var (
	nameRe   = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$`)
	digestRe = regexp.MustCompile(`^[0-9a-f]{64}$`)
)

const verifierTimeout = 60 * time.Second

// Entry is one signed index record.
type Entry struct {
	Name         string        `json:"name"`
	Version      string        `json:"version"`
	Digest       string        `json:"digest"` // SHA-256 (hex) of the blob file bytes
	Status       kernel.Status `json:"status"` // overall epistemic status at publish time
	SourceSHA256 string        `json:"source_sha256"`
	KeyID        string        `json:"key_id"`    // first 16 hex chars of SHA-256(public key); a hint only
	Signature    string        `json:"signature"` // hex Ed25519 signature over signingPayload
}

type index struct {
	Schema     string      `json:"schema"`
	Entries    []Entry     `json:"entries"`
	Tombstones []Tombstone `json:"tombstones,omitempty"`
	Head       *Head       `json:"head,omitempty"`
}

// Registry is a handle to a registry directory.
type Registry struct {
	dir             string
	mu              sync.Mutex
	verifierBin     string
	requireExternal bool
	noDiscovery     bool
	pinPath         string
	noPin           bool
	revoked         map[string]bool
}

// Option configures Open.
type Option func(*Registry)

// WithVerifier makes the standalone bin/noether-verify binary at path a mandatory admission gate.
func WithVerifier(path string) Option { return func(r *Registry) { r.verifierBin = path } }

// RequireExternalVerifier makes Publish/Install fail closed when no external verifier is available.
func RequireExternalVerifier() Option { return func(r *Registry) { r.requireExternal = true } }

// WithoutVerifierDiscovery disables auto-discovery of noether-verify (NOETHER_VERIFY_BIN env var,
// then bin/noether-verify in the working directory or its parents).
func WithoutVerifierDiscovery() Option { return func(r *Registry) { r.noDiscovery = true } }

// GenerateKeypair creates a fresh Ed25519 keypair using crypto/rand.
func GenerateKeypair() (ed25519.PublicKey, ed25519.PrivateKey, error) {
	return ed25519.GenerateKey(rand.Reader)
}

// KeyID returns a short, non-secret identifier for a public key.
func KeyID(pub ed25519.PublicKey) string {
	s := sha256.Sum256(pub)
	return hex.EncodeToString(s[:])[:16]
}

// Open opens (creating if needed) the registry rooted at dir.
func Open(dir string, opts ...Option) (*Registry, error) {
	if dir == "" {
		return nil, fmt.Errorf("registry: empty directory")
	}
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	if err := os.MkdirAll(filepath.Join(abs, "blobs"), 0o755); err != nil {
		return nil, fmt.Errorf("registry: %w", err)
	}
	r := &Registry{dir: abs, pinPath: defaultPinPath(abs)}
	for _, o := range opts {
		o(r)
	}
	if r.verifierBin == "" && !r.noDiscovery {
		r.verifierBin = discoverVerifier()
	}
	return r, nil
}

// Dir returns the absolute registry directory.
func (r *Registry) Dir() string { return r.dir }

// Verifier returns the external verifier binary in use ("" if none).
func (r *Registry) Verifier() string { return r.verifierBin }

func discoverVerifier() string {
	if p := os.Getenv("NOETHER_VERIFY_BIN"); p != "" {
		return p
	}
	wd, err := os.Getwd()
	if err != nil {
		return ""
	}
	for i := 0; i < 6; i++ {
		p := filepath.Join(wd, "bin", "noether-verify")
		if st, err := os.Stat(p); err == nil && !st.IsDir() {
			return p
		}
		parent := filepath.Dir(wd)
		if parent == wd {
			break
		}
		wd = parent
	}
	return ""
}

func (r *Registry) blobPath(digest string) string {
	return filepath.Join(r.dir, "blobs", digest+".pkg.json")
}
func (r *Registry) indexPath() string { return filepath.Join(r.dir, "index.json") }

func sha(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

// signingPayload is the exact byte string covered by the Ed25519 signature.
func signingPayload(e Entry) []byte {
	return []byte(strings.Join([]string{IndexSchema, e.Name, e.Version, e.Digest, string(e.Status), e.SourceSHA256}, "\n"))
}

func (r *Registry) loadIndex() (*index, error) {
	b, err := os.ReadFile(r.indexPath())
	if errors.Is(err, os.ErrNotExist) {
		return &index{Schema: IndexSchema}, nil
	}
	if err != nil {
		return nil, fmt.Errorf("registry: %w", err)
	}
	var ix index
	if err := json.Unmarshal(b, &ix); err != nil {
		return nil, fmt.Errorf("registry: corrupt index.json: %w", err)
	}
	if ix.Schema != IndexSchema && ix.Schema != IndexSchemaV2 {
		return nil, fmt.Errorf("registry: unsupported index schema %q", ix.Schema)
	}
	return &ix, nil
}

func writeAtomic(path string, data []byte) error {
	tmp, err := os.CreateTemp(filepath.Dir(path), ".tmp-*")
	if err != nil {
		return err
	}
	name := tmp.Name()
	if _, err := tmp.Write(data); err != nil {
		tmp.Close()
		os.Remove(name)
		return err
	}
	if err := tmp.Close(); err != nil {
		os.Remove(name)
		return err
	}
	if err := os.Chmod(name, 0o644); err != nil {
		os.Remove(name)
		return err
	}
	return os.Rename(name, path)
}

// admit is the mandatory admission gate shared by Publish, Install and VerifyAll.
func (r *Registry) admit(pkg *pkgcert.Package) error {
	if pkg == nil {
		return fmt.Errorf("%w: nil package", ErrAdmission)
	}
	if err := pkgcert.Verify(pkg); err != nil {
		return fmt.Errorf("%w: %v", ErrAdmission, err)
	}
	switch pkg.OverallStatus {
	case kernel.StatusRefuted, kernel.StatusUnknown:
		return fmt.Errorf("%w: status %s is not publishable", ErrAdmission, pkg.OverallStatus)
	case kernel.StatusProved, kernel.StatusCertified, kernel.StatusBounded, kernel.StatusChecked:
	default:
		return fmt.Errorf("%w: unrecognised status %q", ErrAdmission, pkg.OverallStatus)
	}
	return r.externalVerify(pkg)
}

func (r *Registry) externalVerify(pkg *pkgcert.Package) error {
	if r.verifierBin == "" {
		if r.requireExternal {
			return fmt.Errorf("%w: external verifier required but none configured", ErrAdmission)
		}
		return nil
	}
	certJSON, err := json.Marshal(pkg.Cert)
	if err != nil {
		return fmt.Errorf("%w: marshal cert: %v", ErrAdmission, err)
	}
	dir, err := os.MkdirTemp("", "noether-registry-verify-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	certPath := filepath.Join(dir, "cert.json")
	if err := os.WriteFile(certPath, certJSON, 0o600); err != nil {
		return err
	}
	ctx, cancel := context.WithTimeout(context.Background(), verifierTimeout)
	defer cancel()
	var so, se bytes.Buffer
	cmd := exec.CommandContext(ctx, r.verifierBin, "--cert", certPath, "--json")
	cmd.Stdout, cmd.Stderr = &so, &se
	runErr := cmd.Run()
	var rep struct {
		Valid  bool   `json:"valid"`
		Status string `json:"status"`
		Error  string `json:"error"`
	}
	if jerr := json.Unmarshal(so.Bytes(), &rep); jerr != nil {
		return fmt.Errorf("%w: noether-verify gave unparseable output (run error: %v): %q", ErrAdmission, runErr, strings.TrimSpace(se.String()))
	}
	if runErr != nil || !rep.Valid {
		return fmt.Errorf("%w: noether-verify rejected the certificate: %s", ErrAdmission, rep.Error)
	}
	if rep.Status != "" && rep.Status != string(pkg.OverallStatus) {
		return fmt.Errorf("%w: noether-verify status %s disagrees with package status %s", ErrAdmission, rep.Status, pkg.OverallStatus)
	}
	return nil
}

func validName(name, version string) error {
	if !nameRe.MatchString(name) {
		return fmt.Errorf("%w: name %q", ErrBadName, name)
	}
	if !nameRe.MatchString(version) {
		return fmt.Errorf("%w: version %q", ErrBadName, version)
	}
	return nil
}

// Publish admits pkg (pkgcert.Verify + status gate + external noether-verify), stores it
// content-addressed and signs the index entry with privKey. The version is assigned
// automatically as 1.0.N (N = number of versions of that name + 1). Nothing is written to disk
// unless admission succeeds.
func (r *Registry) Publish(pkg *pkgcert.Package, privKey ed25519.PrivateKey) (Entry, error) {
	return r.publish(pkg, "", privKey)
}

// PublishVersion is Publish with an explicit version. Versions are immutable: re-publishing
// identical content is idempotent, different content under the same version is ErrConflict.
func (r *Registry) PublishVersion(pkg *pkgcert.Package, version string, privKey ed25519.PrivateKey) (Entry, error) {
	if version == "" {
		return Entry{}, fmt.Errorf("%w: empty version", ErrBadName)
	}
	return r.publish(pkg, version, privKey)
}

func (r *Registry) publish(pkg *pkgcert.Package, version string, priv ed25519.PrivateKey) (Entry, error) {
	if len(priv) != ed25519.PrivateKeySize {
		return Entry{}, fmt.Errorf("%w: private key must be %d bytes", ErrBadKey, ed25519.PrivateKeySize)
	}
	if err := r.admit(pkg); err != nil {
		return Entry{}, err
	}
	blob, err := json.MarshalIndent(pkg, "", "  ")
	if err != nil {
		return Entry{}, err
	}
	blob = append(blob, '\n')
	digest := sha(blob)

	pub := priv.Public().(ed25519.PublicKey)
	r.mu.Lock()
	defer r.mu.Unlock()
	ix, err := r.authIndexLocked(pub) // revocation, signed head, rollback and deletion checks
	if err != nil {
		return Entry{}, err
	}
	if version == "" {
		n := 0
		for _, e := range ix.Entries {
			if e.Name == pkg.Name {
				n++
			}
		}
		version = "1.0." + strconv.Itoa(n+1)
	}
	if err := validName(pkg.Name, version); err != nil {
		return Entry{}, err
	}
	for _, e := range ix.Entries {
		if e.Name == pkg.Name && e.Version == version {
			if e.Digest == digest {
				return e, nil
			}
			return Entry{}, fmt.Errorf("%w: %s@%s", ErrConflict, pkg.Name, version)
		}
	}
	e := Entry{Name: pkg.Name, Version: version, Digest: digest, Status: pkg.OverallStatus, SourceSHA256: pkg.SourceSHA256, KeyID: KeyID(pub)}
	e.Signature = hex.EncodeToString(ed25519.Sign(priv, signingPayload(e)))
	if err := writeAtomic(r.blobPath(digest), blob); err != nil {
		return Entry{}, fmt.Errorf("registry: write blob: %w", err)
	}
	ix.Entries = append(ix.Entries, e)
	if err := r.commitLocked(ix, priv); err != nil {
		return Entry{}, err
	}
	return e, nil
}

// List returns all index entries sorted by name then version. It reads metadata only; use
// Install or VerifyAll to authenticate.
func (r *Registry) List() ([]Entry, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	ix, err := r.loadIndex()
	if err != nil {
		return nil, err
	}
	out := append([]Entry(nil), ix.Entries...)
	sort.SliceStable(out, func(i, j int) bool {
		if out[i].Name != out[j].Name {
			return out[i].Name < out[j].Name
		}
		return versionLess(out[i].Version, out[j].Version)
	})
	return out, nil
}

func versionLess(a, b string) bool {
	as, bs := strings.Split(a, "."), strings.Split(b, ".")
	for i := 0; i < len(as) && i < len(bs); i++ {
		x, xe := strconv.Atoi(as[i])
		y, ye := strconv.Atoi(bs[i])
		switch {
		case xe == nil && ye == nil && x != y:
			return x < y
		case (xe != nil || ye != nil) && as[i] != bs[i]:
			return as[i] < bs[i]
		}
	}
	return len(as) < len(bs)
}

// authEntries returns the authenticated, sorted entry list (see authIndexLocked).
func (r *Registry) authEntries(pub ed25519.PublicKey) ([]Entry, error) {
	r.mu.Lock()
	defer r.mu.Unlock()
	ix, err := r.authIndexLocked(pub)
	if err != nil {
		return nil, err
	}
	out := append([]Entry(nil), ix.Entries...)
	sort.SliceStable(out, func(i, j int) bool {
		if out[i].Name != out[j].Name {
			return out[i].Name < out[j].Name
		}
		return versionLess(out[i].Version, out[j].Version)
	})
	return out, nil
}

func (r *Registry) find(name, version string, pub ed25519.PublicKey) (Entry, error) {
	entries, err := r.authEntries(pub)
	if err != nil {
		return Entry{}, err
	}
	var best *Entry
	for i := range entries {
		e := entries[i]
		if e.Name != name {
			continue
		}
		if version == "" || version == "latest" {
			best = &entries[i] // entries are sorted; the last match is the highest version
			continue
		}
		if e.Version == version {
			return e, nil
		}
	}
	if best != nil {
		return *best, nil
	}
	return Entry{}, fmt.Errorf("%w: %s@%s", ErrNotFound, name, version)
}

// check authenticates one entry end to end and returns the verified package.
func (r *Registry) check(e Entry, pub ed25519.PublicKey) (*pkgcert.Package, error) {
	if len(pub) != ed25519.PublicKeySize {
		return nil, fmt.Errorf("%w: public key must be %d bytes", ErrBadKey, ed25519.PublicKeySize)
	}
	sig, err := hex.DecodeString(e.Signature)
	if err != nil || !ed25519.Verify(pub, signingPayload(e), sig) {
		return nil, fmt.Errorf("%w: %s@%s", ErrBadSignature, e.Name, e.Version)
	}
	if err := validName(e.Name, e.Version); err != nil {
		return nil, err
	}
	if !digestRe.MatchString(e.Digest) {
		return nil, fmt.Errorf("%w: malformed digest %q", ErrDigestMismatch, e.Digest)
	}
	blob, err := os.ReadFile(r.blobPath(e.Digest))
	if errors.Is(err, os.ErrNotExist) {
		return nil, fmt.Errorf("%w: blob for %s@%s", ErrDeleted, e.Name, e.Version)
	}
	if err != nil {
		return nil, fmt.Errorf("registry: read blob for %s@%s: %w", e.Name, e.Version, err)
	}
	if got := sha(blob); got != e.Digest {
		return nil, fmt.Errorf("%w: %s@%s (got %s, signed %s)", ErrDigestMismatch, e.Name, e.Version, got, e.Digest)
	}
	var pkg pkgcert.Package
	if err := json.Unmarshal(blob, &pkg); err != nil {
		return nil, fmt.Errorf("%w: blob is not a package: %v", ErrAdmission, err)
	}
	if err := r.admit(&pkg); err != nil {
		return nil, err
	}
	if pkg.Name != e.Name || pkg.OverallStatus != e.Status || pkg.SourceSHA256 != e.SourceSHA256 {
		return nil, fmt.Errorf("%w: blob metadata disagrees with signed entry %s@%s", ErrAdmission, e.Name, e.Version)
	}
	return &pkg, nil
}

// Install looks up name@version ("" or "latest" selects the highest version) and returns the
// package only after the Ed25519 signature (with the caller's pubKey), the SHA-256 blob digest,
// pkgcert.Verify, the status gate and the external verifier have all passed.
func (r *Registry) Install(name, version string, pubKey ed25519.PublicKey) (*pkgcert.Package, error) {
	e, err := r.find(name, version, pubKey)
	if err != nil {
		return nil, err
	}
	return r.check(e, pubKey)
}

// InstallTo is Install followed by writing the verified package to destDir/<name>-<version>.pkg.json.
// It returns the written path.
func (r *Registry) InstallTo(name, version string, pubKey ed25519.PublicKey, destDir string) (string, error) {
	e, err := r.find(name, version, pubKey)
	if err != nil {
		return "", err
	}
	pkg, err := r.check(e, pubKey)
	if err != nil {
		return "", err
	}
	if err := os.MkdirAll(destDir, 0o755); err != nil {
		return "", err
	}
	path := filepath.Join(destDir, e.Name+"-"+e.Version+".pkg.json")
	return path, pkgcert.WriteJSON(path, pkg)
}

// Verification is the per-entry result of VerifyAll.
type Verification struct {
	Name    string
	Version string
	Digest  string
	OK      bool
	Err     error
}

// Report is the result of VerifyAll.
type Report struct {
	Entries []Verification
	Seq     uint64   // sequence number of the authenticated index (0: legacy v1 index without a head)
	Orphans []string // blob files not referenced by the index, or whose name is not their SHA-256
}

// VerifyAll authenticates every entry with pubKey (signature, digest, pkgcert.Verify, status and
// external gates) and audits the blobs directory. It returns an error joining every failure.
func (r *Registry) VerifyAll(pubKey ed25519.PublicKey) (*Report, error) {
	entries, err := r.authEntries(pubKey)
	if err != nil {
		return nil, err
	}
	rep := &Report{}
	if st, perr := r.loadPin(); perr == nil {
		rep.Seq = st.Seq
	}
	var errs []error
	referenced := map[string]bool{}
	for _, e := range entries {
		referenced[e.Digest] = true
		_, cerr := r.check(e, pubKey)
		rep.Entries = append(rep.Entries, Verification{Name: e.Name, Version: e.Version, Digest: e.Digest, OK: cerr == nil, Err: cerr})
		if cerr != nil {
			errs = append(errs, cerr)
		}
	}
	files, err := os.ReadDir(filepath.Join(r.dir, "blobs"))
	if err != nil {
		return rep, fmt.Errorf("registry: %w", err)
	}
	for _, f := range files {
		n := f.Name()
		if strings.HasPrefix(n, ".tmp-") {
			continue
		}
		digest := strings.TrimSuffix(n, ".pkg.json")
		b, rerr := os.ReadFile(filepath.Join(r.dir, "blobs", n))
		if !strings.HasSuffix(n, ".pkg.json") || rerr != nil || sha(b) != digest || !referenced[digest] {
			rep.Orphans = append(rep.Orphans, n)
		}
	}
	sort.Strings(rep.Orphans)
	return rep, errors.Join(errs...)
}
