package vade

import (
	"archive/tar"
	"bufio"
	"bytes"
	"compress/gzip"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	abBundleSchema   = "noether.audit-bundle/v1"
	abReportSchema   = "noether.lib-audit/v1"
	abMaxFileBytes   = 16 * 1024 * 1024 // 16 MiB per extracted file
	abMaxBundleBytes = 64 * 1024 * 1024 // 64 MiB total extracted bundle
)

// AuditBundleManifest is the content-addressed manifest embedded at
// bundle-manifest.json inside every portable audit bundle.
type AuditBundleManifest struct {
	Schema                string            `json:"schema"`
	GeneratedAt           string            `json:"generated_at"`
	ActiveLibraryHash     string            `json:"active_library_hash"`
	SubstrateManifestHash string            `json:"substrate_manifest_hash"`
	LeanToolchain         string            `json:"lean_toolchain"`
	ModuleCount           int               `json:"module_count"`
	FileHashes            map[string]string `json:"file_hashes"`
	HasCoverageLedger     bool              `json:"has_coverage_ledger"`
	OpenConjectureHonesty bool              `json:"open_conjecture_honesty"`
	BundleSHA256          string            `json:"bundle_sha256"`
	VerifierID            string            `json:"verifier_id,omitempty"`
	SignerKeyID           string            `json:"signer_key_id,omitempty"`
	SignerPub             string            `json:"signer_pub,omitempty"`
	Signature             string            `json:"signature,omitempty"`
}

// AuditExportOptions configures ExportAuditBundle.
type AuditExportOptions struct {
	Home       string `json:"home,omitempty"`
	OutPath    string `json:"out_path"`
	LakeDir    string `json:"lake_dir,omitempty"`
	VerifierID string `json:"verifier_id,omitempty"`
}

// AuditExportResult reports the exported portable audit bundle metadata.
type AuditExportResult struct {
	OutPath   string              `json:"out_path"`
	Format    string              `json:"format"` // "tar.gz" | "dir"
	Manifest  AuditBundleManifest `json:"manifest"`
	FileCount int                 `json:"file_count"`
}

// AuditVerifyOptions configures zero-trust AuditBundle verification.
type AuditVerifyOptions struct {
	BundlePath string `json:"bundle_path,omitempty"`
	LockPath   string `json:"lock_path,omitempty"`
	LakeDir    string `json:"lake_dir,omitempty"`
	LeanBin    string `json:"lean_bin,omitempty"`
	VerifyLean bool   `json:"verify_lean"`
}

// AuditVerifyReport summarizes independent verification of a portable audit
// bundle or standalone library.lock.json.
type AuditVerifyReport struct {
	Schema                 string   `json:"schema"`
	Verified               bool     `json:"verified"`
	LeanRebuilt            bool     `json:"lean_rebuilt"`
	BundleSHA256           string   `json:"bundle_sha256,omitempty"`
	ActiveLibraryHash      string   `json:"active_library_hash,omitempty"`
	SubstrateManifestHash  string   `json:"substrate_manifest_hash,omitempty"`
	ModulesVerified        []string `json:"modules_verified,omitempty"`
	NonStandardAxioms      int      `json:"non_standard_axioms"`
	LockIntact             bool     `json:"lock_intact"`
	LibraryLedgerIntact    bool     `json:"library_ledger_intact"`
	LibraryLedgerEntries   int      `json:"library_ledger_entries"`
	CoverageLedgerIntact   bool     `json:"coverage_ledger_intact"`
	CoverageLedgerEntries  int      `json:"coverage_ledger_entries"`
	CoverageMathRecomputed bool     `json:"coverage_math_recomputed"`
	ESCombinedPct          float64  `json:"es_combined_pct,omitempty"`
	CollatzCoveredPct      float64  `json:"collatz_covered_pct,omitempty"`
	SieveCoveredPct        float64  `json:"sieve_covered_pct,omitempty"`
	OpenConjectureCount    int      `json:"open_conjecture_count"`
	OpenConjectureHonesty  bool     `json:"open_conjecture_honesty"`
	Errors                 []string `json:"errors,omitempty"`
	ElapsedMs              int64    `json:"elapsed_ms"`
}

func abSHA256Hex(data []byte) string {
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

func abComputeBundleSHA256(m AuditBundleManifest) (string, error) {
	cp := m
	cp.BundleSHA256 = ""
	raw, err := json.Marshal(cp)
	if err != nil {
		return "", err
	}
	return abSHA256Hex(raw), nil
}

func abIsTarGzPath(p string) bool {
	low := strings.ToLower(strings.TrimSpace(p))
	return strings.HasSuffix(low, ".tar.gz") || strings.HasSuffix(low, ".tgz")
}

func abValidateRelPath(name string) (string, error) {
	if name == "" {
		return "", errors.New("vade: empty archive entry path")
	}
	if strings.ContainsRune(name, '\x00') {
		return "", fmt.Errorf("vade: archive entry contains NUL byte: %q", name)
	}
	if strings.HasPrefix(name, "/") || strings.HasPrefix(name, "\\") {
		return "", fmt.Errorf("vade: archive entry must be relative: %q", name)
	}
	clean := filepath.ToSlash(filepath.Clean(filepath.FromSlash(name)))
	if clean == "." || clean == ".." || strings.HasPrefix(clean, "../") || strings.Contains(clean, "/../") {
		return "", fmt.Errorf("vade: archive entry escapes root: %q", name)
	}
	if filepath.IsAbs(clean) {
		return "", fmt.Errorf("vade: archive entry must not be absolute: %q", name)
	}
	return clean, nil
}

// ExportAuditBundle packages a verified active library, its sealed
// library.lock.json, library ledger, optional frontier_coverage.jsonl ledger,
// and all Lean module sources into a deterministic .tar.gz archive or directory.
func ExportAuditBundle(opts AuditExportOptions) (*AuditExportResult, error) {
	outPath := strings.TrimSpace(opts.OutPath)
	if outPath == "" {
		return nil, errors.New("vade: audit export output path is required")
	}
	home := ResolveNoetherHome(opts.Home)
	status, err := VerifyActiveLibrary(home)
	if err != nil || status == nil || !status.Initialized || !status.Intact || !status.LedgerIntact {
		if err == nil {
			err = errors.New("active library is missing or failed integrity verification")
		}
		return nil, fmt.Errorf("vade: refusing to export audit bundle: %w", err)
	}

	lock, err := ExportLibraryReleaseLock(home, "")
	if err != nil {
		return nil, fmt.Errorf("vade: export lock for audit bundle: %w", err)
	}
	lockBytes, err := json.MarshalIndent(lock, "", "  ")
	if err != nil {
		return nil, err
	}
	lockBytes = append(lockBytes, '\n')

	files := make(map[string][]byte)
	files["library.lock.json"] = lockBytes

	libRoot := VerifiedLibraryRoot(home)
	libLedgerBytes, err := os.ReadFile(filepath.Join(libRoot, "ledger.jsonl"))
	if err != nil {
		return nil, fmt.Errorf("vade: read library ledger for audit bundle: %w", err)
	}
	files["ledger/library_ledger.jsonl"] = libLedgerBytes

	hasCoverage := false
	covPath := coverageLedgerPath(home)
	if covBytes, rErr := os.ReadFile(covPath); rErr == nil {
		if _, ok, vErr := VerifyFrontierCoverageLedger(home); vErr != nil || !ok {
			if vErr == nil {
				vErr = errors.New("frontier coverage ledger hash chain invalid")
			}
			return nil, fmt.Errorf("vade: refusing to bundle tampered coverage ledger: %w", vErr)
		}
		files["ledger/frontier_coverage.jsonl"] = covBytes
		hasCoverage = true
	} else if !errors.Is(rErr, os.ErrNotExist) {
		return nil, fmt.Errorf("vade: read frontier coverage ledger: %w", rErr)
	}

	modDir := filepath.Join(libRoot, "versions", status.ActiveLibraryHash, "NoetherLib")
	entries, err := os.ReadDir(modDir)
	if err != nil {
		return nil, fmt.Errorf("vade: read active library modules: %w", err)
	}
	modCount := 0
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
			continue
		}
		raw, rErr := os.ReadFile(filepath.Join(modDir, e.Name()))
		if rErr != nil {
			return nil, fmt.Errorf("vade: read module %s: %w", e.Name(), rErr)
		}
		files["modules/"+e.Name()] = raw
		modCount++
	}

	fileHashes := make(map[string]string, len(files))
	for rel, raw := range files {
		fileHashes[rel] = abSHA256Hex(raw)
	}

	reg := NewConjectureRegistry()
	manifest := AuditBundleManifest{
		Schema:                abBundleSchema,
		GeneratedAt:           time.Now().UTC().Format(time.RFC3339),
		ActiveLibraryHash:     status.ActiveLibraryHash,
		SubstrateManifestHash: status.SubstrateManifestHash,
		LeanToolchain:         status.LeanToolchain,
		ModuleCount:           modCount,
		FileHashes:            fileHashes,
		HasCoverageLedger:     hasCoverage,
		OpenConjectureHonesty: reg.AllOpenUnsolved(),
	}
	if key, kErr := LoadIdentityIfPresent(home); kErr != nil {
		return nil, fmt.Errorf("vade: load identity for audit bundle: %w", kErr)
	} else if key != nil {
		if err := signAuditBundleManifest(key, &manifest, opts.VerifierID); err != nil {
			return nil, fmt.Errorf("vade: sign audit bundle: %w", err)
		}
	}
	bundleSHA, err := abComputeBundleSHA256(manifest)
	if err != nil {
		return nil, err
	}
	manifest.BundleSHA256 = bundleSHA

	manifestBytes, err := json.MarshalIndent(manifest, "", "  ")
	if err != nil {
		return nil, err
	}
	files["bundle-manifest.json"] = append(manifestBytes, '\n')

	format := "dir"
	if abIsTarGzPath(outPath) {
		format = "tar.gz"
		if err := abWriteTarGz(outPath, files); err != nil {
			return nil, err
		}
	} else {
		if err := abWriteDir(outPath, files); err != nil {
			return nil, err
		}
	}

	return &AuditExportResult{
		OutPath:   outPath,
		Format:    format,
		Manifest:  manifest,
		FileCount: len(files),
	}, nil
}

func abWriteTarGz(outPath string, files map[string][]byte) error {
	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		return fmt.Errorf("vade: create audit bundle dir: %w", err)
	}
	keys := make([]string, 0, len(files))
	for k := range files {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	var buf bytes.Buffer
	gw := gzip.NewWriter(&buf)
	gw.Header.ModTime = time.Unix(0, 0).UTC()
	gw.Header.Name = ""
	tw := tar.NewWriter(gw)
	epoch := time.Unix(0, 0).UTC()

	for _, rel := range keys {
		data := files[rel]
		hdr := &tar.Header{
			Name:     rel,
			Mode:     0o644,
			Uid:      0,
			Gid:      0,
			Uname:    "",
			Gname:    "",
			Size:     int64(len(data)),
			ModTime:  epoch,
			Typeflag: tar.TypeReg,
		}
		if err := tw.WriteHeader(hdr); err != nil {
			_ = tw.Close()
			_ = gw.Close()
			return fmt.Errorf("vade: write tar header %s: %w", rel, err)
		}
		if _, err := tw.Write(data); err != nil {
			_ = tw.Close()
			_ = gw.Close()
			return fmt.Errorf("vade: write tar entry %s: %w", rel, err)
		}
	}
	if err := tw.Close(); err != nil {
		_ = gw.Close()
		return fmt.Errorf("vade: close tar writer: %w", err)
	}
	if err := gw.Close(); err != nil {
		return fmt.Errorf("vade: close gzip writer: %w", err)
	}
	return grWriteFileAtomic(outPath, buf.Bytes())
}

func abWriteDir(outPath string, files map[string][]byte) error {
	if err := os.MkdirAll(outPath, 0o755); err != nil {
		return fmt.Errorf("vade: create audit bundle directory: %w", err)
	}
	keys := make([]string, 0, len(files))
	for k := range files {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, rel := range keys {
		dest := filepath.Join(outPath, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(dest), 0o755); err != nil {
			return fmt.Errorf("vade: create subdir for %s: %w", rel, err)
		}
		if err := grWriteFileAtomic(dest, files[rel]); err != nil {
			return err
		}
	}
	return nil
}

func abExtractTarGzSafe(archivePath, destDir string) error {
	f, err := os.Open(archivePath)
	if err != nil {
		return fmt.Errorf("vade: open audit bundle %q: %w", archivePath, err)
	}
	defer f.Close()

	gr, err := gzip.NewReader(f)
	if err != nil {
		return fmt.Errorf("vade: open gzip reader for %q: %w", archivePath, err)
	}
	defer gr.Close()

	tr := tar.NewReader(gr)
	cleanDest := filepath.Clean(destDir)
	var totalBytes int64
	for {
		hdr, nErr := tr.Next()
		if errors.Is(nErr, io.EOF) {
			break
		}
		if nErr != nil {
			return fmt.Errorf("vade: read tar entry: %w", nErr)
		}
		rel, pErr := abValidateRelPath(hdr.Name)
		if pErr != nil {
			return pErr
		}
		switch hdr.Typeflag {
		case tar.TypeDir:
			target := filepath.Join(cleanDest, filepath.FromSlash(rel))
			if err := os.MkdirAll(target, 0o755); err != nil {
				return err
			}
		case tar.TypeReg, tar.TypeRegA:
			if hdr.Size < 0 || hdr.Size > abMaxFileBytes {
				return fmt.Errorf("vade: tar entry %q exceeds max file size (%d bytes)", rel, hdr.Size)
			}
			totalBytes += hdr.Size
			if totalBytes > abMaxBundleBytes {
				return fmt.Errorf("vade: audit bundle exceeds max extracted size (%d bytes)", abMaxBundleBytes)
			}
			target := filepath.Join(cleanDest, filepath.FromSlash(rel))
			if !strings.HasPrefix(target, cleanDest+string(filepath.Separator)) {
				return fmt.Errorf("vade: tar entry escapes destination: %q", rel)
			}
			if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
				return err
			}
			out, cErr := os.OpenFile(target, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, 0o644)
			if cErr != nil {
				return cErr
			}
			written, copyErr := io.Copy(out, io.LimitReader(tr, abMaxFileBytes+1))
			closeErr := out.Close()
			if copyErr != nil {
				return fmt.Errorf("vade: extract %q: %w", rel, copyErr)
			}
			if written > abMaxFileBytes {
				return fmt.Errorf("vade: extracted entry %q exceeded max file size", rel)
			}
			if closeErr != nil {
				return closeErr
			}
		case tar.TypeSymlink, tar.TypeLink:
			return fmt.Errorf("vade: forbidden symlink/hardlink in audit bundle: %q", rel)
		default:
			return fmt.Errorf("vade: unsupported tar entry type %d for %q", hdr.Typeflag, rel)
		}
	}
	return nil
}

func abCopyBundleDir(srcDir, destDir string) error {
	cleanSrc := filepath.Clean(srcDir)
	cleanDest := filepath.Clean(destDir)
	var totalBytes int64
	return filepath.WalkDir(cleanSrc, func(path string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, rErr := filepath.Rel(cleanSrc, path)
		if rErr != nil {
			return rErr
		}
		if rel == "." {
			return nil
		}
		safeRel, sErr := abValidateRelPath(filepath.ToSlash(rel))
		if sErr != nil {
			return sErr
		}
		info, iErr := os.Lstat(path)
		if iErr != nil {
			return iErr
		}
		if info.Mode()&os.ModeSymlink != 0 {
			return fmt.Errorf("vade: forbidden symlink in audit bundle dir: %q", safeRel)
		}
		target := filepath.Join(cleanDest, filepath.FromSlash(safeRel))
		if d.IsDir() {
			return os.MkdirAll(target, 0o755)
		}
		if info.Size() > abMaxFileBytes {
			return fmt.Errorf("vade: file %q exceeds max file size", safeRel)
		}
		totalBytes += info.Size()
		if totalBytes > abMaxBundleBytes {
			return fmt.Errorf("vade: audit bundle directory exceeds max size")
		}
		data, rdErr := os.ReadFile(path)
		if rdErr != nil {
			return rdErr
		}
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			return err
		}
		return os.WriteFile(target, data, 0o644)
	})
}

func abRecomputeESPrimeSpec(p int) (ESMod1PrimeSpec, error) {
	if p < 5 || p%4 != 1 || p%3 == 0 || !ptIsPrime(p) {
		return ESMod1PrimeSpec{}, fmt.Errorf("vade: invalid ES mod-1 prime %d", p)
	}
	b := (3*p + 1) / 4
	divs := ptDivisors(b)
	seenRes := map[int]bool{0: true}
	chosen := make([]ESMod1Divisor, 0)
	for _, d := range divs {
		if d%3 != 2 || d <= 0 || b%d != 0 {
			continue
		}
		res := (p - (d % p)) % p
		if seenRes[res] {
			continue
		}
		seenRes[res] = true
		chosen = append(chosen, ESMod1Divisor{D: d, E: b / d, Residue: res})
	}
	if len(chosen) == 0 {
		return ESMod1PrimeSpec{}, fmt.Errorf("vade: prime %d has no Mordell-mod-1 divisor d ≡ 2 (mod 3)", p)
	}
	x, y, z, err := fsFindESWitness(p)
	if err != nil {
		return ESMod1PrimeSpec{}, err
	}
	if !ptVerifyESWitness(p, x, y, z) {
		return ESMod1PrimeSpec{}, fmt.Errorf("vade: ES witness verification failed for p=%d", p)
	}
	return ESMod1PrimeSpec{
		Prime:          p,
		B:              b,
		Mod3:           p % 3,
		WitnessX:       x,
		WitnessY:       y,
		WitnessZ:       z,
		Divisors:       chosen,
		CoveredClasses: 1 + len(chosen),
	}, nil
}

func abReadLastCoverageEntry(path string) (FrontierCoverageEntry, bool, error) {
	f, err := os.Open(path)
	if err != nil {
		return FrontierCoverageEntry{}, false, err
	}
	defer f.Close()
	var last FrontierCoverageEntry
	found := false
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for sc.Scan() {
		ln := strings.TrimSpace(sc.Text())
		if ln == "" {
			continue
		}
		var e FrontierCoverageEntry
		if uErr := json.Unmarshal([]byte(ln), &e); uErr != nil {
			return last, false, uErr
		}
		last = e
		found = true
	}
	return last, found, sc.Err()
}

// AuditBundle independently verifies a portable audit bundle (.tar.gz or dir)
// or a standalone library.lock.json in a clean temporary workspace with zero
// trust in $NOETHER_HOME or runtime state.
func AuditBundle(ctx context.Context, opts AuditVerifyOptions) (*AuditVerifyReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	report := &AuditVerifyReport{
		Schema:          abReportSchema,
		ModulesVerified: []string{},
		Errors:          []string{},
	}
	addErr := func(format string, args ...any) {
		report.Errors = append(report.Errors, fmt.Sprintf(format, args...))
	}
	finish := func() (*AuditVerifyReport, error) {
		report.Verified = len(report.Errors) == 0
		report.ElapsedMs = time.Since(start).Milliseconds()
		if !report.Verified {
			return report, fmt.Errorf("vade: lib-audit failed (%d error(s)): %s", len(report.Errors), strings.Join(report.Errors, "; "))
		}
		return report, nil
	}

	bundlePath := strings.TrimSpace(opts.BundlePath)
	lockPath := strings.TrimSpace(opts.LockPath)
	if bundlePath == "" && lockPath == "" {
		addErr("either --bundle or --lock is required")
		return finish()
	}

	// Standalone lock-file verification mode.
	if bundlePath == "" && lockPath != "" {
		raw, err := os.ReadFile(lockPath)
		if err != nil {
			addErr("read lock %q: %v", lockPath, err)
			return finish()
		}
		var lock LibraryReleaseLock
		if err := json.Unmarshal(raw, &lock); err != nil {
			addErr("parse lock %q: %v", lockPath, err)
			return finish()
		}
		if err := VerifyLibraryReleaseLock(&lock); err != nil {
			addErr("verify lock: %v", err)
			return finish()
		}
		report.LockIntact = true
		report.ActiveLibraryHash = lock.ActiveLibraryHash
		report.SubstrateManifestHash = lock.SubstrateManifestHash
		report.OpenConjectureCount = len(lock.OpenConjectureStatuses)
		report.OpenConjectureHonesty = allOpenUnsolvedMap(lock.OpenConjectureStatuses)
		if !report.OpenConjectureHonesty {
			addErr("open conjectures are not all OPEN_UNSOLVED")
		}
		if lakeDir := strings.TrimSpace(opts.LakeDir); lakeDir != "" && lock.SubstrateManifestHash != "" {
			idx, iErr := BuildDeclarationIndex(lakeDir)
			if iErr != nil {
				addErr("build substrate index from %q: %v", lakeDir, iErr)
			} else if idx.ManifestHash != lock.SubstrateManifestHash {
				addErr("substrate manifest hash mismatch: lock=%s local=%s", lock.SubstrateManifestHash, idx.ManifestHash)
			}
		}
		return finish()
	}

	// Full portable bundle verification in an isolated temp workspace.
	stageDir, err := os.MkdirTemp("", "noether-audit-*")
	if err != nil {
		addErr("create temp staging dir: %v", err)
		return finish()
	}
	defer os.RemoveAll(stageDir)

	info, err := os.Stat(bundlePath)
	if err != nil {
		addErr("stat bundle %q: %v", bundlePath, err)
		return finish()
	}
	if info.IsDir() {
		if err := abCopyBundleDir(bundlePath, stageDir); err != nil {
			addErr("stage bundle dir: %v", err)
			return finish()
		}
	} else {
		if err := abExtractTarGzSafe(bundlePath, stageDir); err != nil {
			addErr("extract bundle archive: %v", err)
			return finish()
		}
	}

	// 1. Verify bundle-manifest.json schema, BundleSHA256, and honesty flag.
	manifestRaw, err := os.ReadFile(filepath.Join(stageDir, "bundle-manifest.json"))
	if err != nil {
		addErr("read bundle-manifest.json: %v", err)
		return finish()
	}
	var manifest AuditBundleManifest
	if err := json.Unmarshal(manifestRaw, &manifest); err != nil {
		addErr("parse bundle-manifest.json: %v", err)
		return finish()
	}
	if manifest.Schema != abBundleSchema {
		addErr("unexpected bundle schema %q (want %q)", manifest.Schema, abBundleSchema)
	}
	wantSHA, err := abComputeBundleSHA256(manifest)
	if err != nil || manifest.BundleSHA256 != wantSHA {
		addErr("bundle_sha256 mismatch: got=%s want=%s", manifest.BundleSHA256, wantSHA)
	}
	if !manifest.OpenConjectureHonesty {
		addErr("bundle manifest reports open_conjecture_honesty=false")
	}
	if err := verifyAuditBundleManifestSignature(manifest); err != nil {
		addErr("audit bundle signature invalid: %v", err)
	}
	report.BundleSHA256 = manifest.BundleSHA256
	report.ActiveLibraryHash = manifest.ActiveLibraryHash
	report.SubstrateManifestHash = manifest.SubstrateManifestHash

	// 2. Verify every file listed in FileHashes exists and matches SHA-256.
	for rel, expected := range manifest.FileHashes {
		safeRel, pErr := abValidateRelPath(rel)
		if pErr != nil {
			addErr("invalid manifest file path %q: %v", rel, pErr)
			continue
		}
		raw, rErr := os.ReadFile(filepath.Join(stageDir, filepath.FromSlash(safeRel)))
		if rErr != nil {
			addErr("missing bundled file %q: %v", safeRel, rErr)
			continue
		}
		if got := abSHA256Hex(raw); got != expected {
			addErr("file hash mismatch for %q: got=%s want=%s", safeRel, got, expected)
		}
	}

	// 3. Verify library.lock.json and exact module hash set.
	lockRaw, err := os.ReadFile(filepath.Join(stageDir, "library.lock.json"))
	if err != nil {
		addErr("read library.lock.json: %v", err)
	} else {
		var lock LibraryReleaseLock
		if uErr := json.Unmarshal(lockRaw, &lock); uErr != nil {
			addErr("parse library.lock.json: %v", uErr)
		} else if vErr := VerifyLibraryReleaseLock(&lock); vErr != nil {
			addErr("verify library.lock.json: %v", vErr)
		} else {
			report.LockIntact = true
			report.OpenConjectureCount = len(lock.OpenConjectureStatuses)
			report.OpenConjectureHonesty = allOpenUnsolvedMap(lock.OpenConjectureStatuses)
			if !report.OpenConjectureHonesty {
				addErr("library.lock.json open conjectures are not all OPEN_UNSOLVED")
			}
			if lock.ActiveLibraryHash != manifest.ActiveLibraryHash {
				addErr("active_library_hash mismatch: lock=%s manifest=%s", lock.ActiveLibraryHash, manifest.ActiveLibraryHash)
			}
			if lock.SubstrateManifestHash != manifest.SubstrateManifestHash {
				addErr("substrate_manifest_hash mismatch: lock=%s manifest=%s", lock.SubstrateManifestHash, manifest.SubstrateManifestHash)
			}
			// Compare exact module file set against lock.ModuleHashes.
			modDir := filepath.Join(stageDir, "modules")
			diskMods := map[string]string{}
			if entries, rErr := os.ReadDir(modDir); rErr != nil {
				addErr("read modules dir: %v", rErr)
			} else {
				for _, e := range entries {
					if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
						continue
					}
					modName := strings.TrimSuffix(e.Name(), ".lean")
					raw, rdErr := os.ReadFile(filepath.Join(modDir, e.Name()))
					if rdErr != nil {
						addErr("read module %s: %v", e.Name(), rdErr)
						continue
					}
					diskMods[modName] = abSHA256Hex(raw)
				}
			}
			for mod, wantHash := range lock.ModuleHashes {
				gotHash, ok := diskMods[mod]
				if !ok {
					addErr("lock references missing module %q", mod)
				} else if gotHash != wantHash {
					addErr("module %q hash mismatch: disk=%s lock=%s", mod, gotHash, wantHash)
				}
			}
			for mod := range diskMods {
				if _, ok := lock.ModuleHashes[mod]; !ok {
					addErr("extra unlisted module %q present in bundle", mod)
				}
			}
		}
	}

	// Verify pinned substrate manifest hash if LakeDir is provided.
	if lakeDir := strings.TrimSpace(opts.LakeDir); lakeDir != "" && manifest.SubstrateManifestHash != "" {
		if idx, iErr := BuildDeclarationIndex(lakeDir); iErr != nil {
			addErr("build substrate index from %q: %v", lakeDir, iErr)
		} else if idx.ManifestHash != manifest.SubstrateManifestHash {
			addErr("substrate manifest hash mismatch: bundle=%s local=%s", manifest.SubstrateManifestHash, idx.ManifestHash)
		}
	}

	// 4. Verify library_ledger.jsonl hash chain (reuse vlVerifyLedger).
	libLedgerSrc := filepath.Join(stageDir, "ledger", "library_ledger.jsonl")
	if raw, rErr := os.ReadFile(libLedgerSrc); rErr != nil {
		addErr("read ledger/library_ledger.jsonl: %v", rErr)
	} else {
		ledgerTmp, tErr := os.MkdirTemp("", "noether-audit-ledger-*")
		if tErr != nil {
			addErr("create temp ledger dir: %v", tErr)
		} else {
			defer os.RemoveAll(ledgerTmp)
			if wErr := os.WriteFile(filepath.Join(ledgerTmp, "ledger.jsonl"), raw, 0o644); wErr != nil {
				addErr("stage library ledger: %v", wErr)
			} else {
				cnt, ok, _, vErr := vlVerifyLedger(ledgerTmp)
				report.LibraryLedgerEntries = cnt
				report.LibraryLedgerIntact = ok && vErr == nil
				if vErr != nil || !ok {
					addErr("library ledger verification failed: %v", vErr)
				}
			}
		}
	}

	// 5. Verify frontier_coverage.jsonl hash chain and independently recompute exact math/big.Rat densities.
	covLedgerPath := filepath.Join(stageDir, "ledger", "frontier_coverage.jsonl")
	if _, sErr := os.Stat(covLedgerPath); sErr == nil {
		cnt, ok, vErr := VerifyFrontierCoverageLedger(stageDir)
		report.CoverageLedgerEntries = cnt
		report.CoverageLedgerIntact = ok && vErr == nil
		if vErr != nil || !ok {
			addErr("frontier coverage ledger hash chain failed: %v", vErr)
		} else if cnt > 0 {
			last, found, lErr := abReadLastCoverageEntry(covLedgerPath)
			if lErr != nil || !found {
				addErr("read last frontier coverage entry: %v", lErr)
			} else {
				recompOK := true
				esSpecs := make([]ESMod1PrimeSpec, 0, len(last.ESPrimes))
				for _, p := range last.ESPrimes {
					sp, spErr := abRecomputeESPrimeSpec(p)
					if spErr != nil {
						addErr("recompute ES prime %d: %v", p, spErr)
						recompOK = false
						break
					}
					esSpecs = append(esSpecs, sp)
				}
				if recompOK {
					var combined ExactCoverageRatio
					if len(last.ESTypeIIPrimes) > 0 {
						t2Specs := make([]ESTypeIIPrimeSpec, 0, len(last.ESTypeIIPrimes))
						for _, p := range last.ESTypeIIPrimes {
							sp2, sp2Err := SynthesizeESTypeIIPrime(p)
							if sp2Err != nil {
								addErr("recompute Type-II ES prime %d: %v", p, sp2Err)
								recompOK = false
								break
							}
							t2Specs = append(t2Specs, sp2)
						}
						if recompOK {
							combined = ComputeExactESCombinedWithTypeII(esSpecs, t2Specs)
						}
					} else {
						_, combined = ComputeExactESCoverage(esSpecs)
					}
					if recompOK {
						if combined.CoveredRat != last.ESTowerCombined.CoveredRat || combined.UncoveredRat != last.ESTowerCombined.UncoveredRat {
							addErr("ES combined coverage ratio mismatch: ledger=%s recomputed=%s", last.ESTowerCombined.CoveredRat, combined.CoveredRat)
							recompOK = false
						} else {
							report.ESCombinedPct = combined.CoveredPct
						}
					}
				}
				if last.CollatzMaxK >= 2 {
					colSpec, cErr := SynthesizeCollatzMod2kSpec(last.CollatzMaxK)
					if cErr != nil {
						addErr("recompute Collatz mod 2^%d: %v", last.CollatzMaxK, cErr)
						recompOK = false
					} else if colSpec.TotalCovered != last.CollatzCoveredClasses || colSpec.Modulus != last.CollatzModulus {
						addErr("Collatz coverage mismatch: ledger=%d/%d recomputed=%d/%d",
							last.CollatzCoveredClasses, last.CollatzModulus, colSpec.TotalCovered, colSpec.Modulus)
						recompOK = false
					} else {
						report.CollatzCoveredPct = colSpec.CoveredPct
					}
				}
				if len(last.SievePrimes) > 0 && last.SieveCoverage != nil {
					sSpec := ComputeExactSieveCoverage(last.SievePrimes)
					if sSpec.CoveredRat != last.SieveCoverage.CoveredRat || sSpec.UncoveredRat != last.SieveCoverage.UncoveredRat {
						addErr("Sieve coverage ratio mismatch: ledger=%s recomputed=%s", last.SieveCoverage.CoveredRat, sSpec.CoveredRat)
						recompOK = false
					} else {
						report.SieveCoveredPct = sSpec.CoveredPct
					}
				}
				report.CoverageMathRecomputed = recompOK
			}
		}
	} else {
		// No coverage ledger bundled — mark intact only if manifest agrees.
		if manifest.HasCoverageLedger {
			addErr("manifest declares has_coverage_ledger=true but ledger/frontier_coverage.jsonl is missing")
		} else {
			report.CoverageLedgerIntact = true
		}
	}

	// Stop before cold Lean rebuild if any integrity check already failed.
	if len(report.Errors) > 0 {
		return finish()
	}

	// 6. Optional full cold Lean 4.37.1 rebuild in a brand-new isolated temp home.
	if opts.VerifyLean {
		modDir := filepath.Join(stageDir, "modules")
		entries, rErr := os.ReadDir(modDir)
		if rErr != nil {
			addErr("read staged modules: %v", rErr)
			return finish()
		}
		sources := make(map[string]string)
		deps := make(map[string][]string)
		for _, e := range entries {
			if e.IsDir() || !strings.HasSuffix(e.Name(), ".lean") {
				continue
			}
			modName := strings.TrimSuffix(e.Name(), ".lean")
			if err := vlValidateModuleName(modName); err != nil {
				addErr("invalid module name %q: %v", modName, err)
				return finish()
			}
			raw, rdErr := os.ReadFile(filepath.Join(modDir, e.Name()))
			if rdErr != nil {
				addErr("read module %s: %v", e.Name(), rdErr)
				return finish()
			}
			src := string(raw)
			_, modDeps, vErr := vlValidateModuleSource(src)
			if vErr != nil {
				addErr("module %s rejected before rebuild: %v", modName, vErr)
				return finish()
			}
			sources[modName] = src
			deps[modName] = modDeps
		}
		// Keep only intra-bundle dependencies for topological sorting.
		for mod, dlist := range deps {
			filtered := make([]string, 0, len(dlist))
			for _, d := range dlist {
				if _, ok := sources[d]; ok {
					filtered = append(filtered, d)
				}
			}
			deps[mod] = filtered
		}
		order, tErr := vlTopoSortModules(deps)
		if tErr != nil {
			addErr("topological sort failed: %v", tErr)
			return finish()
		}

		rebuildHome, mkErr := os.MkdirTemp("", "noether-audit-rebuild-*")
		if mkErr != nil {
			addErr("create isolated rebuild home: %v", mkErr)
			return finish()
		}
		defer os.RemoveAll(rebuildHome)

		promoteOpts := LibraryPromoteOptions{
			LeanBin: opts.LeanBin,
			LakeDir: opts.LakeDir,
			Timeout: 90 * time.Second,
		}
		batch := make([]LibraryModuleSpec, 0, len(order))
		for _, mod := range order {
			batch = append(batch, LibraryModuleSpec{
				Name:   mod,
				Source: sources[mod],
				Domain: "audit_rebuild",
			})
		}
		res, pErr := PromoteLibraryBatch(ctx, rebuildHome, batch, promoteOpts)
		if pErr != nil || res == nil || !res.Promoted {
			addErr("cold Lean rebuild failed: %v", pErr)
			return finish()
		}
		for _, ax := range res.Axioms {
			if !isStandardLeanAxiom(ax) {
				report.NonStandardAxioms++
				addErr("bundle uses non-standard axiom %q", ax)
			}
		}
		report.ModulesVerified = append(report.ModulesVerified, order...)
		report.LeanRebuilt = true
	}

	return finish()
}

func allOpenUnsolvedMap(m map[string]string) bool {
	if len(m) != len(guOpenConjectureOrder) {
		return false
	}
	for _, k := range guOpenConjectureOrder {
		if m[k] != "OPEN_UNSOLVED" {
			return false
		}
	}
	return true
}
