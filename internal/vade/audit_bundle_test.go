package vade

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func seedOfflineAuditBundleFixture(t *testing.T, home string) (string, string) {
	t.Helper()
	// Build a minimal valid verified-library layout offline without invoking Lean.
	libRoot := VerifiedLibraryRoot(home)
	modSrc := "theorem offline_helper : (1 : Nat) + 1 = 2 := rfl\n"
	modHash := abSHA256Hex([]byte(modSrc))
	modHashes := map[string]string{"OfflineHelper": modHash}
	oleanHashes := map[string]string{"OfflineHelper": abSHA256Hex([]byte("stub-olean"))}
	subHash := "4b85b60ce24062d8257e001a4692073c1ef6cea328b46e416fdeaab66989572a"
	if idx, err := BuildDeclarationIndex("../../substrate"); err == nil {
		subHash = idx.ManifestHash
	}
	manifest := LibraryVersionManifest{
		Schema:                vlManifestSchema,
		ParentHash:            "",
		LeanToolchain:         tcDefaultToolchainID,
		SubstrateManifestHash: subHash,
		ModuleHashes:          modHashes,
		OleanHashes:           oleanHashes,
		ReceiptRefs:           []string{"offline-test"},
		CreatedAt:             time.Now().UTC().Format(time.RFC3339),
		OpenConjectureNote:    vlOpenConjectureNote,
	}
	libHash, hErr := vlComputeLibraryHash(&manifest)
	if hErr != nil {
		t.Fatal(hErr)
	}
	manifest.LibraryHash = libHash

	verDir := filepath.Join(libRoot, "versions", libHash)
	modDir := filepath.Join(verDir, "NoetherLib")
	oleanDir := filepath.Join(verDir, "olean", "NoetherLib")
	if err := os.MkdirAll(modDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(oleanDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(modDir, "OfflineHelper.lean"), []byte(modSrc), 0o444); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(oleanDir, "OfflineHelper.olean"), []byte("stub-olean"), 0o444); err != nil {
		t.Fatal(err)
	}
	mb, _ := json.MarshalIndent(manifest, "", "  ")
	if err := os.WriteFile(filepath.Join(verDir, "manifest.json"), append(mb, '\n'), 0o444); err != nil {
		t.Fatal(err)
	}
	if err := vlAtomicSwapCurrent(libRoot, libHash); err != nil {
		t.Fatal(err)
	}
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:                "PROMOTE",
		LibraryHash:           libHash,
		ParentHash:            "",
		ModuleHashes:          modHashes,
		ReceiptRefs:           []string{"offline-test"},
		LeanToolchain:         tcDefaultToolchainID,
		SubstrateManifestHash: subHash,
		Timestamp:             time.Now().UTC().Format(time.RFC3339),
	}); err != nil {
		t.Fatal(err)
	}

	// Also create a real offline frontier_coverage.jsonl via RunFrontierSynthesis(VerifyLean:false).
	if _, err := RunFrontierSynthesis(context.Background(), FrontierSynthOptions{
		Home:        home,
		ESMinPrime:  137,
		ESCount:     2,
		CollatzMaxK: 4,
		VerifyLean:  false,
	}); err != nil {
		t.Fatalf("seed coverage ledger: %v", err)
	}
	return libHash, subHash
}

func TestAuditBundleExportVerifyAndTamperOffline(t *testing.T) {
	home := t.TempDir()
	libHash, _ := seedOfflineAuditBundleFixture(t, home)

	// 1. Export & verify .tar.gz bundle (offline, VerifyLean:false).
	tgzPath := filepath.Join(t.TempDir(), "audit-bundle.tar.gz")
	exp, err := ExportAuditBundle(AuditExportOptions{
		Home:    home,
		OutPath: tgzPath,
		LakeDir: "../../substrate",
	})
	if err != nil {
		t.Fatalf("ExportAuditBundle tar.gz: %v", err)
	}
	if exp.Format != "tar.gz" || exp.Manifest.ActiveLibraryHash != libHash || !exp.Manifest.HasCoverageLedger {
		t.Fatalf("unexpected export result: %+v", exp)
	}

	rep, err := AuditBundle(context.Background(), AuditVerifyOptions{
		BundlePath: tgzPath,
		LakeDir:    "../../substrate",
		VerifyLean: false,
	})
	if err != nil || !rep.Verified || !rep.LockIntact || !rep.LibraryLedgerIntact || !rep.CoverageLedgerIntact || !rep.CoverageMathRecomputed {
		t.Fatalf("AuditBundle tar.gz failed: err=%v rep=%+v", err, rep)
	}
	if rep.OpenConjectureCount != 12 || !rep.OpenConjectureHonesty {
		t.Fatalf("expected 12/12 OPEN_UNSOLVED, got %+v", rep)
	}

	// 2. Export & verify directory bundle.
	dirPath := filepath.Join(t.TempDir(), "audit-dir")
	if _, err := ExportAuditBundle(AuditExportOptions{
		Home:    home,
		OutPath: dirPath,
		LakeDir: "../../substrate",
	}); err != nil {
		t.Fatalf("ExportAuditBundle dir: %v", err)
	}
	if repDir, err := AuditBundle(context.Background(), AuditVerifyOptions{
		BundlePath: dirPath,
		LakeDir:    "../../substrate",
		VerifyLean: false,
	}); err != nil || !repDir.Verified {
		t.Fatalf("AuditBundle dir failed: err=%v rep=%+v", err, repDir)
	}

	// 3. Standalone --lock verification.
	lockPath := filepath.Join(dirPath, "library.lock.json")
	if repLock, err := AuditBundle(context.Background(), AuditVerifyOptions{
		LockPath:   lockPath,
		LakeDir:    "../../substrate",
		VerifyLean: false,
	}); err != nil || !repLock.Verified || !repLock.LockIntact {
		t.Fatalf("AuditBundle standalone lock failed: err=%v rep=%+v", err, repLock)
	}

	// 4. Tamper module .lean -> MUST fail closed.
	badModDir := filepath.Join(t.TempDir(), "bad-mod")
	if err := abCopyBundleDir(dirPath, badModDir); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(badModDir, "modules", "OfflineHelper.lean"), []byte("theorem hacked : True := trivial\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if badRep, err := AuditBundle(context.Background(), AuditVerifyOptions{BundlePath: badModDir, VerifyLean: false}); err == nil || badRep.Verified {
		t.Fatal("expected tampered module .lean to fail closed")
	}

	// 5. Tamper frontier_coverage.jsonl ratio (even with recomputed manifest hash) -> MUST fail closed.
	badCovDir := filepath.Join(t.TempDir(), "bad-cov")
	if err := abCopyBundleDir(dirPath, badCovDir); err != nil {
		t.Fatal(err)
	}
	covPath := filepath.Join(badCovDir, "ledger", "frontier_coverage.jsonl")
	rawCov, _ := os.ReadFile(covPath)
	var covEntry FrontierCoverageEntry
	if err := json.Unmarshal(bytes.TrimSpace(rawCov), &covEntry); err != nil {
		t.Fatal(err)
	}
	covEntry.ESTowerCombined.CoveredRat = "999/1000"
	covEntry.EntryHash = computeCoverageEntryHash(covEntry)
	newCovLine, _ := json.Marshal(covEntry)
	newCov := append(newCovLine, '\n')
	if err := os.WriteFile(covPath, newCov, 0o644); err != nil {
		t.Fatal(err)
	}
	// Update manifest file hash + BundleSHA256 to prove math recomputation itself catches the lie!
	mPath := filepath.Join(badCovDir, "bundle-manifest.json")
	var m AuditBundleManifest
	mRaw, _ := os.ReadFile(mPath)
	_ = json.Unmarshal(mRaw, &m)
	m.FileHashes["ledger/frontier_coverage.jsonl"] = abSHA256Hex(newCov)
	m.BundleSHA256, _ = abComputeBundleSHA256(m)
	mOut, _ := json.MarshalIndent(m, "", "  ")
	_ = os.WriteFile(mPath, append(mOut, '\n'), 0o644)
	if badRep, err := AuditBundle(context.Background(), AuditVerifyOptions{BundlePath: badCovDir, VerifyLean: false}); err == nil || badRep.Verified {
		t.Fatalf("expected mathematically forged coverage ratio to fail closed, rep=%+v", badRep)
	}

	// 6. Tamper library.lock.json conjecture status -> MUST fail closed.
	badLockPath := filepath.Join(t.TempDir(), "bad-lock.json")
	lockRaw, _ := os.ReadFile(lockPath)
	badLock := strings.Replace(string(lockRaw), `"OPEN_UNSOLVED"`, `"SOLVED"`, 1)
	_ = os.WriteFile(badLockPath, []byte(badLock), 0o644)
	if badRep, err := AuditBundle(context.Background(), AuditVerifyOptions{LockPath: badLockPath, VerifyLean: false}); err == nil || badRep.Verified {
		t.Fatal("expected tampered conjecture status in lock to fail closed")
	}

	// 7. Path-traversal tar entry -> MUST fail closed.
	evilTar := filepath.Join(t.TempDir(), "evil.tar.gz")
	var buf bytes.Buffer
	gw := gzip.NewWriter(&buf)
	tw := tar.NewWriter(gw)
	body := []byte("pwn")
	_ = tw.WriteHeader(&tar.Header{Name: "../escape.txt", Mode: 0o644, Size: int64(len(body)), Typeflag: tar.TypeReg})
	_, _ = tw.Write(body)
	_ = tw.Close()
	_ = gw.Close()
	_ = os.WriteFile(evilTar, buf.Bytes(), 0o644)
	if badRep, err := AuditBundle(context.Background(), AuditVerifyOptions{BundlePath: evilTar, VerifyLean: false}); err == nil || badRep.Verified {
		t.Fatal("expected path-traversal tar entry to be rejected")
	}
}

func TestAuditBundleLiveLeanEndToEnd(t *testing.T) {
	if testing.Short() || os.Getenv("NOETHER_FAST_TESTS") == "1" {
		t.Skip("skipping live Lean 4 audit bundle test in short/fast mode")
	}
	leanBin, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("lean not installed; skipping live Lean 4 audit bundle test")
	}
	home := t.TempDir()
	if _, err := RunFrontierSynthesis(context.Background(), FrontierSynthOptions{
		Home:        home,
		LakeDir:     "../../substrate",
		LeanBin:     leanBin,
		ESMinPrime:  137,
		ESCount:     1,
		CollatzMaxK: 3,
		VerifyLean:  true,
	}); err != nil {
		t.Fatalf("RunFrontierSynthesis: %v", err)
	}

	bundlePath := filepath.Join(t.TempDir(), "s68-live.tar.gz")
	exp, err := ExportAuditBundle(AuditExportOptions{
		Home:    home,
		OutPath: bundlePath,
		LakeDir: "../../substrate",
	})
	if err != nil {
		t.Fatalf("ExportAuditBundle: %v", err)
	}
	// Delete original home to prove zero-trust rebuild does NOT touch $NOETHER_HOME!
	if err := os.RemoveAll(home); err != nil {
		t.Fatal(err)
	}

	rep, err := AuditBundle(context.Background(), AuditVerifyOptions{
		BundlePath: bundlePath,
		LakeDir:    "../../substrate",
		LeanBin:    leanBin,
		VerifyLean: true,
	})
	if err != nil || !rep.Verified || !rep.LeanRebuilt || rep.NonStandardAxioms != 0 || !rep.CoverageMathRecomputed {
		t.Fatalf("AuditBundle live Lean failed: err=%v rep=%+v", err, rep)
	}
	if len(rep.ModulesVerified) != exp.Manifest.ModuleCount || rep.ModulesVerified == nil {
		t.Fatalf("expected %d rebuilt modules, got %v", exp.Manifest.ModuleCount, rep.ModulesVerified)
	}
}
