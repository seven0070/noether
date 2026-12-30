package vade

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"time"
)

const (
	vlManifestSchema        = "noether.verified-library/v1"
	vlLockSchema            = "noether.library-lock/v1"
	vlOpenConjectureNote    = "Promoted helper lemmas remain strictly separate from the 12 registered open conjectures (all 12 remain OPEN_UNSOLVED)."
	vlDefaultPromoteTimeout = 90 * time.Second
	vlGenesisPrevHash       = "0000000000000000000000000000000000000000000000000000000000000000"
)

var (
	vlModuleNameRe     = regexp.MustCompile(`^[A-Z][A-Za-z0-9_]{0,63}$`)
	vlSHA256HexRe      = regexp.MustCompile(`^[0-9a-f]{64}$`)
	vlForbiddenTokenRe = regexp.MustCompile(`\b(sorry|sorryAx|admit|native_decide|ofReduceBool|trustCompiler|axiom|partial|unsafe|extern|implemented_by|macro|elab|syntax|set_option)\b`)
	vlDeclRe           = regexp.MustCompile(`^(?:(private|protected)\s+)?(?:noncomputable\s+)?(theorem|lemma|def)\s+([A-Za-z_][A-Za-z0-9_'.]*)`)
	vlNamespaceRe      = regexp.MustCompile(`^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$`)
	vlEndNamespaceRe   = regexp.MustCompile(`^end(?:\s+([A-Za-z_][A-Za-z0-9_.]*))?\s*$`)
)

// LibraryModuleSpec specifies a pure-core Lean 4 module candidate to verify and
// promote into the persistent runtime verified library.
type LibraryModuleSpec struct {
	Name       string `json:"name"`
	Source     string `json:"source"`
	ReceiptRef string `json:"receipt_ref,omitempty"`
	Domain     string `json:"domain,omitempty"`
}

// LibraryPromoteOptions configures cold Lean 4 verification and activation
// gating for PromoteLibraryModule.
type LibraryPromoteOptions struct {
	LeanBin              string        `json:"lean_bin,omitempty"`
	LakeDir              string        `json:"lake_dir,omitempty"`
	RequireHumanApproval bool          `json:"require_human_approval,omitempty"`
	HumanApproved        bool          `json:"human_approved,omitempty"`
	Timeout              time.Duration `json:"timeout,omitempty"`
	Approver             string        `json:"approver,omitempty"`
	VerifierID           string        `json:"verifier_id,omitempty"`
}

// LibraryVersionManifest is the content-addressed manifest persisted inside
// $NOETHER_HOME/library/versions/<library-hash>/manifest.json.
type LibraryVersionManifest struct {
	Schema                string            `json:"schema"`
	LibraryHash           string            `json:"library_hash"`
	ParentHash            string            `json:"parent_hash"`
	LeanToolchain         string            `json:"lean_toolchain"`
	SubstrateManifestHash string            `json:"substrate_manifest_hash"`
	ModuleHashes          map[string]string `json:"module_hashes"`
	OleanHashes           map[string]string `json:"olean_hashes"`
	ReceiptRefs           []string          `json:"receipt_refs"`
	CreatedAt             string            `json:"created_at"`
	OpenConjectureNote    string            `json:"open_conjecture_note"`
}

// LibraryLedgerEntry is one append-only SHA-256 hash-chained provenance record
// in $NOETHER_HOME/library/ledger.jsonl.
type LibraryLedgerEntry struct {
	Seq                   int               `json:"seq"`
	Action                string            `json:"action"`
	LibraryHash           string            `json:"library_hash"`
	ParentHash            string            `json:"parent_hash"`
	ModuleHashes          map[string]string `json:"module_hashes"`
	ReceiptRefs           []string          `json:"receipt_refs"`
	LeanToolchain         string            `json:"lean_toolchain"`
	SubstrateManifestHash string            `json:"substrate_manifest_hash"`
	Timestamp             string            `json:"timestamp"`
	PrevHash              string            `json:"prev_hash"`
	EntryHash             string            `json:"entry_hash"`
	Approver              string            `json:"approver,omitempty"`
	VerifierID            string            `json:"verifier_id,omitempty"`
	SignerKeyID           string            `json:"signer_key_id,omitempty"`
	SignerPub             string            `json:"signer_pub,omitempty"`
	Signature             string            `json:"signature,omitempty"`
}

// LibraryPromoteResult reports the outcome of a PromoteLibraryModule call.
type LibraryPromoteResult struct {
	Promoted              bool              `json:"promoted"`
	Activated             bool              `json:"activated"`
	ApprovalRequired      bool              `json:"approval_required"`
	LibraryHash           string            `json:"library_hash"`
	ParentHash            string            `json:"parent_hash"`
	ModuleName            string            `json:"module_name"`
	ModuleHashes          map[string]string `json:"module_hashes"`
	Axioms                []string          `json:"axioms"`
	LeanToolchain         string            `json:"lean_toolchain"`
	SubstrateManifestHash string            `json:"substrate_manifest_hash"`
	VersionDir            string            `json:"version_dir"`
	ElapsedMs             int64             `json:"elapsed_ms"`
	Error                 string            `json:"error,omitempty"`
}

// LibraryStatusReport summarizes the verified state of $NOETHER_HOME/library/.
type LibraryStatusReport struct {
	Home                  string            `json:"home"`
	LibraryRoot           string            `json:"library_root"`
	Initialized           bool              `json:"initialized"`
	ActiveLibraryHash     string            `json:"active_library_hash"`
	ParentHash            string            `json:"parent_hash"`
	ModuleCount           int               `json:"module_count"`
	ModuleNames           []string          `json:"module_names"`
	ModuleHashes          map[string]string `json:"module_hashes"`
	LeanToolchain         string            `json:"lean_toolchain"`
	SubstrateManifestHash string            `json:"substrate_manifest_hash"`
	ReceiptRefs           []string          `json:"receipt_refs"`
	Intact                bool              `json:"intact"`
	LedgerEntries         int               `json:"ledger_entries"`
	LedgerIntact          bool              `json:"ledger_intact"`
	LedgerHeadHash        string            `json:"ledger_head_hash"`
	Error                 string            `json:"error,omitempty"`
}

// LibraryReleaseLock is the reproducible release lock manifest exported for
// Git-tracked releases (e.g. library.lock.json).
type LibraryReleaseLock struct {
	Schema                 string            `json:"schema"`
	ActiveLibraryHash      string            `json:"active_library_hash"`
	ParentHash             string            `json:"parent_hash"`
	ModuleHashes           map[string]string `json:"module_hashes"`
	LeanToolchain          string            `json:"lean_toolchain"`
	SubstrateManifestHash  string            `json:"substrate_manifest_hash"`
	ReceiptRefs            []string          `json:"receipt_refs"`
	OpenConjectureStatuses map[string]string `json:"open_conjecture_statuses"`
	GeneratedAt            string            `json:"generated_at"`
	LockSHA256             string            `json:"lock_sha256"`
}

// ResolveNoetherHome resolves the runtime Noether home directory from an
// explicit override, then NOETHER_HOME, then ~/.noether.
func ResolveNoetherHome(override string) string {
	if trimmed := strings.TrimSpace(override); trimmed != "" {
		return filepath.Clean(trimmed)
	}
	if envHome := strings.TrimSpace(os.Getenv("NOETHER_HOME")); envHome != "" {
		return filepath.Clean(envHome)
	}
	if userHome, err := os.UserHomeDir(); err == nil && strings.TrimSpace(userHome) != "" {
		return filepath.Join(userHome, ".noether")
	}
	return ".noether"
}

// VerifiedLibraryRoot returns $NOETHER_HOME/library for the resolved home.
func VerifiedLibraryRoot(home string) string {
	return filepath.Join(ResolveNoetherHome(home), "library")
}

// PromoteLibraryModule validates, cold-rebuilds in Lean 4, axiom-audits,
// persists as an immutable content-addressed version, and (when approved)
// atomically activates a pure-core Lean 4 module in $NOETHER_HOME/library/.
func PromoteLibraryModule(ctx context.Context, home string, spec LibraryModuleSpec, opts LibraryPromoteOptions) (*LibraryPromoteResult, error) {
	return PromoteLibraryBatch(ctx, home, []LibraryModuleSpec{spec}, opts)
}

// PromoteLibraryBatch validates, cold-rebuilds in one O(N) topological pass,
// axiom-audits every new module, persists one immutable content-addressed
// version, and (when approved) atomically activates the batch in $NOETHER_HOME/library/.
func PromoteLibraryBatch(ctx context.Context, home string, specs []LibraryModuleSpec, opts LibraryPromoteOptions) (*LibraryPromoteResult, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()
	resolvedHome := ResolveNoetherHome(home)
	libRoot := VerifiedLibraryRoot(resolvedHome)

	res := &LibraryPromoteResult{
		ModuleHashes: map[string]string{},
		Axioms:       []string{},
	}
	fail := func(err error) (*LibraryPromoteResult, error) {
		res.Error = err.Error()
		res.ElapsedMs = time.Since(start).Milliseconds()
		return res, err
	}
	if len(specs) == 0 {
		return fail(errors.New("vade: PromoteLibraryBatch requires at least one module spec"))
	}

	// Step 1: Strict module name, purity, and import validation for every spec.
	type validatedSpec struct {
		name       string
		source     string
		deps       []string
		decls      []string
		receiptRef string
	}
	newSpecs := make([]validatedSpec, 0, len(specs))
	newByName := make(map[string]validatedSpec, len(specs))
	for _, spec := range specs {
		modName := strings.TrimSpace(spec.Name)
		if err := vlValidateModuleName(modName); err != nil {
			return fail(err)
		}
		strippedSrc, newDeps, err := vlValidateModuleSource(spec.Source)
		if err != nil {
			return fail(fmt.Errorf("vade: module %s rejected: %w", modName, err))
		}
		decls := vlExtractPublicDecls(strippedSrc)
		if len(decls) == 0 {
			return fail(fmt.Errorf("vade: module %s declares no public theorem, lemma, or def", modName))
		}
		vs := validatedSpec{
			name:       modName,
			source:     spec.Source,
			deps:       newDeps,
			decls:      decls,
			receiptRef: spec.ReceiptRef,
		}
		newSpecs = append(newSpecs, vs)
		newByName[modName] = vs
	}
	res.ModuleName = newSpecs[len(newSpecs)-1].name

	// Step 2: If an active library exists, verify its integrity FIRST (fail closed).
	parentHash := ""
	existingModules := map[string]string{}
	existingReceipts := []string{}

	currentLink := filepath.Join(libRoot, "current")
	if _, lerr := os.Lstat(currentLink); lerr == nil {
		status, verr := VerifyActiveLibrary(resolvedHome)
		if verr != nil || !status.Intact || !status.LedgerIntact {
			if verr == nil {
				verr = errors.New("active library integrity check failed")
			}
			return fail(fmt.Errorf("vade: refusing promotion onto tampered active library: %w", verr))
		}
		parentHash = status.ActiveLibraryHash
		existingReceipts = append(existingReceipts, status.ReceiptRefs...)
		activeNoetherLibDir := filepath.Join(libRoot, "versions", parentHash, "NoetherLib")
		for _, existingMod := range status.ModuleNames {
			srcBytes, rerr := os.ReadFile(filepath.Join(activeNoetherLibDir, existingMod+".lean"))
			if rerr != nil {
				return fail(fmt.Errorf("vade: read active module %s: %w", existingMod, rerr))
			}
			existingModules[existingMod] = string(srcBytes)
		}
	} else if !os.IsNotExist(lerr) {
		return fail(fmt.Errorf("vade: lstat current link: %w", lerr))
	} else {
		// Even when uninitialized, fail closed if an existing ledger is tampered.
		if _, intact, _, lverr := vlVerifyLedger(libRoot); lverr != nil || !intact {
			if lverr == nil {
				lverr = errors.New("ledger integrity check failed")
			}
			return fail(fmt.Errorf("vade: refusing promotion onto tampered ledger: %w", lverr))
		}
	}
	res.ParentHash = parentHash

	// Prepare staging directory on the same filesystem as versions/.
	stagingParent := filepath.Join(libRoot, ".staging")
	if err := os.MkdirAll(stagingParent, 0o755); err != nil {
		return fail(fmt.Errorf("vade: create staging parent: %w", err))
	}
	stageDir, err := os.MkdirTemp(stagingParent, "stage-*")
	if err != nil {
		return fail(fmt.Errorf("vade: create staging dir: %w", err))
	}
	defer os.RemoveAll(stageDir)

	versionStageDir := filepath.Join(stageDir, "version")
	stageLibDir := filepath.Join(versionStageDir, "NoetherLib")
	stageOleanDir := filepath.Join(versionStageDir, "olean")
	stageOleanLibDir := filepath.Join(stageOleanDir, "NoetherLib")
	if err := os.MkdirAll(stageLibDir, 0o755); err != nil {
		return fail(fmt.Errorf("vade: create staged NoetherLib dir: %w", err))
	}
	if err := os.MkdirAll(stageOleanLibDir, 0o755); err != nil {
		return fail(fmt.Errorf("vade: create staged olean dir: %w", err))
	}

	// Step 3: Populate staged modules and topologically sort by NoetherLib.<Dep>.
	allSources := make(map[string]string, len(existingModules)+len(newByName))
	allDeps := make(map[string][]string, len(existingModules)+len(newByName))
	for k, v := range existingModules {
		allSources[k] = v
	}
	for k, vs := range newByName {
		allSources[k] = vs.source
	}

	for name, src := range allSources {
		if err := vlValidateModuleName(name); err != nil {
			return fail(err)
		}
		var deps []string
		if vs, ok := newByName[name]; ok {
			deps = vs.deps
		} else {
			_, d, verr := vlValidateModuleSource(src)
			if verr != nil {
				return fail(fmt.Errorf("vade: existing module %s failed purity re-check: %w", name, verr))
			}
			deps = d
		}
		allDeps[name] = deps
		modPath := filepath.Join(stageLibDir, name+".lean")
		if err := os.WriteFile(modPath, []byte(src), 0o644); err != nil {
			return fail(fmt.Errorf("vade: stage module %s: %w", name, err))
		}
	}

	topoOrder, err := vlTopoSortModules(allDeps)
	if err != nil {
		return fail(fmt.Errorf("vade: module dependency order failed: %w", err))
	}

	// Step 4: Cold Lean 4.37.1 rebuild of every module ONCE + cold axiom audit.
	leanBin, err := vlResolveLeanBin(opts.LeanBin)
	if err != nil {
		return fail(err)
	}
	timeout := opts.Timeout
	if timeout <= 0 {
		timeout = vlDefaultPromoteTimeout
	}

	leanPathParts := []string{stageOleanDir}
	lakeDir := strings.TrimSpace(opts.LakeDir)
	substrateManifestHash := ""
	leanToolchain := ""
	if lakeDir != "" {
		if info, serr := os.Stat(lakeDir); serr == nil && info.IsDir() {
			if idx, ierr := BuildDeclarationIndex(lakeDir); ierr == nil {
				substrateManifestHash = idx.ManifestHash
				leanToolchain = idx.LeanToolchain
			}
			subOlean := filepath.Join(lakeDir, ".lake", "build", "lib", "lean")
			if sinfo, serr := os.Stat(subOlean); serr == nil && sinfo.IsDir() {
				leanPathParts = append(leanPathParts, subOlean)
			}
		}
	}
	if leanToolchain == "" {
		leanToolchain = csDetectToolchainID(ctx, leanBin)
	}
	leanPath := strings.Join(leanPathParts, string(os.PathListSeparator))
	cleanEnv := vlCleanLeanEnv(leanBin, stageDir, leanPath)

	for _, mod := range topoOrder {
		srcPath := filepath.Join(stageLibDir, mod+".lean")
		oleanPath := filepath.Join(stageOleanLibDir, mod+".olean")
		args := []string{"-R", versionStageDir, "-o", oleanPath, srcPath}
		outBytes, runErr := runSubprocessWithTimeout(ctx, timeout, leanBin, args, nil, cleanEnv)
		out := strings.TrimSpace(string(outBytes))
		if runErr != nil {
			return fail(fmt.Errorf("vade: cold lean build failed for %s: %w\n%s", mod, runErr, out))
		}
		if err := vlCheckLeanOutputClean(out); err != nil {
			return fail(fmt.Errorf("vade: cold lean build output rejected for %s: %w", mod, err))
		}
		if _, serr := os.Stat(oleanPath); serr != nil {
			return fail(fmt.Errorf("vade: missing compiled olean for %s: %w", mod, serr))
		}
	}

	// Cold axiom audit for every declared theorem/lemma/def across all new specs.
	axiomSet := map[string]bool{}
	for _, mod := range topoOrder {
		vs, ok := newByName[mod]
		if !ok {
			continue
		}
		modAxioms, aerr := vlAuditModuleAxioms(ctx, timeout, leanBin, cleanEnv, mod, vs.decls)
		if aerr != nil {
			return fail(fmt.Errorf("vade: cold axiom audit failed for %s: %w", mod, aerr))
		}
		for _, ax := range modAxioms {
			axiomSet[ax] = true
		}
	}
	axioms := make([]string, 0, len(axiomSet))
	for ax := range axiomSet {
		axioms = append(axioms, ax)
	}
	sort.Strings(axioms)

	// Step 5: Compute SHA-256 hashes, canonical LibraryHash, write manifest.json,
	// and persist into immutable versions/<library-hash>/.
	moduleHashes := make(map[string]string, len(topoOrder))
	oleanHashes := make(map[string]string, len(topoOrder))
	for _, mod := range topoOrder {
		mh, herr := vlHashFileSHA256(filepath.Join(stageLibDir, mod+".lean"))
		if herr != nil {
			return fail(herr)
		}
		oh, oerr := vlHashFileSHA256(filepath.Join(stageOleanLibDir, mod+".olean"))
		if oerr != nil {
			return fail(oerr)
		}
		moduleHashes[mod] = mh
		oleanHashes[mod] = oh
	}

	receiptRefs := existingReceipts
	for _, vs := range newSpecs {
		receiptRefs = vlMergeReceiptRefs(receiptRefs, vs.receiptRef)
	}
	manifest := LibraryVersionManifest{
		Schema:                vlManifestSchema,
		ParentHash:            parentHash,
		LeanToolchain:         leanToolchain,
		SubstrateManifestHash: substrateManifestHash,
		ModuleHashes:          moduleHashes,
		OleanHashes:           oleanHashes,
		ReceiptRefs:           receiptRefs,
		CreatedAt:             time.Now().UTC().Format(time.RFC3339),
		OpenConjectureNote:    vlOpenConjectureNote,
	}
	libraryHash, err := vlComputeLibraryHash(&manifest)
	if err != nil {
		return fail(err)
	}
	manifest.LibraryHash = libraryHash

	manifestBytes, err := json.MarshalIndent(manifest, "", "  ")
	if err != nil {
		return fail(fmt.Errorf("vade: marshal version manifest: %w", err))
	}
	manifestPath := filepath.Join(versionStageDir, "manifest.json")
	if err := os.WriteFile(manifestPath, append(manifestBytes, '\n'), 0o444); err != nil {
		return fail(fmt.Errorf("vade: write version manifest: %w", err))
	}

	// Make staged module and olean files read-only (0o444) inside 0o755 dirs.
	for _, mod := range topoOrder {
		_ = os.Chmod(filepath.Join(stageLibDir, mod+".lean"), 0o444)
		_ = os.Chmod(filepath.Join(stageOleanLibDir, mod+".olean"), 0o444)
	}

	versionsRoot := filepath.Join(libRoot, "versions")
	if err := os.MkdirAll(versionsRoot, 0o755); err != nil {
		return fail(fmt.Errorf("vade: create versions dir: %w", err))
	}
	targetVersionDir := filepath.Join(versionsRoot, libraryHash)
	if _, serr := os.Stat(targetVersionDir); serr == nil {
		// Immutable: never overwrite an existing version; verify it instead.
		if _, verr := VerifyLibraryVersion(resolvedHome, libraryHash); verr != nil {
			return fail(fmt.Errorf("vade: existing version %s is tampered: %w", libraryHash, verr))
		}
	} else if os.IsNotExist(serr) {
		if err := os.Rename(versionStageDir, targetVersionDir); err != nil {
			return fail(fmt.Errorf("vade: persist immutable version %s: %w", libraryHash, err))
		}
	} else {
		return fail(fmt.Errorf("vade: stat target version dir: %w", serr))
	}

	res.Promoted = true
	res.LibraryHash = libraryHash
	res.ModuleHashes = vlCloneStringMap(moduleHashes)
	res.Axioms = axioms
	res.LeanToolchain = leanToolchain
	res.SubstrateManifestHash = substrateManifestHash
	res.VersionDir = targetVersionDir

	// Step 6: Human approval gate controls activation only (never bypasses verification).
	if opts.RequireHumanApproval && !opts.HumanApproved {
		res.Activated = false
		res.ApprovalRequired = true
		res.ElapsedMs = time.Since(start).Milliseconds()
		return res, nil
	}

	// Step 7: Atomic symlink swap current -> versions/<library-hash> and append
	// hash-chained PROMOTE entry to ledger.jsonl.
	if err := vlAtomicSwapCurrent(libRoot, libraryHash); err != nil {
		return fail(err)
	}
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:                "PROMOTE",
		LibraryHash:           libraryHash,
		ParentHash:            parentHash,
		ModuleHashes:          vlCloneStringMap(moduleHashes),
		ReceiptRefs:           vlCloneStrings(receiptRefs),
		LeanToolchain:         leanToolchain,
		SubstrateManifestHash: substrateManifestHash,
		Timestamp:             time.Now().UTC().Format(time.RFC3339),
		Approver:              strings.TrimSpace(opts.Approver),
		VerifierID:            strings.TrimSpace(opts.VerifierID),
	}); err != nil {
		return fail(err)
	}

	res.Activated = true
	res.ElapsedMs = time.Since(start).Milliseconds()
	return res, nil
}

// VerifyLibraryVersion verifies an immutable version directory under
// $NOETHER_HOME/library/versions/<libraryHash>/ by recomputing LibraryHash and
// checking every .lean and .olean file hash with fail-closed extra/missing file
// detection.
func VerifyLibraryVersion(home, libraryHash string) (*LibraryVersionManifest, error) {
	libraryHash = strings.TrimSpace(libraryHash)
	if !vlSHA256HexRe.MatchString(libraryHash) {
		return nil, fmt.Errorf("vade: invalid library hash %q", libraryHash)
	}
	libRoot := VerifiedLibraryRoot(home)
	versionDir := filepath.Join(libRoot, "versions", libraryHash)

	manifestBytes, err := os.ReadFile(filepath.Join(versionDir, "manifest.json"))
	if err != nil {
		return nil, fmt.Errorf("vade: read version manifest %s: %w", libraryHash, err)
	}
	var manifest LibraryVersionManifest
	if err := json.Unmarshal(manifestBytes, &manifest); err != nil {
		return nil, fmt.Errorf("vade: parse version manifest %s: %w", libraryHash, err)
	}
	if manifest.Schema != vlManifestSchema {
		return nil, fmt.Errorf("vade: unexpected manifest schema %q", manifest.Schema)
	}
	if manifest.LibraryHash != libraryHash {
		return nil, fmt.Errorf("vade: manifest library_hash %q does not match directory %q", manifest.LibraryHash, libraryHash)
	}
	recomputed, err := vlComputeLibraryHash(&manifest)
	if err != nil {
		return nil, err
	}
	if recomputed != libraryHash {
		return nil, fmt.Errorf("vade: recomputed library hash %q != manifest %q", recomputed, libraryHash)
	}
	if len(manifest.ModuleHashes) != len(manifest.OleanHashes) {
		return nil, fmt.Errorf("vade: module_hashes (%d) != olean_hashes (%d)", len(manifest.ModuleHashes), len(manifest.OleanHashes))
	}

	// Verify exact set of .lean files in NoetherLib/ and their SHA-256 digests.
	leanDir := filepath.Join(versionDir, "NoetherLib")
	if err := vlVerifyDirFileHashes(leanDir, ".lean", manifest.ModuleHashes); err != nil {
		return nil, fmt.Errorf("vade: verify NoetherLib sources for %s: %w", libraryHash, err)
	}

	// Verify exact set of .olean files in olean/NoetherLib/ and their SHA-256 digests.
	oleanDir := filepath.Join(versionDir, "olean", "NoetherLib")
	if err := vlVerifyDirFileHashes(oleanDir, ".olean", manifest.OleanHashes); err != nil {
		return nil, fmt.Errorf("vade: verify olean artifacts for %s: %w", libraryHash, err)
	}

	return &manifest, nil
}

// VerifyActiveLibrary verifies the active current symlink, its target immutable
// version directory, and the full SHA-256 hash chain of ledger.jsonl.
func VerifyActiveLibrary(home string) (*LibraryStatusReport, error) {
	resolvedHome := ResolveNoetherHome(home)
	libRoot := VerifiedLibraryRoot(resolvedHome)

	rep := &LibraryStatusReport{
		Home:         resolvedHome,
		LibraryRoot:  libRoot,
		ModuleNames:  []string{},
		ModuleHashes: map[string]string{},
		ReceiptRefs:  []string{},
	}

	ledgerCount, ledgerIntact, ledgerHead, ledgerErr := vlVerifyLedger(libRoot)
	rep.LedgerEntries = ledgerCount
	rep.LedgerIntact = ledgerIntact
	rep.LedgerHeadHash = ledgerHead

	currentLink := filepath.Join(libRoot, "current")
	info, lerr := os.Lstat(currentLink)
	if os.IsNotExist(lerr) {
		rep.Initialized = false
		if !ledgerIntact || ledgerErr != nil {
			rep.Intact = false
			if ledgerErr != nil {
				rep.Error = ledgerErr.Error()
				return rep, ledgerErr
			}
			rep.Error = "ledger integrity verification failed"
			return rep, errors.New(rep.Error)
		}
		rep.Intact = true
		return rep, nil
	}
	if lerr != nil {
		rep.Intact = false
		rep.Error = fmt.Sprintf("lstat current symlink: %v", lerr)
		return rep, lerr
	}

	rep.Initialized = true
	if info.Mode()&os.ModeSymlink == 0 {
		err := errors.New("vade: library current entry is not a symlink")
		rep.Intact = false
		rep.Error = err.Error()
		return rep, err
	}

	target, rerr := os.Readlink(currentLink)
	if rerr != nil {
		rep.Intact = false
		rep.Error = rerr.Error()
		return rep, rerr
	}
	activeHash, herr := vlParseCurrentSymlinkTarget(target)
	if herr != nil {
		rep.Intact = false
		rep.Error = herr.Error()
		return rep, herr
	}
	rep.ActiveLibraryHash = activeHash

	manifest, verr := VerifyLibraryVersion(resolvedHome, activeHash)
	if verr != nil {
		rep.Intact = false
		rep.Error = verr.Error()
		return rep, verr
	}

	names := vlSortedMapKeys(manifest.ModuleHashes)
	rep.ParentHash = manifest.ParentHash
	rep.ModuleCount = len(names)
	rep.ModuleNames = names
	rep.ModuleHashes = vlCloneStringMap(manifest.ModuleHashes)
	rep.LeanToolchain = manifest.LeanToolchain
	rep.SubstrateManifestHash = manifest.SubstrateManifestHash
	rep.ReceiptRefs = vlCloneStrings(manifest.ReceiptRefs)

	if ledgerErr != nil || !ledgerIntact || ledgerCount == 0 {
		if ledgerErr == nil {
			ledgerErr = errors.New("vade: active library ledger is missing or tampered")
		}
		rep.LedgerIntact = false
		rep.Intact = false
		rep.Error = ledgerErr.Error()
		return rep, ledgerErr
	}

	rep.Intact = true
	return rep, nil
}

// RollbackVerifiedLibrary verifies targetHash first (failing closed if tampered
// or missing), atomically swaps current -> versions/<targetHash>, appends a
// ROLLBACK provenance entry to ledger.jsonl, and returns the verified status.
func RollbackVerifiedLibrary(home, targetHash string) (*LibraryStatusReport, error) {
	resolvedHome := ResolveNoetherHome(home)
	libRoot := VerifiedLibraryRoot(resolvedHome)
	targetHash = strings.TrimSpace(targetHash)

	manifest, err := VerifyLibraryVersion(resolvedHome, targetHash)
	if err != nil {
		return nil, fmt.Errorf("vade: rollback target %q failed integrity verification: %w", targetHash, err)
	}
	if _, intact, _, lerr := vlVerifyLedger(libRoot); lerr != nil || !intact {
		if lerr == nil {
			lerr = errors.New("ledger integrity check failed")
		}
		return nil, fmt.Errorf("vade: refusing rollback onto tampered ledger: %w", lerr)
	}

	// Record previous active hash (if readable) without failing if the previous
	// active version itself was the tampered one we are rolling back from.
	prevHash := ""
	if target, rerr := os.Readlink(filepath.Join(libRoot, "current")); rerr == nil {
		if parsed, perr := vlParseCurrentSymlinkTarget(target); perr == nil {
			prevHash = parsed
		}
	}

	if err := vlAtomicSwapCurrent(libRoot, targetHash); err != nil {
		return nil, err
	}
	if err := vlAppendLedgerEntry(libRoot, LibraryLedgerEntry{
		Action:                "ROLLBACK",
		LibraryHash:           targetHash,
		ParentHash:            prevHash,
		ModuleHashes:          vlCloneStringMap(manifest.ModuleHashes),
		ReceiptRefs:           vlCloneStrings(manifest.ReceiptRefs),
		LeanToolchain:         manifest.LeanToolchain,
		SubstrateManifestHash: manifest.SubstrateManifestHash,
		Timestamp:             time.Now().UTC().Format(time.RFC3339),
	}); err != nil {
		return nil, err
	}

	return VerifyActiveLibrary(resolvedHome)
}

// ExportLibraryReleaseLock verifies the active library (failing closed if
// tampered), builds a reproducible LibraryReleaseLock with all 12 open
// conjectures strictly tagged OPEN_UNSOLVED, seals LockSHA256, and writes it to
// outPath when non-empty.
func ExportLibraryReleaseLock(home, outPath string) (*LibraryReleaseLock, error) {
	status, err := VerifyActiveLibrary(home)
	if err != nil || !status.Intact || !status.LedgerIntact {
		if err == nil {
			err = errors.New("active library failed integrity verification")
		}
		return nil, fmt.Errorf("vade: refusing to export release lock for unverified library: %w", err)
	}

	toolchain := status.LeanToolchain
	if toolchain == "" {
		toolchain = tcDefaultToolchainID
	}
	lock := &LibraryReleaseLock{
		Schema:                 vlLockSchema,
		ActiveLibraryHash:      status.ActiveLibraryHash,
		ParentHash:             status.ParentHash,
		ModuleHashes:           vlCloneStringMap(status.ModuleHashes),
		LeanToolchain:          toolchain,
		SubstrateManifestHash:  status.SubstrateManifestHash,
		ReceiptRefs:            vlCloneStrings(status.ReceiptRefs),
		OpenConjectureStatuses: guOpenConjectureStatuses(),
		GeneratedAt:            time.Now().UTC().Format(time.RFC3339),
	}
	sha, err := vlComputeLockSHA256(lock)
	if err != nil {
		return nil, err
	}
	lock.LockSHA256 = sha

	if strings.TrimSpace(outPath) != "" {
		if err := WriteLibraryReleaseLock(lock, outPath); err != nil {
			return nil, err
		}
	}
	return lock, nil
}

// BuildBaselineReleaseLock creates a reproducible substrate-baseline
// LibraryReleaseLock (suitable for repo-root library.lock.json before any
// runtime promotions) with all 12 open conjectures strictly OPEN_UNSOLVED.
func BuildBaselineReleaseLock(lakeDir, leanBin string) (*LibraryReleaseLock, error) {
	substrateHash := ""
	toolchain := ""
	lakeDir = strings.TrimSpace(lakeDir)
	if lakeDir != "" {
		if info, err := os.Stat(lakeDir); err == nil && info.IsDir() {
			idx, ierr := BuildDeclarationIndex(lakeDir)
			if ierr != nil {
				return nil, fmt.Errorf("vade: build substrate index for baseline lock: %w", ierr)
			}
			substrateHash = idx.ManifestHash
			toolchain = idx.LeanToolchain
		}
	}
	if toolchain == "" {
		if resolved, err := vlResolveLeanBin(leanBin); err == nil {
			toolchain = csDetectToolchainID(context.Background(), resolved)
		}
	}
	if toolchain == "" {
		toolchain = tcDefaultToolchainID
	}

	lock := &LibraryReleaseLock{
		Schema:                 vlLockSchema,
		ActiveLibraryHash:      "",
		ParentHash:             "",
		ModuleHashes:           map[string]string{},
		LeanToolchain:          toolchain,
		SubstrateManifestHash:  substrateHash,
		ReceiptRefs:            []string{},
		OpenConjectureStatuses: guOpenConjectureStatuses(),
		GeneratedAt:            time.Now().UTC().Format(time.RFC3339),
	}
	sha, err := vlComputeLockSHA256(lock)
	if err != nil {
		return nil, err
	}
	lock.LockSHA256 = sha
	return lock, nil
}

// WriteLibraryReleaseLock writes a sealed LibraryReleaseLock as canonical
// indented JSON to outPath.
func WriteLibraryReleaseLock(lock *LibraryReleaseLock, outPath string) error {
	if lock == nil {
		return errors.New("vade: release lock is nil")
	}
	if err := VerifyLibraryReleaseLock(lock); err != nil {
		return err
	}
	outPath = strings.TrimSpace(outPath)
	if outPath == "" {
		return errors.New("vade: release lock output path is empty")
	}
	if err := os.MkdirAll(filepath.Dir(outPath), 0o755); err != nil {
		return fmt.Errorf("vade: create release lock dir: %w", err)
	}
	raw, err := json.MarshalIndent(lock, "", "  ")
	if err != nil {
		return fmt.Errorf("vade: marshal release lock: %w", err)
	}
	if err := os.WriteFile(outPath, append(raw, '\n'), 0o644); err != nil {
		return fmt.Errorf("vade: write release lock %q: %w", outPath, err)
	}
	return nil
}

// VerifyLibraryReleaseLock verifies a LibraryReleaseLock's schema, LockSHA256,
// and strict 12/12 OPEN_UNSOLVED separation invariant.
func VerifyLibraryReleaseLock(lock *LibraryReleaseLock) error {
	if lock == nil {
		return errors.New("vade: release lock is nil")
	}
	if lock.Schema != vlLockSchema {
		return fmt.Errorf("vade: unexpected release lock schema %q", lock.Schema)
	}
	if len(lock.OpenConjectureStatuses) != len(guOpenConjectureOrder) {
		return fmt.Errorf("vade: release lock has %d open conjecture statuses, want %d", len(lock.OpenConjectureStatuses), len(guOpenConjectureOrder))
	}
	for _, id := range guOpenConjectureOrder {
		if lock.OpenConjectureStatuses[id] != guOpenUnsolvedStatus {
			return fmt.Errorf("vade: release lock conjecture %q status is %q, must be %q", id, lock.OpenConjectureStatuses[id], guOpenUnsolvedStatus)
		}
	}
	expected, err := vlComputeLockSHA256(lock)
	if err != nil {
		return err
	}
	if lock.LockSHA256 != expected {
		return fmt.Errorf("vade: release lock sha256 mismatch: got %q, want %q", lock.LockSHA256, expected)
	}
	return nil
}

// InspectVerifiedLibrary is a safe read-only inspector for grand-unify and
// status dashboards. It never mutates disk and always returns a non-nil report.
func InspectVerifiedLibrary(home string) *LibraryStatusReport {
	rep, err := VerifyActiveLibrary(home)
	if rep != nil {
		return rep
	}
	resolvedHome := ResolveNoetherHome(home)
	errMsg := ""
	if err != nil {
		errMsg = err.Error()
	}
	return &LibraryStatusReport{
		Home:         resolvedHome,
		LibraryRoot:  VerifiedLibraryRoot(resolvedHome),
		ModuleNames:  []string{},
		ModuleHashes: map[string]string{},
		ReceiptRefs:  []string{},
		Intact:       false,
		Error:        errMsg,
	}
}

// --- unexported vl* helpers ---

func vlValidateModuleName(name string) error {
	if !vlModuleNameRe.MatchString(name) {
		return fmt.Errorf("vade: invalid library module name %q (must match ^[A-Z][A-Za-z0-9_]{0,63}$)", name)
	}
	return nil
}

func vlStripLeanComments(src string) (string, error) {
	var b strings.Builder
	b.Grow(len(src))
	n := len(src)
	depth := 0
	inLine := false
	inString := false

	for i := 0; i < n; i++ {
		c := src[i]
		if inLine {
			if c == '\n' {
				inLine = false
				b.WriteByte('\n')
			}
			continue
		}
		if depth > 0 {
			if c == '/' && i+1 < n && src[i+1] == '-' {
				depth++
				i++
				continue
			}
			if c == '-' && i+1 < n && src[i+1] == '/' {
				depth--
				i++
				continue
			}
			if c == '\n' {
				b.WriteByte('\n')
			}
			continue
		}
		if inString {
			b.WriteByte(c)
			if c == '\\' && i+1 < n {
				i++
				b.WriteByte(src[i])
				continue
			}
			if c == '"' {
				inString = false
			}
			continue
		}
		if c == '-' && i+1 < n && src[i+1] == '-' {
			inLine = true
			i++
			continue
		}
		if c == '/' && i+1 < n && src[i+1] == '-' {
			depth++
			i++
			continue
		}
		if c == '"' {
			inString = true
		}
		b.WriteByte(c)
	}
	if depth != 0 {
		return "", errors.New("unterminated Lean block comment")
	}
	return b.String(), nil
}

func vlValidateModuleSource(src string) (string, []string, error) {
	if strings.TrimSpace(src) == "" {
		return "", nil, errors.New("empty Lean module source")
	}
	for i := 0; i < len(src); i++ {
		b := src[i]
		if b < 0x20 && b != '\t' && b != '\n' && b != '\r' {
			return "", nil, fmt.Errorf("forbidden control character 0x%02x in module source", b)
		}
	}
	stripped, err := vlStripLeanComments(src)
	if err != nil {
		return "", nil, err
	}
	if m := vlForbiddenTokenRe.FindString(stripped); m != "" {
		return "", nil, fmt.Errorf("forbidden Lean token %q", m)
	}
	for _, bad := range []string{"#exit", "Lean.ofReduceBool", "Lean.trustCompiler", "@[extern", "@[implemented_by"} {
		if strings.Contains(stripped, bad) {
			return "", nil, fmt.Errorf("forbidden Lean construct %q", bad)
		}
	}

	depSet := map[string]bool{}
	scanner := bufio.NewScanner(strings.NewReader(stripped))
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "import ") || strings.HasPrefix(line, "import\t") {
			fields := strings.Fields(line)
			if len(fields) < 2 {
				return "", nil, fmt.Errorf("malformed import statement %q", line)
			}
			for _, target := range fields[1:] {
				switch {
				case strings.HasPrefix(target, "NoetherLib."):
					depMod := strings.TrimPrefix(target, "NoetherLib.")
					if err := vlValidateModuleName(depMod); err != nil {
						return "", nil, fmt.Errorf("invalid NoetherLib import %q: %w", target, err)
					}
					depSet[depMod] = true
				case target == "NoetherSubstrate":
					// Allowed pinned substrate root import.
				case strings.HasPrefix(target, "NoetherSubstrate."):
					subMod := strings.TrimPrefix(target, "NoetherSubstrate.")
					if err := vlValidateModuleName(subMod); err != nil {
						return "", nil, fmt.Errorf("invalid NoetherSubstrate import %q: %w", target, err)
					}
				default:
					return "", nil, fmt.Errorf("untrusted import %q (only NoetherLib.<Mod> and NoetherSubstrate.<Mod> allowed)", target)
				}
			}
		}
	}
	if err := scanner.Err(); err != nil {
		return "", nil, err
	}
	return stripped, vlSortedBoolMapKeys(depSet), nil
}

func vlExtractPublicDecls(stripped string) []string {
	type nsFrame struct {
		parts []string
	}
	var stack []nsFrame
	var decls []string
	seen := map[string]bool{}

	currentPrefix := func() string {
		var all []string
		for _, f := range stack {
			all = append(all, f.parts...)
		}
		return strings.Join(all, ".")
	}

	scanner := bufio.NewScanner(strings.NewReader(stripped))
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		if m := vlNamespaceRe.FindStringSubmatch(line); m != nil {
			stack = append(stack, nsFrame{parts: strings.Split(m[1], ".")})
			continue
		}
		if m := vlEndNamespaceRe.FindStringSubmatch(line); m != nil {
			if len(stack) > 0 {
				stack = stack[:len(stack)-1]
			}
			continue
		}
		if m := vlDeclRe.FindStringSubmatch(line); m != nil {
			vis := m[1]
			name := m[3]
			if vis == "private" {
				continue
			}
			full := name
			if pfx := currentPrefix(); pfx != "" {
				full = pfx + "." + name
			}
			if !seen[full] {
				seen[full] = true
				decls = append(decls, full)
			}
		}
	}
	return decls
}

func vlTopoSortModules(deps map[string][]string) ([]string, error) {
	inDegree := make(map[string]int, len(deps))
	dependents := make(map[string][]string, len(deps))

	for mod := range deps {
		inDegree[mod] = 0
	}
	for mod, modDeps := range deps {
		for _, dep := range modDeps {
			if dep == mod {
				return nil, fmt.Errorf("self-dependency cycle on module %s", mod)
			}
			if _, ok := deps[dep]; !ok {
				return nil, fmt.Errorf("module %s imports unknown NoetherLib module %s", mod, dep)
			}
			inDegree[mod]++
			dependents[dep] = append(dependents[dep], mod)
		}
	}

	ready := make([]string, 0, len(deps))
	for mod, deg := range inDegree {
		if deg == 0 {
			ready = append(ready, mod)
		}
	}
	sort.Strings(ready)

	order := make([]string, 0, len(deps))
	for len(ready) > 0 {
		cur := ready[0]
		ready = ready[1:]
		order = append(order, cur)

		nexts := dependents[cur]
		sort.Strings(nexts)
		for _, nxt := range nexts {
			inDegree[nxt]--
			if inDegree[nxt] == 0 {
				ready = append(ready, nxt)
				sort.Strings(ready)
			}
		}
	}

	if len(order) != len(deps) {
		return nil, errors.New("cyclic dependency detected among NoetherLib modules")
	}
	return order, nil
}

func vlResolveLeanBin(leanBin string) (string, error) {
	bin := strings.TrimSpace(leanBin)
	if bin == "" {
		bin = "lean"
	}
	resolved, err := exec.LookPath(bin)
	if err != nil {
		return "", fmt.Errorf("lean_not_available: %w", err)
	}
	return resolved, nil
}

func vlCleanLeanEnv(leanBin, stageDir, leanPath string) []string {
	pathVal := "/usr/bin:/bin"
	if dir := filepath.Dir(leanBin); dir != "" && dir != "." {
		pathVal = dir + string(os.PathListSeparator) + pathVal
	}
	homeVal := strings.TrimSpace(os.Getenv("HOME"))
	if homeVal == "" {
		if uh, err := os.UserHomeDir(); err == nil && strings.TrimSpace(uh) != "" {
			homeVal = uh
		} else {
			homeVal = stageDir
		}
	}
	env := []string{
		"PATH=" + pathVal,
		"HOME=" + homeVal,
		"LEAN_PATH=" + leanPath,
	}
	if elanHome := strings.TrimSpace(os.Getenv("ELAN_HOME")); elanHome != "" {
		env = append(env, "ELAN_HOME="+elanHome)
	}
	if elanTC := strings.TrimSpace(os.Getenv("ELAN_TOOLCHAIN")); elanTC != "" {
		env = append(env, "ELAN_TOOLCHAIN="+elanTC)
	}
	return env
}

func vlCheckLeanOutputClean(out string) error {
	for _, bad := range []string{"error:", "warning:", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"} {
		if strings.Contains(out, bad) {
			return fmt.Errorf("rejected Lean output containing %q:\n%s", bad, out)
		}
	}
	return nil
}

func vlAuditModuleAxioms(ctx context.Context, timeout time.Duration, leanBin string, cleanEnv []string, modName string, decls []string) ([]string, error) {
	var auditBuf bytes.Buffer
	fmt.Fprintf(&auditBuf, "import NoetherLib.%s\n", modName)
	for _, d := range decls {
		if err := ValidateLeanQualifiedIdent(d); err != nil {
			return nil, fmt.Errorf("invalid declaration ident %q: %w", d, err)
		}
		fmt.Fprintf(&auditBuf, "#print axioms %s\n", d)
	}

	outBytes, runErr := runSubprocessWithTimeout(ctx, timeout, leanBin, []string{"--stdin"}, &auditBuf, cleanEnv)
	out := strings.TrimSpace(string(outBytes))
	if runErr != nil {
		return nil, fmt.Errorf("lean axiom audit failed: %w\n%s", runErr, out)
	}
	if err := vlCheckLeanOutputClean(out); err != nil {
		return nil, err
	}

	rawLines := strings.Split(strings.ReplaceAll(out, "\r\n", "\n"), "\n")
	lines := make([]string, 0, len(rawLines))
	for _, l := range rawLines {
		if trimmed := strings.TrimSpace(l); trimmed != "" {
			lines = append(lines, trimmed)
		}
	}
	if len(lines) != len(decls) {
		return nil, fmt.Errorf("expected %d axiom lines, got %d:\n%s", len(decls), len(lines), out)
	}

	axiomSet := map[string]bool{}
	for i, d := range decls {
		normLine, err := VerifyLeanAxiomOutput(lines[i], d)
		if err != nil {
			return nil, fmt.Errorf("declaration %s failed axiom verification: %w", d, err)
		}
		if idx := strings.Index(normLine, "["); idx >= 0 && strings.HasSuffix(normLine, "]") {
			inner := normLine[idx+1 : len(normLine)-1]
			for _, p := range strings.Split(inner, ",") {
				if ax := strings.TrimSpace(p); ax != "" {
					axiomSet[ax] = true
				}
			}
		}
	}
	return vlSortedBoolMapKeys(axiomSet), nil
}

func vlHashFileSHA256(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", fmt.Errorf("vade: open %q for sha256: %w", path, err)
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", fmt.Errorf("vade: hash %q: %w", path, err)
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func vlComputeLibraryHash(m *LibraryVersionManifest) (string, error) {
	type canonicalManifest struct {
		Schema                string            `json:"schema"`
		ParentHash            string            `json:"parent_hash"`
		LeanToolchain         string            `json:"lean_toolchain"`
		SubstrateManifestHash string            `json:"substrate_manifest_hash"`
		ModuleHashes          map[string]string `json:"module_hashes"`
		OleanHashes           map[string]string `json:"olean_hashes"`
		ReceiptRefs           []string          `json:"receipt_refs"`
		OpenConjectureNote    string            `json:"open_conjecture_note"`
	}
	c := canonicalManifest{
		Schema:                m.Schema,
		ParentHash:            m.ParentHash,
		LeanToolchain:         m.LeanToolchain,
		SubstrateManifestHash: m.SubstrateManifestHash,
		ModuleHashes:          vlCloneStringMap(m.ModuleHashes),
		OleanHashes:           vlCloneStringMap(m.OleanHashes),
		ReceiptRefs:           vlCloneStrings(m.ReceiptRefs),
		OpenConjectureNote:    m.OpenConjectureNote,
	}
	raw, err := json.Marshal(c)
	if err != nil {
		return "", fmt.Errorf("vade: marshal canonical library manifest: %w", err)
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func vlComputeLedgerEntryHash(e LibraryLedgerEntry) (string, error) {
	e.EntryHash = ""
	raw, err := json.Marshal(e)
	if err != nil {
		return "", fmt.Errorf("vade: marshal ledger entry: %w", err)
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func vlComputeLockSHA256(lock *LibraryReleaseLock) (string, error) {
	cp := *lock
	cp.LockSHA256 = ""
	raw, err := json.Marshal(cp)
	if err != nil {
		return "", fmt.Errorf("vade: marshal canonical release lock: %w", err)
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func vlVerifyDirFileHashes(dir, ext string, expected map[string]string) error {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return err
	}
	seen := make(map[string]bool, len(expected))
	for _, ent := range entries {
		if ent.IsDir() {
			return fmt.Errorf("unexpected subdirectory %q in %q", ent.Name(), dir)
		}
		name := ent.Name()
		if !strings.HasSuffix(name, ext) {
			return fmt.Errorf("unexpected file %q in %q", name, dir)
		}
		mod := strings.TrimSuffix(name, ext)
		wantHash, ok := expected[mod]
		if !ok {
			return fmt.Errorf("untracked file %q in %q", name, dir)
		}
		gotHash, herr := vlHashFileSHA256(filepath.Join(dir, name))
		if herr != nil {
			return herr
		}
		if gotHash != wantHash {
			return fmt.Errorf("tampered file %q: sha256 %s != expected %s", name, gotHash, wantHash)
		}
		seen[mod] = true
	}
	for mod := range expected {
		if !seen[mod] {
			return fmt.Errorf("missing expected file %s%s in %q", mod, ext, dir)
		}
	}
	return nil
}

func vlParseCurrentSymlinkTarget(target string) (string, error) {
	clean := filepath.ToSlash(filepath.Clean(target))
	if !strings.HasPrefix(clean, "versions/") {
		return "", fmt.Errorf("vade: current symlink target %q escapes versions/", target)
	}
	hash := strings.TrimPrefix(clean, "versions/")
	if !vlSHA256HexRe.MatchString(hash) {
		return "", fmt.Errorf("vade: current symlink target %q has invalid library hash", target)
	}
	return hash, nil
}

func vlAtomicSwapCurrent(libRoot, libraryHash string) error {
	if err := os.MkdirAll(libRoot, 0o755); err != nil {
		return fmt.Errorf("vade: create library root: %w", err)
	}
	relTarget := filepath.Join("versions", libraryHash)
	tmpLink := filepath.Join(libRoot, fmt.Sprintf(".current.tmp.%d.%d", os.Getpid(), time.Now().UnixNano()))
	if err := os.Symlink(relTarget, tmpLink); err != nil {
		return fmt.Errorf("vade: create temp current symlink: %w", err)
	}
	currentLink := filepath.Join(libRoot, "current")
	if err := os.Rename(tmpLink, currentLink); err != nil {
		_ = os.Remove(tmpLink)
		return fmt.Errorf("vade: atomically swap current symlink: %w", err)
	}
	return nil
}

func vlVerifyLedger(libRoot string) (int, bool, string, error) {
	ledgerPath := filepath.Join(libRoot, "ledger.jsonl")
	f, err := os.Open(ledgerPath)
	if os.IsNotExist(err) {
		return 0, true, "", nil
	}
	if err != nil {
		return 0, false, "", fmt.Errorf("vade: open library ledger: %w", err)
	}
	defer f.Close()

	prevHash := vlGenesisPrevHash
	count := 0
	scanner := bufio.NewScanner(f)
	scanner.Buffer(make([]byte, 0, 64*1024), 4*1024*1024)
	for scanner.Scan() {
		line := strings.TrimSpace(scanner.Text())
		if line == "" {
			continue
		}
		var entry LibraryLedgerEntry
		if uerr := json.Unmarshal([]byte(line), &entry); uerr != nil {
			return count, false, prevHash, fmt.Errorf("vade: parse ledger line %d: %w", count+1, uerr)
		}
		count++
		if entry.Seq != count {
			return count, false, prevHash, fmt.Errorf("vade: ledger seq mismatch at line %d: got %d", count, entry.Seq)
		}
		switch entry.Action {
		case "PROMOTE", "ROLLBACK", "LOCK":
		default:
			return count, false, prevHash, fmt.Errorf("vade: unknown ledger action %q at seq %d", entry.Action, entry.Seq)
		}
		if entry.PrevHash != prevHash {
			return count, false, prevHash, fmt.Errorf("vade: ledger prev_hash broken at seq %d", entry.Seq)
		}
		expectedHash, herr := vlComputeLedgerEntryHash(entry)
		if herr != nil {
			return count, false, prevHash, herr
		}
		if entry.EntryHash != expectedHash {
			return count, false, prevHash, fmt.Errorf("vade: ledger entry_hash tampered at seq %d", entry.Seq)
		}
		if err := verifyLibraryLedgerEntrySignature(entry); err != nil {
			return count, false, prevHash, fmt.Errorf("vade: ledger signature invalid at seq %d: %w", entry.Seq, err)
		}
		prevHash = entry.EntryHash
	}
	if serr := scanner.Err(); serr != nil {
		return count, false, prevHash, fmt.Errorf("vade: scan library ledger: %w", serr)
	}
	if count == 0 {
		return 0, true, "", nil
	}
	return count, true, prevHash, nil
}

func vlAppendLedgerEntry(libRoot string, entry LibraryLedgerEntry) error {
	count, intact, head, err := vlVerifyLedger(libRoot)
	if err != nil || !intact {
		if err == nil {
			err = errors.New("ledger integrity check failed")
		}
		return fmt.Errorf("vade: refusing to append to tampered ledger: %w", err)
	}
	entry.Seq = count + 1
	if count == 0 {
		entry.PrevHash = vlGenesisPrevHash
	} else {
		entry.PrevHash = head
	}
	if err := maybeSignLibraryLedgerEntry(libRoot, &entry); err != nil {
		return fmt.Errorf("vade: sign ledger entry: %w", err)
	}
	hash, err := vlComputeLedgerEntryHash(entry)
	if err != nil {
		return err
	}
	entry.EntryHash = hash

	raw, err := json.Marshal(entry)
	if err != nil {
		return fmt.Errorf("vade: marshal ledger entry: %w", err)
	}
	ledgerPath := filepath.Join(libRoot, "ledger.jsonl")
	f, err := os.OpenFile(ledgerPath, os.O_CREATE|os.O_APPEND|os.O_WRONLY, 0o644)
	if err != nil {
		return fmt.Errorf("vade: open ledger for append: %w", err)
	}
	defer f.Close()
	if _, err := f.Write(append(raw, '\n')); err != nil {
		return fmt.Errorf("vade: append ledger entry: %w", err)
	}
	return nil
}

func vlMergeReceiptRefs(existing []string, added string) []string {
	set := map[string]bool{}
	for _, r := range existing {
		if t := strings.TrimSpace(r); t != "" {
			set[t] = true
		}
	}
	if t := strings.TrimSpace(added); t != "" {
		set[t] = true
	}
	return vlSortedBoolMapKeys(set)
}

func vlCloneStringMap(m map[string]string) map[string]string {
	out := make(map[string]string, len(m))
	for k, v := range m {
		out[k] = v
	}
	return out
}

func vlCloneStrings(in []string) []string {
	out := make([]string, len(in))
	copy(out, in)
	return out
}

func vlSortedMapKeys(m map[string]string) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}

func vlSortedBoolMapKeys(m map[string]bool) []string {
	keys := make([]string, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	return keys
}
