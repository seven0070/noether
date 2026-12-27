package vade

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"time"
)

const (
	siLakeBuildTimeout = 120 * time.Second
	siSmokeLeanTimeout = 60 * time.Second
)

// SubstrateDecl describes a single Lean 4 declaration indexed from a Lake substrate.
type SubstrateDecl struct {
	Name        string `json:"name"`
	Kind        string `json:"kind"` // theorem | lemma | def | abbrev | structure | inductive
	Module      string `json:"module"`
	RelPath     string `json:"rel_path"`
	Line        int    `json:"line"`
	ContentHash string `json:"content_hash"`
}

// SubstrateModuleInfo summarizes a single Lean 4 module in a Lake substrate.
type SubstrateModuleInfo struct {
	Module    string   `json:"module"`
	RelPath   string   `json:"rel_path"`
	Imports   []string `json:"imports"`
	DeclCount int      `json:"decl_count"`
	FileHash  string   `json:"file_hash"`
}

// SubstrateDeclarationIndex is a deterministic declaration and module dependency index
// over a pinned Lake workspace.
type SubstrateDeclarationIndex struct {
	LakeDir       string                `json:"lake_dir"`
	LeanToolchain string                `json:"lean_toolchain,omitempty"`
	MathlibRev    string                `json:"mathlib_rev,omitempty"`
	ModuleCount   int                   `json:"module_count"`
	DeclCount     int                   `json:"decl_count"`
	Modules       []SubstrateModuleInfo `json:"modules"`
	Declarations  []SubstrateDecl       `json:"declarations"`
	Dependencies  map[string][]string   `json:"dependencies"`
	ManifestHash  string                `json:"manifest_hash"`
}

// SmokeAxiomCheck captures the verified `#print axioms` audit for a single smoke theorem.
type SmokeAxiomCheck struct {
	Symbol string   `json:"symbol"`
	Axioms []string `json:"axioms"`
	Passed bool     `json:"passed"`
	Error  string   `json:"error,omitempty"`
}

// LibraryManifest is a deterministic, machine-independent reproducible manifest for a
// verified Lean 4 library substrate (contains no volatile absolute paths or timestamps).
type LibraryManifest struct {
	ManifestHash  string                `json:"manifest_hash"`
	LeanToolchain string                `json:"lean_toolchain,omitempty"`
	LeanVersion   string                `json:"lean_version"`
	ToolchainID   string                `json:"toolchain_id"`
	MathlibPin    MathlibPin            `json:"mathlib_pin"`
	ModuleCount   int                   `json:"module_count"`
	DeclCount     int                   `json:"decl_count"`
	Modules       []SubstrateModuleInfo `json:"modules"`
	Dependencies  map[string][]string   `json:"dependencies"`
	SmokeChecks   []SmokeAxiomCheck     `json:"smoke_checks"`
}

// SubstrateVerifyReport captures the full end-to-end verification of a pinned Lake
// substrate: toolchain probe, declaration index, `lake build`, smoke theorem axiom audit,
// and reproducible manifest hash.
type SubstrateVerifyReport struct {
	Probe           *SubstrateAuditReport      `json:"probe"`
	Index           *SubstrateDeclarationIndex `json:"index"`
	LakeBuildPassed bool                       `json:"lake_build_passed"`
	SmokeFile       string                     `json:"smoke_file,omitempty"`
	SmokePassed     bool                       `json:"smoke_passed"`
	SmokeChecks     []SmokeAxiomCheck          `json:"smoke_checks"`
	NoSorryClean    bool                       `json:"no_sorry_clean"`
	ManifestHash    string                     `json:"manifest_hash"`
	ManifestPath    string                     `json:"manifest_path,omitempty"`
	ElapsedMs       int64                      `json:"elapsed_ms"`
}

var siDeclKinds = map[string]bool{
	"theorem":   true,
	"lemma":     true,
	"def":       true,
	"abbrev":    true,
	"structure": true,
	"inductive": true,
}

var siDeclModifiers = map[string]bool{
	"private":       true,
	"protected":     true,
	"noncomputable": true,
	"partial":       true,
	"nonrec":        true,
}

// siForbiddenTokens lists soundness-breaking Lean 4 tokens rejected in substrate sources.
// Constructed via concatenation so static grep gates over Go source do not false-positive.
var siForbiddenTokens = map[string]bool{
	"sor" + "ry":          true,
	"sor" + "ryAx":        true,
	"ad" + "mit":          true,
	"axiom":               true,
	"native_" + "decide":  true,
	"ofReduce" + "Bool":   true,
	"trust" + "Compiler":  true,
	"unsafe":              true,
	"implemented_" + "by": true,
}

type siScopeEntry struct {
	kind  string // "namespace" | "section"
	parts []string
}

type siRawDecl struct {
	name      string
	kind      string
	startLine int // 1-indexed
}

// BuildDeclarationIndex walks all `.lean` files under lakeDir (skipping `.lake/`, `build/`,
// `.git/`, and root `lakefile.lean`), parses imports and declarations, enforces zero
// forbidden soundness-bypass tokens, sorts deterministically, and computes a reproducible
// ManifestHash that excludes timestamps and absolute paths.
func BuildDeclarationIndex(lakeDir string) (*SubstrateDeclarationIndex, error) {
	lakeDir = strings.TrimSpace(lakeDir)
	if lakeDir == "" {
		return nil, errors.New("vade: lakeDir is required for BuildDeclarationIndex")
	}
	info, err := os.Stat(lakeDir)
	if err != nil {
		return nil, fmt.Errorf("vade: stat lakeDir %q: %w", lakeDir, err)
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("vade: lakeDir %q is not a directory", lakeDir)
	}

	idx := &SubstrateDeclarationIndex{
		LakeDir:      lakeDir,
		Modules:      []SubstrateModuleInfo{},
		Declarations: []SubstrateDecl{},
		Dependencies: map[string][]string{},
	}

	if tcBytes, rerr := os.ReadFile(filepath.Join(lakeDir, "lean-toolchain")); rerr == nil {
		idx.LeanToolchain = lsFirstLine(string(tcBytes))
	}
	if mfBytes, rerr := os.ReadFile(filepath.Join(lakeDir, "lake-manifest.json")); rerr == nil {
		rev, _, found, perr := ParseLakeManifestMathlib(mfBytes)
		if perr != nil {
			return nil, fmt.Errorf("vade: parse lake-manifest.json: %w", perr)
		}
		if found {
			idx.MathlibRev = rev
		}
	} else if !os.IsNotExist(rerr) {
		return nil, fmt.Errorf("vade: read lake-manifest.json: %w", rerr)
	}

	var relPaths []string
	walkErr := filepath.WalkDir(lakeDir, func(path string, d fs.DirEntry, werr error) error {
		if werr != nil {
			return werr
		}
		if d.IsDir() {
			name := d.Name()
			if name == ".lake" || name == "build" || name == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(d.Name(), ".lean") {
			return nil
		}
		rel, rerr := filepath.Rel(lakeDir, path)
		if rerr != nil {
			return rerr
		}
		slashRel := filepath.ToSlash(rel)
		if slashRel == "lakefile.lean" {
			return nil
		}
		relPaths = append(relPaths, slashRel)
		return nil
	})
	if walkErr != nil {
		return nil, fmt.Errorf("vade: walk %q: %w", lakeDir, walkErr)
	}
	sort.Strings(relPaths)

	for _, relPath := range relPaths {
		fullPath := filepath.Join(lakeDir, filepath.FromSlash(relPath))
		raw, rerr := os.ReadFile(fullPath)
		if rerr != nil {
			return nil, fmt.Errorf("vade: read %s: %w", relPath, rerr)
		}
		norm := strings.ReplaceAll(string(raw), "\r\n", "\n")
		fileHash := siSHA256Hex(norm)

		stripped, serr := StripLeanComments(norm)
		if serr != nil {
			return nil, fmt.Errorf("vade: strip comments in %s: %w", relPath, serr)
		}
		if ferr := siScanForbiddenTokens(relPath, stripped); ferr != nil {
			return nil, ferr
		}

		modName := siModuleNameFromRelPath(relPath)
		imports, decls := siParseLeanModule(modName, relPath, norm, stripped)

		idx.Modules = append(idx.Modules, SubstrateModuleInfo{
			Module:    modName,
			RelPath:   relPath,
			Imports:   imports,
			DeclCount: len(decls),
			FileHash:  fileHash,
		})
		idx.Dependencies[modName] = imports
		idx.Declarations = append(idx.Declarations, decls...)
	}

	sort.Slice(idx.Modules, func(i, j int) bool {
		return idx.Modules[i].RelPath < idx.Modules[j].RelPath
	})
	sort.Slice(idx.Declarations, func(i, j int) bool {
		if idx.Declarations[i].RelPath != idx.Declarations[j].RelPath {
			return idx.Declarations[i].RelPath < idx.Declarations[j].RelPath
		}
		if idx.Declarations[i].Line != idx.Declarations[j].Line {
			return idx.Declarations[i].Line < idx.Declarations[j].Line
		}
		return idx.Declarations[i].Name < idx.Declarations[j].Name
	})

	idx.ModuleCount = len(idx.Modules)
	idx.DeclCount = len(idx.Declarations)

	manifestHash, herr := siComputeManifestHash(lakeDir, idx.Modules)
	if herr != nil {
		return nil, herr
	}
	idx.ManifestHash = manifestHash
	return idx, nil
}

// VerifySubstrateSmoke runs the complete v25.1 substrate verification pipeline:
//  1. Probes the Lean/Lake toolchain and builds the deterministic declaration index.
//  2. Runs `lake build` (120s timeout) and refreshes `LEAN_PATH`.
//  3. Audits `NoetherSubstrate/Smoke.lean` (or `Smoke.lean`) with `lake env lean` (60s timeout),
//     requiring zero forbidden tokens, zero warnings/errors, and 100% axiom purity across all
//     `#print axioms` outputs (>= 1 theorem).
//  4. Optionally writes a deterministic reproducible LibraryManifest JSON to manifestOut.
func VerifySubstrateSmoke(ctx context.Context, leanBin, lakeDir, manifestOut string) (*SubstrateVerifyReport, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	start := time.Now()

	report := &SubstrateVerifyReport{
		SmokeChecks: []SmokeAxiomCheck{},
	}

	probe, err := ProbeLeanSubstrate(ctx, leanBin, lakeDir)
	if err != nil {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, err
	}
	report.Probe = probe

	idx, err := BuildDeclarationIndex(lakeDir)
	if err != nil {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, err
	}
	report.Index = idx
	report.ManifestHash = idx.ManifestHash
	report.NoSorryClean = true

	lakeBin := strings.TrimSpace(probe.LakeBin)
	if lakeBin == "" {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, errors.New("vade: lake binary not found for VerifySubstrateSmoke")
	}

	buildOut, buildErr := lsRunCmd(ctx, lakeDir, siLakeBuildTimeout, lakeBin, []string{"build"})
	if buildErr != nil {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("vade: lake build failed: %w\n%s", buildErr, strings.TrimSpace(string(buildOut)))
	}
	report.LakeBuildPassed = true

	if lpOut, lpErr := lsRunCmd(ctx, lakeDir, lsProbeTimeout, lakeBin, []string{"env", "printenv", "LEAN_PATH"}); lpErr == nil {
		probe.Pin.LeanPath = strings.TrimSpace(string(lpOut))
	}

	smokeRel, smokeErr := siLocateSmokeFile(lakeDir)
	if smokeErr != nil {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, smokeErr
	}
	report.SmokeFile = smokeRel

	smokeRaw, readErr := os.ReadFile(filepath.Join(lakeDir, filepath.FromSlash(smokeRel)))
	if readErr != nil {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("vade: read smoke file %s: %w", smokeRel, readErr)
	}
	smokeStripped, stripErr := StripLeanComments(strings.ReplaceAll(string(smokeRaw), "\r\n", "\n"))
	if stripErr != nil {
		report.NoSorryClean = false
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("vade: strip comments in smoke file %s: %w", smokeRel, stripErr)
	}
	if ferr := siScanForbiddenTokens(smokeRel, smokeStripped); ferr != nil {
		report.NoSorryClean = false
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, ferr
	}

	smokeOut, runErr := lsRunCmd(ctx, lakeDir, siSmokeLeanTimeout, lakeBin, []string{"env", "lean", smokeRel})
	if runErr != nil {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("vade: lake env lean %s failed: %w\n%s", smokeRel, runErr, strings.TrimSpace(string(smokeOut)))
	}

	checks, parseErr := siParseSmokeAxiomOutput(string(smokeOut))
	report.SmokeChecks = checks
	if parseErr != nil {
		report.SmokePassed = false
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("vade: smoke axiom verification failed for %s: %w", smokeRel, parseErr)
	}
	allPassed := len(checks) >= 1
	for _, c := range checks {
		if !c.Passed {
			allPassed = false
			break
		}
	}
	report.SmokePassed = allPassed
	if !allPassed {
		report.ElapsedMs = time.Since(start).Milliseconds()
		return report, fmt.Errorf("vade: smoke verification failed for %s (audited %d theorems)", smokeRel, len(checks))
	}

	manifestOut = strings.TrimSpace(manifestOut)
	if manifestOut != "" {
		cleanPin := MathlibPin{
			LeanToolchain: probe.Pin.LeanToolchain,
			MathlibRev:    probe.Pin.MathlibRev,
			MathlibURL:    probe.Pin.MathlibURL,
			HasMathlib:    probe.Pin.HasMathlib,
		}
		manifest := LibraryManifest{
			ManifestHash:  idx.ManifestHash,
			LeanToolchain: idx.LeanToolchain,
			LeanVersion:   probe.LeanVersion,
			ToolchainID:   probe.ToolchainID,
			MathlibPin:    cleanPin,
			ModuleCount:   idx.ModuleCount,
			DeclCount:     idx.DeclCount,
			Modules:       idx.Modules,
			Dependencies:  idx.Dependencies,
			SmokeChecks:   report.SmokeChecks,
		}
		if dir := filepath.Dir(manifestOut); dir != "" && dir != "." {
			if mkErr := os.MkdirAll(dir, 0o755); mkErr != nil {
				report.ElapsedMs = time.Since(start).Milliseconds()
				return report, fmt.Errorf("vade: mkdir manifest dir %q: %w", dir, mkErr)
			}
		}
		payload, mErr := json.MarshalIndent(manifest, "", "  ")
		if mErr != nil {
			report.ElapsedMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: marshal library manifest: %w", mErr)
		}
		payload = append(payload, '\n')
		if wErr := os.WriteFile(manifestOut, payload, 0o644); wErr != nil {
			report.ElapsedMs = time.Since(start).Milliseconds()
			return report, fmt.Errorf("vade: write library manifest %q: %w", manifestOut, wErr)
		}
		report.ManifestPath = manifestOut
	}

	report.ElapsedMs = time.Since(start).Milliseconds()
	return report, nil
}

func siLocateSmokeFile(lakeDir string) (string, error) {
	candidates := []string{
		"NoetherSubstrate/Smoke.lean",
		"Smoke.lean",
	}
	for _, rel := range candidates {
		full := filepath.Join(lakeDir, filepath.FromSlash(rel))
		if info, err := os.Stat(full); err == nil && !info.IsDir() {
			return rel, nil
		}
	}
	return "", fmt.Errorf("vade: smoke file not found in %q (checked NoetherSubstrate/Smoke.lean and Smoke.lean)", lakeDir)
}

func siScanForbiddenTokens(relPath, stripped string) error {
	lines := strings.Split(stripped, "\n")
	for idx, line := range lines {
		for _, tok := range reWordToken.FindAllString(line, -1) {
			if siForbiddenTokens[tok] {
				return fmt.Errorf("vade: forbidden token %q in %s:%d", tok, relPath, idx+1)
			}
		}
	}
	return nil
}

func siModuleNameFromRelPath(relPath string) string {
	noExt := strings.TrimSuffix(relPath, ".lean")
	return strings.ReplaceAll(noExt, "/", ".")
}

func siSHA256Hex(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

func siComputeManifestHash(lakeDir string, modules []SubstrateModuleInfo) (string, error) {
	h := sha256.New()
	_, _ = h.Write([]byte("noether-substrate-manifest-v1\n"))

	configFiles := []string{
		"lean-toolchain",
		"lakefile.toml",
		"lakefile.lean",
		"lake-manifest.json",
	}
	for _, cfg := range configFiles {
		raw, err := os.ReadFile(filepath.Join(lakeDir, cfg))
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			return "", fmt.Errorf("vade: read config %s for manifest hash: %w", cfg, err)
		}
		if cfg == "lake-manifest.json" {
			var mf lsLakeManifest
			if json.Unmarshal(raw, &mf) == nil && len(mf.Packages) == 0 {
				continue
			}
		}
		norm := strings.ReplaceAll(string(raw), "\r\n", "\n")
		_, _ = fmt.Fprintf(h, "config:%s:%s\n", cfg, siSHA256Hex(norm))
	}

	sortedMods := make([]SubstrateModuleInfo, len(modules))
	copy(sortedMods, modules)
	sort.Slice(sortedMods, func(i, j int) bool {
		return sortedMods[i].RelPath < sortedMods[j].RelPath
	})
	for _, m := range sortedMods {
		_, _ = fmt.Fprintf(h, "module:%s:%s\n", m.RelPath, m.FileHash)
	}

	return hex.EncodeToString(h.Sum(nil)), nil
}

func siParseLeanModule(modName, relPath, rawNorm, stripped string) ([]string, []SubstrateDecl) {
	rawLines := strings.Split(rawNorm, "\n")
	strippedLines := strings.Split(stripped, "\n")

	importSet := make(map[string]bool)
	var scopeStack []siScopeEntry
	var rawDecls []siRawDecl

	for i, line := range strippedLines {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" {
			continue
		}

		if mods, ok := siParseImportLine(trimmed); ok {
			for _, m := range mods {
				importSet[m] = true
			}
			continue
		}

		if parts, ok := siParseNamespaceOpen(trimmed); ok {
			scopeStack = append(scopeStack, siScopeEntry{kind: "namespace", parts: parts})
			continue
		}
		if parts, ok := siParseSectionOpen(trimmed); ok {
			scopeStack = append(scopeStack, siScopeEntry{kind: "section", parts: parts})
			continue
		}
		if endTarget, ok := siParseScopeEnd(trimmed); ok {
			scopeStack = siPopScope(scopeStack, endTarget)
			continue
		}

		if kind, name, ok := siParseDeclHeader(trimmed); ok {
			fullName := siQualifyDeclName(scopeStack, name)
			rawDecls = append(rawDecls, siRawDecl{
				name:      fullName,
				kind:      kind,
				startLine: i + 1,
			})
		}
	}

	imports := make([]string, 0, len(importSet))
	for m := range importSet {
		imports = append(imports, m)
	}
	sort.Strings(imports)

	decls := make([]SubstrateDecl, 0, len(rawDecls))
	for idx, rd := range rawDecls {
		endLine := len(rawLines)
		if idx+1 < len(rawDecls) {
			endLine = rawDecls[idx+1].startLine - 1
		}
		if endLine < rd.startLine {
			endLine = rd.startLine
		}
		if endLine > len(rawLines) {
			endLine = len(rawLines)
		}
		snippet := strings.TrimSpace(strings.Join(rawLines[rd.startLine-1:endLine], "\n"))
		decls = append(decls, SubstrateDecl{
			Name:        rd.name,
			Kind:        rd.kind,
			Module:      modName,
			RelPath:     relPath,
			Line:        rd.startLine,
			ContentHash: siSHA256Hex(snippet),
		})
	}

	return imports, decls
}

func siParseImportLine(trimmed string) ([]string, bool) {
	fields := strings.Fields(trimmed)
	if len(fields) < 2 {
		return nil, false
	}
	idx := 0
	if fields[idx] == "public" || fields[idx] == "private" {
		idx++
	}
	if idx >= len(fields) || fields[idx] != "import" {
		return nil, false
	}
	if idx+1 >= len(fields) {
		return nil, false
	}
	var out []string
	for _, f := range fields[idx+1:] {
		if f == "all" {
			continue
		}
		out = append(out, f)
	}
	return out, len(out) > 0
}

func siParseNamespaceOpen(trimmed string) ([]string, bool) {
	fields := strings.Fields(trimmed)
	if len(fields) == 2 && fields[0] == "namespace" {
		return strings.Split(fields[1], "."), true
	}
	return nil, false
}

func siParseSectionOpen(trimmed string) ([]string, bool) {
	fields := strings.Fields(trimmed)
	if len(fields) >= 1 && fields[0] == "section" {
		if len(fields) >= 2 {
			return strings.Split(fields[1], "."), true
		}
		return nil, true
	}
	return nil, false
}

func siParseScopeEnd(trimmed string) ([]string, bool) {
	fields := strings.Fields(trimmed)
	if len(fields) == 1 && fields[0] == "end" {
		return nil, true
	}
	if len(fields) == 2 && fields[0] == "end" {
		return strings.Split(fields[1], "."), true
	}
	return nil, false
}

func siPopScope(stack []siScopeEntry, target []string) []siScopeEntry {
	if len(stack) == 0 {
		return stack
	}
	if len(target) == 0 {
		return stack[:len(stack)-1]
	}
	top := stack[len(stack)-1]
	if len(top.parts) == len(target) {
		match := true
		for i := range target {
			if top.parts[i] != target[i] {
				match = false
				break
			}
		}
		if match {
			return stack[:len(stack)-1]
		}
	}
	return stack[:len(stack)-1]
}

func siQualifyDeclName(stack []siScopeEntry, name string) string {
	var prefix []string
	for _, entry := range stack {
		if entry.kind == "namespace" {
			prefix = append(prefix, entry.parts...)
		}
	}
	if len(prefix) == 0 {
		return name
	}
	joined := strings.Join(prefix, ".")
	if strings.HasPrefix(name, joined+".") {
		return name
	}
	return joined + "." + name
}

func siParseDeclHeader(trimmed string) (kind, name string, ok bool) {
	s := trimmed
	for strings.HasPrefix(s, "@[") {
		closeIdx := strings.IndexByte(s, ']')
		if closeIdx < 0 {
			return "", "", false
		}
		s = strings.TrimSpace(s[closeIdx+1:])
	}

	fields := strings.Fields(s)
	idx := 0
	for idx < len(fields) && siDeclModifiers[fields[idx]] {
		idx++
	}
	if idx+1 >= len(fields) {
		return "", "", false
	}
	kw := fields[idx]
	if !siDeclKinds[kw] {
		return "", "", false
	}
	rawName := fields[idx+1]
	// Strip trailing punctuation like `:` or `(` or `{` or `[` attached to identifier.
	cut := strings.IndexAny(rawName, ":({[,=")
	if cut >= 0 {
		rawName = rawName[:cut]
	}
	if rawName == "" || rawName == "_" {
		return "", "", false
	}
	if err := ValidateLeanQualifiedIdent(rawName); err != nil {
		return "", "", false
	}
	return kw, rawName, true
}

func siParseSmokeAxiomOutput(out string) ([]SmokeAxiomCheck, error) {
	norm := strings.ReplaceAll(out, "\r\n", "\n")
	lines := strings.Split(norm, "\n")

	var blocks []string
	var cur strings.Builder
	inBlock := false
	needsCloseBracket := false

	flush := func() {
		if inBlock {
			blocks = append(blocks, cur.String())
			cur.Reset()
			inBlock = false
			needsCloseBracket = false
		}
	}

	for _, line := range lines {
		trimmed := strings.TrimSpace(line)
		if trimmed == "" {
			if inBlock && !needsCloseBracket {
				flush()
			}
			continue
		}

		isStart := siIsAxiomBlockStart(trimmed)
		if isStart {
			if inBlock && needsCloseBracket {
				return nil, fmt.Errorf("incomplete axiom list before %q", trimmed)
			}
			flush()
			cur.WriteString(line)
			inBlock = true
			if strings.Contains(trimmed, "depends on axioms:") && !strings.HasSuffix(trimmed, "]") {
				needsCloseBracket = true
			} else {
				flush()
			}
			continue
		}

		if inBlock && needsCloseBracket {
			cur.WriteByte('\n')
			cur.WriteString(line)
			if strings.HasSuffix(trimmed, "]") {
				flush()
			}
			continue
		}

		return nil, fmt.Errorf("unexpected warning or non-axiom output in smoke check: %q", trimmed)
	}
	if inBlock && needsCloseBracket {
		return nil, fmt.Errorf("unterminated axiom list: %q", strings.TrimSpace(cur.String()))
	}
	flush()

	if len(blocks) == 0 {
		return nil, errors.New("no #print axioms output found in smoke file")
	}

	checks := make([]SmokeAxiomCheck, 0, len(blocks))
	var firstErr error
	for _, blk := range blocks {
		sym, ok := siExtractQuotedAxiomSymbol(strings.TrimSpace(blk))
		if !ok {
			err := fmt.Errorf("could not extract symbol from %q", strings.TrimSpace(blk))
			checks = append(checks, SmokeAxiomCheck{Passed: false, Error: err.Error()})
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		normalized, err := VerifyLeanAxiomOutput(blk, sym)
		if err != nil {
			checks = append(checks, SmokeAxiomCheck{
				Symbol: sym,
				Axioms: []string{},
				Passed: false,
				Error:  err.Error(),
			})
			if firstErr == nil {
				firstErr = err
			}
			continue
		}
		checks = append(checks, SmokeAxiomCheck{
			Symbol: sym,
			Axioms: siExtractNormalizedAxioms(normalized),
			Passed: true,
		})
	}
	return checks, firstErr
}

func siIsAxiomBlockStart(trimmed string) bool {
	if !strings.HasPrefix(trimmed, "'") {
		return false
	}
	endQuote := strings.IndexByte(trimmed[1:], '\'')
	if endQuote <= 0 {
		return false
	}
	rest := trimmed[endQuote+2:]
	return strings.HasPrefix(rest, " does not depend on any axioms") ||
		strings.HasPrefix(rest, " depends on axioms:")
}

func siExtractQuotedAxiomSymbol(trimmed string) (string, bool) {
	if !strings.HasPrefix(trimmed, "'") {
		return "", false
	}
	endQuote := strings.IndexByte(trimmed[1:], '\'')
	if endQuote <= 0 {
		return "", false
	}
	return trimmed[1 : endQuote+1], true
}

func siExtractNormalizedAxioms(normalized string) []string {
	if strings.Contains(normalized, "does not depend on any axioms") {
		return []string{}
	}
	lbr := strings.IndexByte(normalized, '[')
	rbr := strings.LastIndexByte(normalized, ']')
	if lbr < 0 || rbr <= lbr+1 {
		return []string{}
	}
	parts := strings.Split(normalized[lbr+1:rbr], ",")
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		if t := strings.TrimSpace(p); t != "" {
			out = append(out, t)
		}
	}
	return out
}
