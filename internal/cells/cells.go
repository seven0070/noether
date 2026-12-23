// Package cells implements the Level 7 Atomic Symbol Cell Mesh: one deterministic
// micro-verifier per top-level declaration, a real symbol dependency graph built by
// walking identifier references in each cell's AST, topological wave ordering,
// monotone status propagation, and incremental re-verification keyed by a
// normalized-AST content hash.
//
// The package only reads the AST/loader/types/kernel packages; it is outside the
// trusted computing base and uses the standard library only.
package cells

import (
	"fmt"
	"os"
	"sort"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/ledger"
	"noether/internal/loader"
	"noether/internal/types"
)

// Cell is an atomic deterministic symbol micro-agent (Level 7) representing one
// declaration, theorem, or statement in a .noe file. Zero LLM inside.
type Cell struct {
	ID      string `json:"id"`
	Kind    string `json:"kind"` // const, let, fn, theorem, test, bench, type, dim, unit, sym, stmt, item, diag
	Name    string `json:"name"`
	Line    int    `json:"line"`
	Col     int    `json:"col"`
	EndLine int    `json:"end_line,omitempty"`
	// Deps are the NAMES of other top-level cells this cell references (resolved,
	// scope-aware, sorted, de-duplicated). Self references are excluded.
	Deps []string `json:"deps,omitempty"`
	// Wave is the topological wave: 0 = depends on no other cell, otherwise
	// 1 + max(wave of its dependencies). Members of a dependency cycle share a wave.
	Wave   int           `json:"wave"`
	Status kernel.Status `json:"status"`
	// BaseStatus is the cell's own status before monotone propagation.
	BaseStatus kernel.Status `json:"base_status,omitempty"`
	Code       string        `json:"error_code,omitempty"`
	Message    string        `json:"message,omitempty"`
	Hint       string        `json:"hint,omitempty"`
	// ContentHash is sha256 over the normalized (pretty-printed) AST of the cell,
	// insensitive to whitespace, comments and source position.
	ContentHash string `json:"content_hash,omitempty"`
	// Key identifies the cell across snapshots (kind+name+occurrence, or kind+hash for statements).
	Key  string   `json:"key,omitempty"`
	Defs []string `json:"defs,omitempty"` // symbols this cell defines
	Refs []string `json:"refs,omitempty"` // free identifiers this cell reads (unresolved superset of Deps)
}

// MeshReport is the deterministic fixed-point state of all symbol cells in a .noe file.
type MeshReport struct {
	File          string        `json:"file"`
	SourceSHA256  string        `json:"source_sha256"`
	OverallStatus kernel.Status `json:"overall_status"`
	TotalCells    int           `json:"total_cells"`
	RefutedCells  int           `json:"refuted_cells"`
	Cells         []Cell        `json:"cells"`
	LearnedHints  []string      `json:"learned_hints,omitempty"`

	// Waves lists cell names per topological wave (dependencies before dependents).
	Waves [][]string `json:"waves,omitempty"`
	// ContextHash covers module/import headers and every global-context declaration.
	ContextHash string `json:"context_hash,omitempty"`
	// Parsed is true when the file parsed and cells carry hashes (a usable snapshot).
	Parsed bool `json:"parsed"`

	// Incremental re-verification bookkeeping (see AnalyzeIncremental).
	Incremental bool     `json:"incremental,omitempty"`
	DirtyCells  []string `json:"dirty_cells,omitempty"`  // names re-checked this run
	ReusedCells []string `json:"reused_cells,omitempty"` // names whose cached status was reused
	// FullRecheck is true when reuse was not possible (no snapshot, context/import
	// change, reordering); FullRecheckReason says why.
	FullRecheck       bool   `json:"full_recheck,omitempty"`
	FullRecheckReason string `json:"full_recheck_reason,omitempty"`
	// CheckerRuns counts type-checker invocations; CheckedCells counts cells that
	// were actually fed to the checker (dirty cells plus their dependency prelude).
	CheckerRuns  int `json:"checker_runs"`
	CheckedCells int `json:"checked_cells"`
	// LateDirty counts cells the optional cross-check found stale although they
	// were predicted clean (must be 0 if dependency tracking is sound).
	LateDirty int `json:"late_dirty,omitempty"`
}

// Snapshot is the persistable state needed to re-verify incrementally.
type Snapshot struct {
	Version      int    `json:"version"`
	File         string `json:"file"`
	SourceSHA256 string `json:"source_sha256"`
	ContextHash  string `json:"context_hash"`
	Parsed       bool   `json:"parsed"`
	Cells        []Cell `json:"cells"`
}

const snapshotVersion = 1

// Snapshot captures the report for later AnalyzeIncremental calls.
func (r MeshReport) Snapshot() *Snapshot {
	s := &Snapshot{Version: snapshotVersion, File: r.File, SourceSHA256: r.SourceSHA256, ContextHash: r.ContextHash, Parsed: r.Parsed}
	s.Cells = make([]Cell, len(r.Cells))
	copy(s.Cells, r.Cells)
	return s
}

// IncrementalOptions tunes AnalyzeIncremental.
type IncrementalOptions struct {
	// CrossCheck additionally runs the whole-program checker and reconciles every
	// reused cell against it (LateDirty counts disagreements). Slower; used by tests
	// and by callers that want belt-and-braces.
	CrossCheck bool
}

// Analyze builds the atomic symbol cell mesh for a .noe file, runs monotone
// status propagation across dependency edges, and attaches learned ledger hints.
func Analyze(file string) (MeshReport, error) {
	data, err := os.ReadFile(file)
	if err != nil {
		// Preserve the loader's diagnostic for unreadable/missing files.
		_, lbag := loader.Load(file)
		rep := MeshReport{File: file, OverallStatus: kernel.StatusRefuted}
		if lbag != nil {
			rep.fillDiagCells(lbag.Items)
		}
		return rep, nil
	}
	return analyze(file, string(data), nil, IncrementalOptions{})
}

// AnalyzeIncremental re-verifies newSource against a previous snapshot. Only
// cells whose normalized-AST ContentHash changed, plus every cell that
// transitively depends on a changed cell (DirtyCells), are re-checked; every
// other cell reuses its cached status (ReusedCells). Monotone Combine
// propagation is re-run over the whole graph, so a single REFUTED cell still
// dominates the overall status. With prev == nil it performs a full analysis.
// Changes to type/dim/unit/sym declarations, imports, or cell order cannot be
// tracked through identifiers and conservatively invalidate every cell.
func AnalyzeIncremental(prev *Snapshot, file string, newSource []byte, opts ...IncrementalOptions) (MeshReport, error) {
	var o IncrementalOptions
	if len(opts) > 0 {
		o = opts[0]
	}
	return analyze(file, string(newSource), prev, o)
}

func (rep *MeshReport) fillDiagCells(items []diag.Diagnostic) {
	for i, d := range items {
		rep.Cells = append(rep.Cells, Cell{
			ID:         fmt.Sprintf("diag_%d", i+1),
			Kind:       "diag",
			Name:       d.Code,
			Line:       d.Span.Line,
			Col:        d.Span.Col,
			Status:     kernel.StatusRefuted,
			BaseStatus: kernel.StatusRefuted,
			Code:       d.Code,
			Message:    d.Message,
			Hint:       d.Hint,
		})
	}
	rep.TotalCells = len(rep.Cells)
	rep.RefutedCells = len(rep.Cells)
}

func isErrDiag(d diag.Diagnostic) bool { return d.Severity == "error" || d.Severity == "" }

func analyze(file, src string, prev *Snapshot, opts IncrementalOptions) (MeshReport, error) {
	sha := hashText(src)
	rep := MeshReport{
		File:          file,
		SourceSHA256:  sha,
		OverallStatus: kernel.StatusChecked,
		Incremental:   prev != nil,
	}

	g, lbag := loader.LoadFromSource(file, src, loader.LoadOptions{})
	if lbag != nil && lbag.HasErrors() {
		rep.OverallStatus = kernel.StatusRefuted
		rep.fillDiagCells(lbag.Items)
		rep.FullRecheck, rep.FullRecheckReason = true, "source does not parse/load"
		rep.LearnedHints = recallHints(file, sha)
		return rep, nil
	}
	var entryFile *ast.File
	if m := g.Modules[file]; m != nil && m.File != nil {
		entryFile = m.File
	} else {
		for _, name := range g.Order {
			if m := g.Modules[name]; m != nil && m.File != nil {
				entryFile = m.File
			}
		}
	}
	if entryFile == nil {
		return rep, fmt.Errorf("cells: no parsed AST for %q", file)
	}
	rep.Parsed = true
	totalLines := strings.Count(src, "\n") + 1

	// ---- 1. one atomic cell per top-level item -------------------------------
	cs := make([]Cell, 0, len(entryFile.Items))
	for i, item := range entryFile.Items {
		cs = append(cs, cellFromNode(i+1, item))
	}
	for i := range cs {
		cs[i].EndLine = cs[i].Line
		if i+1 < len(cs) {
			if nl := cs[i+1].Line - 1; nl > cs[i].Line {
				cs[i].EndLine = nl
			}
		} else if totalLines > cs[i].Line {
			cs[i].EndLine = totalLines
		}
	}
	assignKeys(cs)
	rep.ContextHash = contextHash(entryFile, cs)
	hasImports := len(entryFile.Imports) > 0 || len(g.Order) > 1

	// ---- 2. dependency graph, SCCs, waves ---------------------------------------
	gr := buildGraph(cs)
	for i := range cs {
		cs[i].Wave = gr.waveOf[i]
		names := map[string]struct{}{}
		for _, d := range gr.deps[i] {
			names[cs[d].Name] = struct{}{}
		}
		cs[i].Deps = sortedKeys(names)
	}

	// ---- 3. what must be re-checked ---------------------------------------------
	dirty, matched, all, reason := computeDirty(prev, cs, rep.ContextHash, hasImports, gr)
	rep.FullRecheck = all && prev != nil
	if rep.FullRecheck {
		rep.FullRecheckReason = reason
	}

	// Reuse cached results for clean cells.
	for i := range cs {
		if dirty[i] {
			cs[i].BaseStatus = baseFor(cs[i].Kind)
			continue
		}
		p := matched[i]
		cs[i].BaseStatus = p.BaseStatus
		cs[i].Code, cs[i].Message = p.Code, p.Message
		if p.Code != "" {
			cs[i].Hint = p.Hint
		}
	}

	// ---- 4. run the checker only as far as needed -----------------------------------
	var synthetic []diag.Diagnostic // diagnostics not attributable to any cell
	runChecker := len(dirty) > 0
	if prev != nil && !all && len(dirty) == 0 {
		// Nothing changed: carry over cell-less diagnostic cells from the snapshot.
		for _, pc := range prev.Cells {
			if pc.Kind == "diag" {
				synthetic = append(synthetic, diag.Diagnostic{Code: pc.Code, Severity: "error", Span: diag.Span{Line: pc.Line, Col: pc.Col}, Message: pc.Message, Hint: pc.Hint})
			}
		}
	}
	if runChecker {
		subset := dirty
		reduced := len(dirty) < len(cs) && canReduce(cs, gr)
		var diagCell func(line, col int) int
		var checkedCount int
		var ds []diag.Diagnostic
		if reduced {
			need := gr.dependenciesClosure(dirty)
			rsrc, ranges := reducedSource(src, entryFile, cs, need)
			rg, rbag := loader.LoadFromSource(file, rsrc, loader.LoadOptions{})
			if rbag != nil && rbag.HasErrors() {
				reduced = false // fall back to the whole program
			} else {
				_, tbag := types.CheckProgram(rg, types.Options{Strict: false})
				if tbag != nil {
					ds = tbag.Items
				}
				checkedCount = len(need)
				diagCell = func(line, col int) int { return ranges.owner(line) }
				rep.CheckerRuns++
			}
		}
		if !reduced {
			_, tbag := types.CheckProgram(g, types.Options{Strict: false})
			if tbag != nil {
				ds = tbag.Items
			}
			checkedCount = len(cs)
			diagCell = func(line, col int) int { return ownerOf(cs, line, col) }
			rep.CheckerRuns++
		}
		rep.CheckedCells = checkedCount
		synthetic = nil
		for _, d := range ds {
			if !isErrDiag(d) {
				continue
			}
			if len(g.Order) > 1 && d.Span.File != "" && d.Span.File != file {
				synthetic = append(synthetic, d)
				continue
			}
			i := diagCell(d.Span.Line, d.Span.Col)
			if i < 0 {
				synthetic = append(synthetic, d)
				continue
			}
			if !subset[i] {
				continue // prelude cell: unchanged and clean by construction
			}
			if cs[i].Code == "" {
				cs[i].BaseStatus = kernel.StatusRefuted
				cs[i].Code, cs[i].Message, cs[i].Hint = d.Code, d.Message, d.Hint
			}
		}
	}

	// ---- 5. optional whole-program cross-check of every reused cell --------------------
	if opts.CrossCheck && prev != nil {
		_, tbag := types.CheckProgram(g, types.Options{Strict: false})
		rep.CheckerRuns++
		full := make([]string, len(cs)) // first error "code|message" per cell
		if tbag != nil {
			for _, d := range tbag.Items {
				if !isErrDiag(d) {
					continue
				}
				if i := ownerOf(cs, d.Span.Line, d.Span.Col); i >= 0 && full[i] == "" {
					full[i] = d.Code + "|" + d.Message
					if !dirty[i] && cs[i].Code == "" {
						cs[i].BaseStatus = kernel.StatusRefuted
						cs[i].Code, cs[i].Message, cs[i].Hint = d.Code, d.Message, d.Hint
						dirty[i] = true
						rep.LateDirty++
					}
				}
			}
		}
		for i := range cs {
			if !dirty[i] && cs[i].Code != "" && full[i] == "" {
				cs[i].BaseStatus = baseFor(cs[i].Kind)
				cs[i].Code, cs[i].Message, cs[i].Hint = "", "", ""
				dirty[i] = true
				rep.LateDirty++
			}
		}
	}

	// ---- 6. monotone propagation along the dependency graph ---------------------------
	gr.propagate(cs)

	for i, d := range synthetic {
		cs = append(cs, Cell{
			ID:         fmt.Sprintf("diag_%d", i+1),
			Kind:       "diag",
			Name:       d.Code,
			Line:       d.Span.Line,
			Col:        d.Span.Col,
			Status:     kernel.StatusRefuted,
			BaseStatus: kernel.StatusRefuted,
			Code:       d.Code,
			Message:    d.Message,
			Hint:       d.Hint,
		})
	}

	overall := kernel.StatusChecked
	if len(cs) > 0 {
		overall = cs[0].Status
	}
	refuted := 0
	for _, c := range cs {
		overall = overall.Combine(c.Status)
		if c.Status == kernel.StatusRefuted {
			refuted++
		}
	}

	n := len(entryFile.Items)
	for i := 0; i < n; i++ {
		if dirty[i] {
			rep.DirtyCells = append(rep.DirtyCells, cs[i].Name)
		} else {
			rep.ReusedCells = append(rep.ReusedCells, cs[i].Name)
		}
	}
	for _, w := range gr.waves {
		var names []string
		for _, i := range w {
			names = append(names, cs[i].Name)
		}
		rep.Waves = append(rep.Waves, names)
	}

	rep.Cells = cs
	rep.TotalCells = len(cs)
	rep.RefutedCells = refuted
	rep.OverallStatus = overall
	rep.LearnedHints = recallHints(file, sha)
	return rep, nil
}

func baseFor(kind string) kernel.Status {
	if kind == "theorem" {
		return kernel.StatusProved
	}
	return kernel.StatusChecked
}

// ownerOf maps a source position to the cell whose line range contains it, or -1.
func ownerOf(cs []Cell, line, col int) int {
	for i := len(cs) - 1; i >= 0; i-- {
		c := cs[i]
		if c.Line < line || (c.Line == line && c.Col <= col) {
			if line <= c.EndLine || (line == c.Line) {
				return i
			}
			return -1
		}
	}
	return -1
}

// assignKeys gives every cell a snapshot-stable key.
func assignKeys(cs []Cell) {
	seen := map[string]int{}
	for i := range cs {
		var base string
		if cs[i].Kind == "stmt" || cs[i].Kind == "item" {
			base = cs[i].Kind + ":" + cs[i].ContentHash
		} else {
			base = cs[i].Kind + ":" + cs[i].Name
		}
		cs[i].Key = fmt.Sprintf("%s#%d", base, seen[base])
		seen[base]++
	}
}

func contextHash(f *ast.File, cs []Cell) string {
	var b strings.Builder
	b.WriteString("module=" + f.Module + "\n")
	for i := range f.Imports {
		b.WriteString(ast.PrintNode(&f.Imports[i]) + "\n")
	}
	for _, c := range cs {
		if isContextKind(c.Kind) {
			b.WriteString(c.Key + "=" + c.ContentHash + "\n")
		}
	}
	return hashText(b.String())
}

// canReduce reports whether per-cell source slicing is safe: no two cells share a
// line and no symbol is defined twice (shadowing/redefinition is order dependent).
func canReduce(cs []Cell, gr *depGraph) bool {
	defs := map[string]bool{}
	for i, c := range cs {
		if i > 0 && cs[i-1].EndLine >= c.Line {
			return false
		}
		for _, d := range c.Defs {
			if defs[d] {
				return false
			}
			defs[d] = true
		}
	}
	return true
}

type lineRanges []struct{ newStart, newEnd, cell int }

func (r lineRanges) owner(line int) int {
	for _, x := range r {
		if line >= x.newStart && line <= x.newEnd {
			return x.cell
		}
	}
	return -1
}

// reducedSource concatenates the header (everything before the first cell) and the
// source lines of the needed cells, returning the new line -> cell mapping.
func reducedSource(src string, f *ast.File, cs []Cell, need map[int]bool) (string, lineRanges) {
	lines := strings.Split(src, "\n")
	var out []string
	var ranges lineRanges
	if len(cs) > 0 && cs[0].Line > 1 {
		out = append(out, lines[:min(cs[0].Line-1, len(lines))]...)
	}
	for i, c := range cs {
		if !need[i] {
			continue
		}
		lo, hi := c.Line-1, min(c.EndLine, len(lines))
		if lo < 0 || lo >= hi {
			continue
		}
		start := len(out) + 1
		out = append(out, lines[lo:hi]...)
		ranges = append(ranges, struct{ newStart, newEnd, cell int }{start, len(out), i})
	}
	return strings.Join(out, "\n") + "\n", ranges
}

// computeDirty decides which cells must be re-checked. It returns the dirty set,
// for every clean cell its matching snapshot cell, and whether everything is dirty.
func computeDirty(prev *Snapshot, cs []Cell, ctxHash string, hasImports bool, gr *depGraph) (map[int]bool, map[int]*Cell, bool, string) {
	dirty := map[int]bool{}
	everything := func(reason string) (map[int]bool, map[int]*Cell, bool, string) {
		for i := range cs {
			dirty[i] = true
		}
		return dirty, nil, true, reason
	}
	switch {
	case prev == nil:
		return everything("no previous snapshot")
	case !prev.Parsed || prev.Version != snapshotVersion:
		return everything("previous snapshot unusable")
	case hasImports:
		return everything("imports present: imported modules are not tracked per cell")
	case prev.ContextHash != ctxHash:
		return everything("global context changed (module/import/type/dim/unit/sym declarations)")
	}
	prevByKey := map[string]*Cell{}
	var prevKeys []string
	for i := range prev.Cells {
		pc := &prev.Cells[i]
		if pc.Kind == "diag" {
			continue
		}
		prevByKey[pc.Key] = pc
		prevKeys = append(prevKeys, pc.Key)
	}
	// Relative order of the common cells must be unchanged (shadowing is order dependent).
	var common []string
	for _, c := range cs {
		if _, ok := prevByKey[c.Key]; ok {
			common = append(common, c.Key)
		}
	}
	var prevCommon []string
	curKeys := map[string]bool{}
	for _, c := range cs {
		curKeys[c.Key] = true
	}
	for _, k := range prevKeys {
		if curKeys[k] {
			prevCommon = append(prevCommon, k)
		}
	}
	if strings.Join(common, "\x00") != strings.Join(prevCommon, "\x00") {
		return everything("cells were reordered")
	}

	// Names whose set of defining cells (by content) changed.
	sigNew, sigPrev := map[string][]string{}, map[string][]string{}
	for _, c := range cs {
		for _, d := range c.Defs {
			sigNew[d] = append(sigNew[d], c.ContentHash)
		}
	}
	for i := range prev.Cells {
		pc := &prev.Cells[i]
		for _, d := range pc.Defs {
			sigPrev[d] = append(sigPrev[d], pc.ContentHash)
		}
	}
	changed := map[string]bool{}
	for name, h := range sigNew {
		sort.Strings(h)
		p := append([]string(nil), sigPrev[name]...)
		sort.Strings(p)
		if strings.Join(h, ",") != strings.Join(p, ",") {
			changed[name] = true
		}
	}
	for name := range sigPrev {
		if _, ok := sigNew[name]; !ok {
			changed[name] = true
		}
	}

	matched := map[int]*Cell{}
	seeds := map[int]bool{}
	for i, c := range cs {
		pc, ok := prevByKey[c.Key]
		if !ok || pc.ContentHash != c.ContentHash {
			seeds[i] = true
			continue
		}
		touched := false
		for _, r := range c.Refs {
			if changed[r] {
				touched = true
				break
			}
		}
		if touched {
			seeds[i] = true
			continue
		}
		matched[i] = pc
	}
	dirty = gr.dependentsClosure(seeds)
	for i := range matched {
		if dirty[i] {
			delete(matched, i)
		}
	}
	return dirty, matched, false, ""
}

func compactStrings(in []string) []string {
	out := in[:0]
	for _, s := range in {
		if len(out) == 0 || out[len(out)-1] != s {
			out = append(out, s)
		}
	}
	return out
}

func recallHints(file, sha string) []string {
	lp := ledger.Path()
	if lp == "" {
		return nil
	}
	matches, err := ledger.Recall(lp, file, sha)
	if err != nil || len(matches) == 0 {
		return nil
	}
	var hints []string
	seen := make(map[string]bool)
	for i := len(matches) - 1; i >= 0 && len(hints) < 3; i-- {
		m := matches[i]
		msg := fmt.Sprintf("prior %s -> %s (%.1fms)", m.Move, m.Status, m.ElapsedMs)
		if m.ErrorCode != "" {
			msg += fmt.Sprintf(" [%s: %s]", m.ErrorCode, m.Hint)
		}
		if !seen[msg] {
			seen[msg] = true
			hints = append(hints, msg)
		}
	}
	return hints
}

// Format renders a concise human-readable cell mesh table.
func Format(r MeshReport) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Noether Atomic Symbol Mesh: %s (overall=%s, cells=%d, refuted=%d, waves=%d)\n",
		r.File, r.OverallStatus, r.TotalCells, r.RefutedCells, len(r.Waves))
	for _, c := range r.Cells {
		fmt.Fprintf(&b, "  [%s] %-7s %-18s L%d:C%d", c.Status, c.Kind, c.Name, c.Line, c.Col)
		if c.Kind != "diag" {
			fmt.Fprintf(&b, " wave=%d", c.Wave)
		}
		if len(c.Deps) > 0 {
			fmt.Fprintf(&b, " deps=%v", c.Deps)
		}
		if c.Code != "" {
			fmt.Fprintf(&b, " error=%s", c.Code)
		}
		if c.Hint != "" {
			fmt.Fprintf(&b, " hint=%q", c.Hint)
		}
		b.WriteByte('\n')
	}
	if r.Incremental {
		fmt.Fprintf(&b, "  incremental: dirty=%v reused=%v full_recheck=%v\n", r.DirtyCells, r.ReusedCells, r.FullRecheck)
	}
	for _, h := range r.LearnedHints {
		fmt.Fprintf(&b, "  learned: %s\n", h)
	}
	return b.String()
}
