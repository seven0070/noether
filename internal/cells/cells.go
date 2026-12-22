package cells

import (
	"fmt"
	"sort"
	"strings"
	"sync"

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
	ID       string        `json:"id"`
	Kind     string        `json:"kind"` // const, let, fn, theorem, stmt, diag
	Name     string        `json:"name"`
	Line     int           `json:"line"`
	Col      int           `json:"col"`
	Deps     []string      `json:"deps,omitempty"`
	Status   kernel.Status `json:"status"`
	Code     string        `json:"error_code,omitempty"`
	Message  string        `json:"message,omitempty"`
	Hint     string        `json:"hint,omitempty"`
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
}

// Analyze builds the atomic symbol cell mesh for a .noe file, runs monotone
// status propagation across dependency edges, and attaches learned ledger hints.
func Analyze(file string) (MeshReport, error) {
	sha := ledger.FileSHA256(file)
	rep := MeshReport{
		File:          file,
		SourceSHA256:  sha,
		OverallStatus: kernel.StatusChecked,
	}

	g, lbag := loader.Load(file)
	if lbag != nil && lbag.HasErrors() {
		rep.OverallStatus = kernel.StatusRefuted
		for i, d := range lbag.Items {
			rep.Cells = append(rep.Cells, Cell{
				ID:      fmt.Sprintf("diag_%d", i+1),
				Kind:    "diag",
				Name:    d.Code,
				Line:    d.Span.Line,
				Col:     d.Span.Col,
				Status:  kernel.StatusRefuted,
				Code:    d.Code,
				Message: d.Message,
				Hint:    d.Hint,
			})
		}
		rep.TotalCells = len(rep.Cells)
		rep.RefutedCells = len(rep.Cells)
		rep.LearnedHints = recallHints(file, sha)
		return rep, nil
	}

	_, tbag := types.CheckProgram(g, types.Options{Strict: false})

	var entryFile *ast.File
	for _, name := range g.Order {
		if m := g.Modules[name]; m != nil && m.File != nil {
			entryFile = m.File
		}
	}
	if entryFile == nil {
		return rep, fmt.Errorf("cells: no parsed AST for %q", file)
	}

	// Build one deterministic micro-cell per top-level item.
	rawCells := make([]Cell, 0, len(entryFile.Items))
	nameToID := make(map[string]string)
	for i, item := range entryFile.Items {
		c := cellFromNode(i+1, item)
		rawCells = append(rawCells, c)
		if c.Name != "" {
			nameToID[c.Name] = c.ID
		}
	}

	// Map diagnostics from type/dimension/contract checker onto exact cells by line.
	diagsByLine := make(map[int][]diag.Diagnostic)
	if tbag != nil {
		for _, d := range tbag.Items {
			diagsByLine[d.Span.Line] = append(diagsByLine[d.Span.Line], d)
		}
	}

	// Concurrent, deterministic per-cell evaluation (each cell writes only to its own slot).
	var wg sync.WaitGroup
	wg.Add(len(rawCells))
	for idx := range rawCells {
		go func(i int) {
			defer wg.Done()
			c := &rawCells[i]
			if ds, ok := diagsByLine[c.Line]; ok {
				for _, d := range ds {
					if d.Severity == "error" || d.Severity == "" {
						c.Status = kernel.StatusRefuted
						c.Code = d.Code
						c.Message = d.Message
						c.Hint = d.Hint
						break
					}
				}
			}
			// Deduplicate and sort dependency names for canonical output.
			if len(c.Deps) > 1 {
				sort.Strings(c.Deps)
				c.Deps = compactStrings(c.Deps)
			}
		}(idx)
	}
	wg.Wait()

	// Monotone fixed-point propagation along dependency edges:
	// if symbol A depends on B and B is weaker (e.g. REFUTED), A inherits via Combine.
	cellIdx := make(map[string]int, len(rawCells))
	for i, c := range rawCells {
		if c.Name != "" {
			cellIdx[c.Name] = i
		}
	}
	for iter := 0; iter < len(rawCells)+1; iter++ {
		changed := false
		for i := range rawCells {
			for _, dep := range rawCells[i].Deps {
				if j, ok := cellIdx[dep]; ok && j != i {
					joined := rawCells[i].Status.Combine(rawCells[j].Status)
					if joined != rawCells[i].Status {
						rawCells[i].Status = joined
						if rawCells[i].Hint == "" && rawCells[j].Status == kernel.StatusRefuted {
							rawCells[i].Hint = fmt.Sprintf("depends on refuted symbol %q (line %d)", dep, rawCells[j].Line)
						}
						changed = true
					}
				}
			}
		}
		if !changed {
			break
		}
	}

	overall := kernel.StatusChecked
	if len(rawCells) > 0 {
		overall = rawCells[0].Status
	}
	refuted := 0
	for _, c := range rawCells {
		overall = overall.Combine(c.Status)
		if c.Status == kernel.StatusRefuted {
			refuted++
		}
	}

	rep.Cells = rawCells
	rep.TotalCells = len(rawCells)
	rep.RefutedCells = refuted
	rep.OverallStatus = overall
	rep.LearnedHints = recallHints(file, sha)
	return rep, nil
}

func cellFromNode(idx int, n ast.Node) Cell {
	sp := n.GetSpan()
	c := Cell{
		ID:     fmt.Sprintf("cell_%d", idx),
		Line:   sp.Line,
		Col:    sp.Col,
		Status: kernel.StatusChecked,
	}
	switch x := n.(type) {
	case *ast.ConstDecl:
		c.Kind, c.Name = "const", x.Name
		collectExprDeps(x.Value, &c.Deps)
	case *ast.LetDecl:
		c.Kind, c.Name = "let", x.Name
		collectExprDeps(x.Value, &c.Deps)
	case *ast.FnDecl:
		c.Kind, c.Name = "fn", x.Name
		collectBlockDeps(x.Body, &c.Deps)
	case *ast.TheoremDecl:
		c.Kind, c.Name = "theorem", x.Name
		c.Status = kernel.StatusProved
		collectExprDeps(x.Requires, &c.Deps)
		collectExprDeps(x.Body, &c.Deps)
	case *ast.ExprStmt:
		c.Kind, c.Name = "stmt", fmt.Sprintf("expr@L%d", sp.Line)
		collectExprDeps(x.Expr, &c.Deps)
	default:
		c.Kind, c.Name = "item", fmt.Sprintf("node@L%d", sp.Line)
	}
	return c
}

func collectBlockDeps(b *ast.Block, deps *[]string) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		switch s := st.(type) {
		case *ast.LetDecl:
			collectExprDeps(s.Value, deps)
		case *ast.AssignStmt:
			collectExprDeps(s.Target, deps)
			collectExprDeps(s.Value, deps)
		case *ast.ReturnStmt:
			collectExprDeps(s.Value, deps)
		case *ast.ExprStmt:
			collectExprDeps(s.Expr, deps)
		case *ast.WhileStmt:
			collectExprDeps(s.Cond, deps)
			collectBlockDeps(s.Body, deps)
		}
	}
	collectExprDeps(b.Tail, deps)
}

func collectExprDeps(e ast.Expr, deps *[]string) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *ast.IdentExpr:
		*deps = append(*deps, x.Name)
	case *ast.UnaryExpr:
		collectExprDeps(x.Operand, deps)
	case *ast.BinaryExpr:
		collectExprDeps(x.Left, deps)
		collectExprDeps(x.Right, deps)
	case *ast.CallExpr:
		collectExprDeps(x.Callee, deps)
		for _, a := range x.Args {
			collectExprDeps(a, deps)
		}
	case *ast.IfExpr:
		collectExprDeps(x.Cond, deps)
		collectBlockDeps(x.Then, deps)
		if b, ok := x.Else.(*ast.Block); ok {
			collectBlockDeps(b, deps)
		} else if ie, ok := x.Else.(*ast.IfExpr); ok {
			collectExprDeps(ie, deps)
		}
	}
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
	fmt.Fprintf(&b, "Noether Atomic Symbol Mesh: %s (overall=%s, cells=%d, refuted=%d)\n",
		r.File, r.OverallStatus, r.TotalCells, r.RefutedCells)
	for _, c := range r.Cells {
		fmt.Fprintf(&b, "  [%s] %-7s %-18s L%d:C%d", c.Status, c.Kind, c.Name, c.Line, c.Col)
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
	for _, h := range r.LearnedHints {
		fmt.Fprintf(&b, "  learned: %s\n", h)
	}
	return b.String()
}
