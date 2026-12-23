package cells

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"sort"
	"strings"

	"noether/internal/ast"
	"noether/internal/kernel"
)

// ---------------------------------------------------------------------------
// Scope-aware free-reference collection
// ---------------------------------------------------------------------------

// refCollector walks an AST fragment and records every identifier that is read
// (or assigned) without being bound by an enclosing parameter, let, for-loop,
// lambda or quantifier. Names bound by match patterns are deliberately NOT
// treated as bound: over-approximating references only adds dependency edges,
// which is always sound for invalidation.
type refCollector struct {
	refs   map[string]struct{}
	scopes []map[string]struct{}
}

func newRefCollector() *refCollector {
	return &refCollector{refs: map[string]struct{}{}}
}

func (w *refCollector) push() { w.scopes = append(w.scopes, map[string]struct{}{}) }
func (w *refCollector) pop()  { w.scopes = w.scopes[:len(w.scopes)-1] }
func (w *refCollector) bind(n string) {
	if len(w.scopes) == 0 {
		w.push()
	}
	w.scopes[len(w.scopes)-1][n] = struct{}{}
}
func (w *refCollector) bound(n string) bool {
	for i := len(w.scopes) - 1; i >= 0; i-- {
		if _, ok := w.scopes[i][n]; ok {
			return true
		}
	}
	return false
}
func (w *refCollector) ref(n string) {
	if n == "" || w.bound(n) {
		return
	}
	w.refs[n] = struct{}{}
}

func (w *refCollector) params(ps []ast.Param) {
	for _, p := range ps {
		w.typ(p.Type)
	}
	for _, p := range ps {
		w.bind(p.Name)
	}
}

func (w *refCollector) clauses(cs []ast.Clause) {
	for _, c := range cs {
		w.expr(c.Expr)
	}
}

func (w *refCollector) block(b *ast.Block) {
	if b == nil {
		return
	}
	w.push()
	for _, st := range b.Stmts {
		w.stmt(st)
	}
	w.expr(b.Tail)
	w.pop()
}

// stmt walks a statement or declaration node.
func (w *refCollector) stmt(n ast.Node) {
	switch s := n.(type) {
	case nil:
	case *ast.LetDecl:
		w.typ(s.Type)
		w.expr(s.Value)
		w.bind(s.Name)
	case *ast.ConstDecl:
		w.typ(s.Type)
		w.expr(s.Value)
		w.bind(s.Name)
	case *ast.SymDecl:
		w.typ(s.Type)
		for _, nm := range s.Names {
			w.bind(nm)
		}
	case *ast.FnDecl:
		w.bind(s.Name)
		w.fn(s)
	case *ast.TheoremDecl:
		w.push()
		w.params(s.Params)
		w.expr(s.Requires)
		w.expr(s.Body)
		w.pop()
	case *ast.TestDecl:
		w.block(s.Body)
	case *ast.BenchDecl:
		w.block(s.Body)
	case *ast.ReturnStmt:
		w.expr(s.Value)
	case *ast.WhileStmt:
		w.expr(s.Cond)
		w.clauses(s.Clauses)
		w.block(s.Body)
	case *ast.ForStmt:
		w.expr(s.Iter)
		w.push()
		w.bind(s.Var)
		w.block(s.Body)
		w.pop()
	case *ast.AssignStmt:
		w.expr(s.Target)
		w.expr(s.Value)
	case *ast.ExprStmt:
		w.expr(s.Expr)
	case ast.Expr:
		w.expr(s)
	}
}

func (w *refCollector) fn(d *ast.FnDecl) {
	w.push()
	for _, tp := range d.TypeParams {
		w.bind(tp.Name)
	}
	w.params(d.Params)
	w.typ(d.ReturnType)
	w.clauses(d.Clauses)
	w.block(d.Body)
	w.pop()
}

func (w *refCollector) typ(t ast.TypeExpr) {
	switch x := t.(type) {
	case nil:
	case *ast.NamedType:
		if x == nil {
			return
		}
		for _, a := range x.Args {
			if te, ok := a.(ast.TypeExpr); ok {
				w.typ(te)
			}
		}
	case *ast.TupleType:
		for _, e := range x.Elems {
			w.typ(e)
		}
	case *ast.ListType:
		w.typ(x.Elem)
	case *ast.FnType:
		for _, p := range x.Params {
			w.typ(p)
		}
		w.typ(x.Return)
	case *ast.RecordType:
		for _, f := range x.Fields {
			w.typ(f.Type)
		}
	case *ast.RefineType:
		w.typ(x.Base)
		w.push()
		w.bind(x.Var)
		w.expr(x.Pred)
		w.pop()
	}
}

func (w *refCollector) expr(e ast.Expr) {
	switch x := e.(type) {
	case nil:
	case *ast.IdentExpr:
		w.ref(x.Name)
	case *ast.UnaryExpr:
		w.expr(x.Operand)
	case *ast.BinaryExpr:
		w.expr(x.Left)
		w.expr(x.Right)
	case *ast.UnitConvExpr:
		w.expr(x.Expr)
	case *ast.QtyLit:
		w.expr(x.Value)
	case *ast.CallExpr:
		w.expr(x.Callee)
		for _, a := range x.Args {
			w.expr(a)
		}
	case *ast.IndexExpr:
		w.expr(x.Target)
		w.expr(x.Index)
	case *ast.FieldExpr:
		w.expr(x.Target)
	case *ast.ListExpr:
		for _, a := range x.Elems {
			w.expr(a)
		}
	case *ast.MapExpr:
		for _, en := range x.Entries {
			if !en.BareKey {
				w.expr(en.Key)
			}
			w.expr(en.Value)
		}
	case *ast.TupleExpr:
		for _, a := range x.Elems {
			w.expr(a)
		}
	case *ast.RecordExpr:
		for _, f := range x.Fields {
			if f.Value == nil {
				w.ref(f.Name) // shorthand { x } reads x
			} else {
				w.expr(f.Value)
			}
		}
	case *ast.IfExpr:
		w.expr(x.Cond)
		w.block(x.Then)
		w.expr(x.Else)
	case *ast.Block:
		w.block(x)
	case *ast.MatchExpr:
		w.expr(x.Target)
		for _, arm := range x.Arms {
			w.expr(arm.Guard)
			w.expr(arm.Body)
		}
	case *ast.LambdaExpr:
		w.push()
		w.params(x.Params)
		w.typ(x.ReturnType)
		w.expr(x.Body)
		w.pop()
	case *ast.QuantExpr:
		w.expr(x.Domain)
		w.push()
		w.bind(x.Var)
		w.expr(x.Body)
		w.pop()
	case *ast.MechExpr:
		w.expr(x.Coords)
		w.expr(x.Momenta)
		w.block(x.Body)
	case *ast.ReasonExpr:
		w.expr(x.ForRange)
		w.push()
		if x.ForVar != "" {
			w.bind(x.ForVar)
		}
		w.expr(x.Goal)
		w.pop()
	case *ast.SolveExpr:
		w.push()
		for _, st := range x.Stmts {
			for _, nm := range st.Names {
				w.bind(nm)
			}
			if st.VarName != "" {
				w.expr(st.Domain)
				w.bind(st.VarName)
			}
		}
		w.expr(x.Formula)
		w.pop()
	case *ast.SimulateExpr:
		w.expr(x.System)
		for _, f := range x.Fields {
			if f.Value == nil {
				w.ref(f.Name)
			} else {
				w.expr(f.Value)
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Cell construction
// ---------------------------------------------------------------------------

// isContextKind reports whether a cell kind is a global-context declaration
// (types, dimensions, units, symbols, unknown items). A change to any such cell
// conservatively invalidates the whole mesh because type annotations, record
// literals and unit literals reference them without going through identifiers.
func isContextKind(kind string) bool {
	switch kind {
	case "type", "dim", "unit", "sym", "item", "module":
		return true
	}
	return false
}

func hashText(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

func sortedKeys(m map[string]struct{}) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// cellFromNode builds one atomic cell: kind, name, defined symbols, free
// references and the normalized-AST content hash.
func cellFromNode(idx int, n ast.Node) Cell {
	sp := n.GetSpan()
	c := Cell{
		ID:     fmt.Sprintf("cell_%d", idx),
		Line:   sp.Line,
		Col:    sp.Col,
		Status: kernel.StatusChecked,
	}
	w := newRefCollector()
	switch x := n.(type) {
	case *ast.ConstDecl:
		c.Kind, c.Name, c.Defs = "const", x.Name, []string{x.Name}
	case *ast.LetDecl:
		c.Kind, c.Name, c.Defs = "let", x.Name, []string{x.Name}
	case *ast.FnDecl:
		c.Kind, c.Name, c.Defs = "fn", x.Name, []string{x.Name}
	case *ast.TheoremDecl:
		c.Kind, c.Name, c.Defs = "theorem", x.Name, []string{x.Name}
		c.Status = kernel.StatusProved
	case *ast.TestDecl:
		c.Kind, c.Name = "test", "test:"+x.Name
	case *ast.BenchDecl:
		c.Kind, c.Name = "bench", "bench:"+x.Name
	case *ast.TypeDecl:
		c.Kind, c.Name, c.Defs = "type", x.Name, []string{x.Name}
		for _, v := range x.Variants {
			c.Defs = append(c.Defs, v.Name)
		}
	case *ast.DimDecl:
		c.Kind, c.Name, c.Defs = "dim", x.Name, []string{x.Name}
	case *ast.UnitDecl:
		c.Kind, c.Name, c.Defs = "unit", x.Name, []string{x.Name}
	case *ast.SymDecl:
		c.Kind, c.Name = "sym", strings.Join(x.Names, ",")
		c.Defs = append(c.Defs, x.Names...)
	case *ast.ExprStmt, *ast.AssignStmt, *ast.WhileStmt, *ast.ForStmt, *ast.ReturnStmt:
		c.Kind, c.Name = "stmt", fmt.Sprintf("expr@L%d", sp.Line)
	default:
		c.Kind, c.Name = "item", fmt.Sprintf("node@L%d", sp.Line)
	}

	// Collect free references. Definitions of the cell's own symbols are bound
	// *inside* the walk where recursion is legal (fn) and excluded afterwards.
	switch x := n.(type) {
	case *ast.ConstDecl, *ast.LetDecl, *ast.FnDecl, *ast.TheoremDecl, *ast.TestDecl, *ast.BenchDecl,
		*ast.ExprStmt, *ast.AssignStmt, *ast.WhileStmt, *ast.ForStmt, *ast.ReturnStmt:
		w.stmt(n)
	case *ast.TypeDecl:
		w.typ(x.Alias)
	}
	// A const/let/theorem/fn must not "depend on itself" through the binder it
	// introduces; drop self-definitions from refs only for let/const/fn which bind
	// *after*/inside the walk (so a self-reference there was already filtered).
	c.Refs = sortedKeys(w.refs)

	printed := ast.PrintNode(n)
	if strings.TrimSpace(printed) == "" {
		printed = fmt.Sprintf("<%T@L%d>", n, sp.Line)
	}
	c.ContentHash = hashText(c.Kind + "\x00" + printed)
	return c
}

// ---------------------------------------------------------------------------
// Dependency graph, SCCs and waves
// ---------------------------------------------------------------------------

type depGraph struct {
	deps   [][]int // deps[i] = indices cell i depends on (sorted, no self)
	rdeps  [][]int // rdeps[j] = indices that depend on j
	sccs   [][]int // dependency-first topological order of strongly connected components
	sccOf  []int
	waveOf []int // wave number per cell (0 = no in-mesh dependencies)
	waves  [][]int
}

// buildGraph resolves each cell's free references to the cells that define them.
func buildGraph(cs []Cell) *depGraph {
	n := len(cs)
	defs := map[string][]int{}
	for i, c := range cs {
		for _, d := range c.Defs {
			defs[d] = append(defs[d], i)
		}
	}
	g := &depGraph{deps: make([][]int, n), rdeps: make([][]int, n)}
	for i, c := range cs {
		seen := map[int]struct{}{}
		for _, r := range c.Refs {
			for _, j := range defs[r] {
				if j == i {
					continue
				}
				seen[j] = struct{}{}
			}
		}
		for j := range seen {
			g.deps[i] = append(g.deps[i], j)
		}
		sort.Ints(g.deps[i])
		for _, j := range g.deps[i] {
			g.rdeps[j] = append(g.rdeps[j], i)
		}
	}
	for i := range g.rdeps {
		sort.Ints(g.rdeps[i])
	}
	g.tarjan()
	g.computeWaves()
	return g
}

// tarjan computes SCCs; they are emitted dependencies-first.
func (g *depGraph) tarjan() {
	n := len(g.deps)
	index := make([]int, n)
	low := make([]int, n)
	on := make([]bool, n)
	for i := range index {
		index[i] = -1
	}
	g.sccOf = make([]int, n)
	var stack []int
	counter := 0
	var strong func(v int)
	strong = func(v int) {
		index[v], low[v] = counter, counter
		counter++
		stack = append(stack, v)
		on[v] = true
		for _, w := range g.deps[v] {
			if index[w] < 0 {
				strong(w)
				if low[w] < low[v] {
					low[v] = low[w]
				}
			} else if on[w] && index[w] < low[v] {
				low[v] = index[w]
			}
		}
		if low[v] == index[v] {
			var comp []int
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				on[w] = false
				g.sccOf[w] = len(g.sccs)
				comp = append(comp, w)
				if w == v {
					break
				}
			}
			sort.Ints(comp)
			g.sccs = append(g.sccs, comp)
		}
	}
	for v := 0; v < n; v++ {
		if index[v] < 0 {
			strong(v)
		}
	}
}

// computeWaves assigns wave = 1 + max(wave of dependency SCCs); members of one
// SCC (mutual recursion) share a wave.
func (g *depGraph) computeWaves() {
	n := len(g.deps)
	g.waveOf = make([]int, n)
	sccWave := make([]int, len(g.sccs))
	for si, comp := range g.sccs { // dependency-first order
		w := 0
		for _, v := range comp {
			for _, d := range g.deps[v] {
				if g.sccOf[d] != si && sccWave[g.sccOf[d]]+1 > w {
					w = sccWave[g.sccOf[d]] + 1
				}
			}
		}
		sccWave[si] = w
		for _, v := range comp {
			g.waveOf[v] = w
		}
	}
	maxW := -1
	for _, w := range g.waveOf {
		if w > maxW {
			maxW = w
		}
	}
	g.waves = make([][]int, maxW+1)
	for i, w := range g.waveOf {
		g.waves[w] = append(g.waves[w], i)
	}
}

// dependentsClosure returns seeds plus every cell that transitively depends on one.
func (g *depGraph) dependentsClosure(seeds map[int]bool) map[int]bool {
	out := map[int]bool{}
	var queue []int
	for s := range seeds {
		out[s] = true
		queue = append(queue, s)
	}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		for _, d := range g.rdeps[v] {
			if !out[d] {
				out[d] = true
				queue = append(queue, d)
			}
		}
	}
	return out
}

// dependenciesClosure returns seeds plus every cell they transitively depend on.
func (g *depGraph) dependenciesClosure(seeds map[int]bool) map[int]bool {
	out := map[int]bool{}
	var queue []int
	for s := range seeds {
		out[s] = true
		queue = append(queue, s)
	}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		for _, d := range g.deps[v] {
			if !out[d] {
				out[d] = true
				queue = append(queue, d)
			}
		}
	}
	return out
}

// propagate applies monotone status propagation along dependency edges in
// dependency-first SCC order: status(c) = base(c) ⊓ status(dep) for every dep.
// Because Combine is a meet on a finite lattice, a REFUTED cell dominates all of
// its transitive dependents and the result is order-independent.
func (g *depGraph) propagate(cs []Cell) {
	for si, comp := range g.sccs {
		_ = si
		joined := kernel.StatusProved
		first := true
		for _, v := range comp {
			st := cs[v].BaseStatus
			if first {
				joined, first = st, false
			} else {
				joined = joined.Combine(st)
			}
		}
		var refutedDep int = -1
		for _, v := range comp {
			for _, d := range g.deps[v] {
				if g.sccOf[d] == g.sccOf[v] {
					continue
				}
				joined = joined.Combine(cs[d].Status)
				if cs[d].Status == kernel.StatusRefuted && refutedDep < 0 {
					refutedDep = d
				}
			}
		}
		for _, v := range comp {
			// A cell never becomes stronger than its own base status.
			cs[v].Status = cs[v].BaseStatus.Combine(joined)
			if cs[v].Status == kernel.StatusRefuted && cs[v].BaseStatus != kernel.StatusRefuted && cs[v].Hint == "" && refutedDep >= 0 {
				cs[v].Hint = fmt.Sprintf("depends on refuted symbol %q (line %d)", cs[refutedDep].Name, cs[refutedDep].Line)
			}
		}
	}
}
