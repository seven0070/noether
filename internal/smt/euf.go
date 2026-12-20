package smt

import (
	"slices"
	"strconv"
	"strings"
)

// TermID identifies a hash-consed term in an EUFSolver DAG.
type TermID int32

// Term is a hash-consed function application or constant (len(Args)==0).
type Term struct {
	ID   TermID
	Sym  string
	Args []TermID
}

type proofEdge struct {
	valid  bool
	lit    int32 // equality literal justifying non-congruence edge
	u      TermID
	v      TermID
	isCong bool
	aArgs  []TermID
	bArgs  []TermID
}

type diseqEntry struct {
	u   TermID
	v   TermID
	lit int32
}

type ufUndo struct {
	node      TermID
	oldParent TermID
	oldRank   int
}

type proofUndo struct {
	node      TermID
	oldParent TermID
	oldEdge   proofEdge
}

type sigUndo struct {
	key     string
	oldTerm TermID
	hadPrev bool
}

type useUndo struct {
	root   TermID
	oldLen int
}

type eufFrame struct {
	ufLen    int
	proofLen int
	sigLen   int
	useLen   int
	diseqLen int
	termLen  int
}

// EUFSolver implements proof-producing congruence closure using a hash-consed
// term DAG, undo-logged union-find (without path compression for O(1) rollback),
// and an undirected proof forest supporting LCA-based minimal explanations.
type EUFSolver struct {
	terms  []Term
	intern map[string]TermID

	ufParent []TermID
	ufRank   []int
	useList  [][]TermID

	sigTable map[string]TermID

	proofParent []TermID
	proofEdge   []proofEdge

	diseqs []diseqEntry

	ufTrail    []ufUndo
	proofTrail []proofUndo
	sigTrail   []sigUndo
	useTrail   []useUndo
	frames     []eufFrame

	// Optional hook invoked when two terms merge (e.g., for array/theory combination).
	OnMerge func(u, v TermID)
}

// NewEUFSolver creates an empty EUF congruence closure solver.
func NewEUFSolver() *EUFSolver {
	return &EUFSolver{
		intern:   make(map[string]TermID),
		sigTable: make(map[string]TermID),
	}
}

func termKey(sym string, args []TermID) string {
	if len(args) == 0 {
		return sym
	}
	var b strings.Builder
	b.WriteString(sym)
	b.WriteByte('(')
	for i, a := range args {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(int(a)))
	}
	b.WriteByte(')')
	return b.String()
}

// Intern returns the canonical TermID for sym(args...), creating it if absent.
func (e *EUFSolver) Intern(sym string, args ...TermID) TermID {
	key := termKey(sym, args)
	if id, ok := e.intern[key]; ok {
		return id
	}
	id := TermID(len(e.terms))
	copied := slices.Clone(args)
	e.terms = append(e.terms, Term{ID: id, Sym: sym, Args: copied})
	e.intern[key] = id
	e.ufParent = append(e.ufParent, id)
	e.ufRank = append(e.ufRank, 0)
	e.useList = append(e.useList, nil)
	e.proofParent = append(e.proofParent, -1)
	e.proofEdge = append(e.proofEdge, proofEdge{})

	if len(copied) > 0 {
		// Register signature under current representatives.
		sk := e.sigKey(sym, copied)
		if _, exists := e.sigTable[sk]; !exists {
			e.recordSig(sk, id)
		}
		seenRoots := make(map[TermID]bool, len(copied))
		for _, a := range copied {
			r := e.Find(a)
			if !seenRoots[r] {
				seenRoots[r] = true
				e.useTrail = append(e.useTrail, useUndo{root: r, oldLen: len(e.useList[r])})
				e.useList[r] = append(e.useList[r], id)
			}
		}
	}
	return id
}

// NumTerms returns the number of interned terms.
func (e *EUFSolver) NumTerms() int { return len(e.terms) }

// Term returns the Term metadata for id.
func (e *EUFSolver) Term(id TermID) Term { return e.terms[id] }

// TermString formats term id as a readable expression like f(a, b).
func (e *EUFSolver) TermString(id TermID) string {
	t := e.terms[id]
	if len(t.Args) == 0 {
		return t.Sym
	}
	var b strings.Builder
	b.WriteString(t.Sym)
	b.WriteByte('(')
	for i, a := range t.Args {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(e.TermString(a))
	}
	b.WriteByte(')')
	return b.String()
}

// Find returns the canonical representative of id without path compression.
func (e *EUFSolver) Find(id TermID) TermID {
	for e.ufParent[id] != id {
		id = e.ufParent[id]
	}
	return id
}

func (e *EUFSolver) sigKey(sym string, args []TermID) string {
	var b strings.Builder
	b.WriteString(sym)
	b.WriteByte('(')
	for i, a := range args {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(int(e.Find(a))))
	}
	b.WriteByte(')')
	return b.String()
}

func (e *EUFSolver) recordSig(key string, tid TermID) {
	old, had := e.sigTable[key]
	e.sigTrail = append(e.sigTrail, sigUndo{key: key, oldTerm: old, hadPrev: had})
	e.sigTable[key] = tid
}

// Push records a backtracking checkpoint.
func (e *EUFSolver) Push() {
	e.frames = append(e.frames, eufFrame{
		ufLen:    len(e.ufTrail),
		proofLen: len(e.proofTrail),
		sigLen:   len(e.sigTrail),
		useLen:   len(e.useTrail),
		diseqLen: len(e.diseqs),
		termLen:  len(e.terms),
	})
}

// Pop restores EUF state back to the given decision level.
func (e *EUFSolver) Pop(level int) {
	if level < 0 {
		level = 0
	}
	if level >= len(e.frames) {
		return
	}
	fr := e.frames[level]
	e.frames = e.frames[:level]

	for i := len(e.ufTrail) - 1; i >= fr.ufLen; i-- {
		u := e.ufTrail[i]
		e.ufParent[u.node] = u.oldParent
		e.ufRank[u.node] = u.oldRank
	}
	e.ufTrail = e.ufTrail[:fr.ufLen]

	for i := len(e.proofTrail) - 1; i >= fr.proofLen; i-- {
		p := e.proofTrail[i]
		e.proofParent[p.node] = p.oldParent
		e.proofEdge[p.node] = p.oldEdge
	}
	e.proofTrail = e.proofTrail[:fr.proofLen]

	for i := len(e.sigTrail) - 1; i >= fr.sigLen; i-- {
		s := e.sigTrail[i]
		if s.hadPrev {
			e.sigTable[s.key] = s.oldTerm
		} else {
			delete(e.sigTable, s.key)
		}
	}
	e.sigTrail = e.sigTrail[:fr.sigLen]

	for i := len(e.useTrail) - 1; i >= fr.useLen; i-- {
		u := e.useTrail[i]
		e.useList[u.root] = e.useList[u.root][:u.oldLen]
	}
	e.useTrail = e.useTrail[:fr.useLen]

	e.diseqs = e.diseqs[:fr.diseqLen]

	for i := len(e.terms) - 1; i >= fr.termLen; i-- {
		t := e.terms[i]
		delete(e.intern, termKey(t.Sym, t.Args))
	}
	e.terms = e.terms[:fr.termLen]
	e.ufParent = e.ufParent[:fr.termLen]
	e.ufRank = e.ufRank[:fr.termLen]
	e.useList = e.useList[:fr.termLen]
	e.proofParent = e.proofParent[:fr.termLen]
	e.proofEdge = e.proofEdge[:fr.termLen]
}

// setProofParent records the change on the undo stack before modifying proof forest links.
func (e *EUFSolver) setProofLink(node, parent TermID, edge proofEdge) {
	e.proofTrail = append(e.proofTrail, proofUndo{
		node:      node,
		oldParent: e.proofParent[node],
		oldEdge:   e.proofEdge[node],
	})
	e.proofParent[node] = parent
	e.proofEdge[node] = edge
}

// rerootProofTree reverses edges from x to its current proof root so x becomes the root.
func (e *EUFSolver) rerootProofTree(x TermID) {
	var path []TermID
	cur := x
	for cur != -1 {
		path = append(path, cur)
		cur = e.proofParent[cur]
	}
	// path = [x, p1, p2, ..., root]
	// Save old edges before reversing.
	edges := make([]proofEdge, len(path)-1)
	for i := 0; i < len(path)-1; i++ {
		edges[i] = e.proofEdge[path[i]]
	}
	e.setProofLink(path[0], -1, proofEdge{})
	for i := 1; i < len(path); i++ {
		// Previously path[i-1] -> path[i] with edges[i-1]; now path[i] -> path[i-1].
		e.setProofLink(path[i], path[i-1], edges[i-1])
	}
}

type pendingMerge struct {
	u, v   TermID
	lit    int32
	isCong bool
}

// AssertEq asserts u == v justified by literal lit and runs congruence closure.
// If any asserted disequality is violated, returns the minimal conflict clause
// {¬l_1, ..., ¬l_k, ¬diseqLit} and its structured EUFCert.
func (e *EUFSolver) AssertEq(u, v TermID, lit int32) ([]int32, *EUFCert) {
	queue := []pendingMerge{{u: u, v: v, lit: lit, isCong: false}}
	for len(queue) > 0 {
		pm := queue[0]
		queue = queue[1:]

		ru, rv := e.Find(pm.u), e.Find(pm.v)
		if ru == rv {
			continue
		}

		// Link in proof forest first (before union changes representatives).
		e.rerootProofTree(pm.u)
		edge := proofEdge{
			valid:  true,
			lit:    pm.lit,
			u:      pm.u,
			v:      pm.v,
			isCong: pm.isCong,
		}
		if pm.isCong {
			edge.aArgs = e.terms[pm.u].Args
			edge.bArgs = e.terms[pm.v].Args
		}
		e.setProofLink(pm.u, pm.v, edge)

		// Union by rank; keep smaller useList side merged into larger root.
		winner, loser := ru, rv
		if e.ufRank[ru] < e.ufRank[rv] {
			winner, loser = rv, ru
		}
		e.ufTrail = append(e.ufTrail, ufUndo{node: loser, oldParent: e.ufParent[loser], oldRank: e.ufRank[loser]})
		e.ufParent[loser] = winner
		if e.ufRank[ru] == e.ufRank[rv] {
			e.ufTrail = append(e.ufTrail, ufUndo{node: winner, oldParent: e.ufParent[winner], oldRank: e.ufRank[winner]})
			e.ufRank[winner]++
		}

		if e.OnMerge != nil {
			e.OnMerge(pm.u, pm.v)
		}

		// Re-hash parent applications of the merged loser class.
		parents := e.useList[loser]
		for _, p := range parents {
			tp := e.terms[p]
			sk := e.sigKey(tp.Sym, tp.Args)
			if existing, ok := e.sigTable[sk]; ok {
				if e.Find(existing) != e.Find(p) {
					queue = append(queue, pendingMerge{u: p, v: existing, isCong: true})
				}
			} else {
				e.recordSig(sk, p)
			}
			// Also move p onto winner's useList.
			e.useTrail = append(e.useTrail, useUndo{root: winner, oldLen: len(e.useList[winner])})
			e.useList[winner] = append(e.useList[winner], p)
		}
		// Also re-hash winner's own parents in case a second arg changed rep.
		for _, p := range e.useList[winner] {
			tp := e.terms[p]
			sk := e.sigKey(tp.Sym, tp.Args)
			if existing, ok := e.sigTable[sk]; ok {
				if e.Find(existing) != e.Find(p) {
					queue = append(queue, pendingMerge{u: p, v: existing, isCong: true})
				}
			} else {
				e.recordSig(sk, p)
			}
		}
	}
	return e.Check()
}

// AssertNeq asserts u != v justified by literal lit (which represents u != v).
// If u and v are already congruent, returns the minimal conflict clause and EUFCert.
func (e *EUFSolver) AssertNeq(u, v TermID, lit int32) ([]int32, *EUFCert) {
	e.diseqs = append(e.diseqs, diseqEntry{u: u, v: v, lit: lit})
	if e.Find(u) == e.Find(v) {
		return e.conflictForDiseq(diseqEntry{u: u, v: v, lit: lit})
	}
	return nil, nil
}

// Check verifies no asserted disequality is currently violated.
func (e *EUFSolver) Check() ([]int32, *EUFCert) {
	for _, d := range e.diseqs {
		if e.Find(d.u) == e.Find(d.v) {
			return e.conflictForDiseq(d)
		}
	}
	return nil, nil
}

func (e *EUFSolver) conflictForDiseq(d diseqEntry) ([]int32, *EUFCert) {
	premises, cert := e.Explain(d.u, d.v)
	clause := make([]int32, 0, len(premises)+1)
	for _, l := range premises {
		clause = append(clause, l^1)
	}
	clause = append(clause, d.lit^1)
	return clause, cert
}

// Explain walks the undirected proof forest from u and v to their LCA and returns
// the deduplicated equality literals justifying u == v plus a structured EUFCert.
func (e *EUFSolver) Explain(u, v TermID) ([]int32, *EUFCert) {
	seenLit := make(map[int32]bool)
	var premises []int32
	var steps []EUFStep
	visitedEdge := make(map[[2]TermID]bool)

	var explain func(a, b TermID)
	explain = func(a, b TermID) {
		if a == b {
			return
		}
		// Mark ancestors of a up to proof root.
		anc := make(map[TermID]bool)
		cur := a
		for cur != -1 {
			anc[cur] = true
			cur = e.proofParent[cur]
		}
		// Find LCA by walking up from b.
		lca := b
		for lca != -1 && !anc[lca] {
			lca = e.proofParent[lca]
		}
		if lca == -1 {
			return
		}

		collectEdge := func(node TermID) {
			ed := e.proofEdge[node]
			if !ed.valid {
				return
			}
			key := [2]TermID{ed.u, ed.v}
			if key[0] > key[1] {
				key[0], key[1] = key[1], key[0]
			}
			if visitedEdge[key] {
				return
			}
			visitedEdge[key] = true
			if !ed.isCong {
				if !seenLit[ed.lit] {
					seenLit[ed.lit] = true
					premises = append(premises, ed.lit)
				}
				steps = append(steps, EUFStep{
					Kind: "assert",
					From: e.TermString(ed.u),
					To:   e.TermString(ed.v),
					Lit:  ed.lit,
				})
				return
			}
			pairs := make([][2]string, len(ed.aArgs))
			for i := range ed.aArgs {
				pairs[i] = [2]string{e.TermString(ed.aArgs[i]), e.TermString(ed.bArgs[i])}
			}
			steps = append(steps, EUFStep{
				Kind:  "congruence",
				From:  e.TermString(ed.u),
				To:    e.TermString(ed.v),
				Pairs: pairs,
			})
			for i := range ed.aArgs {
				explain(ed.aArgs[i], ed.bArgs[i])
			}
		}

		for cur = a; cur != lca; cur = e.proofParent[cur] {
			collectEdge(cur)
		}
		for cur = b; cur != lca; cur = e.proofParent[cur] {
			collectEdge(cur)
		}
	}

	explain(u, v)
	return premises, &EUFCert{
		LHS:      e.TermString(u),
		RHS:      e.TermString(v),
		Premises: premises,
		Steps:    steps,
	}
}

// ExplainLemma builds a TLemma representing {¬l_1, ..., ¬l_k, conclusionLit}.
func (e *EUFSolver) ExplainLemma(u, v TermID, conclusionLit int32) TLemma {
	premises, cert := e.Explain(u, v)
	clause := make([]int32, 0, len(premises)+1)
	for _, l := range premises {
		clause = append(clause, l^1)
	}
	clause = append(clause, conclusionLit)
	return TLemma{
		Kind:   "euf",
		Clause: clause,
		EUF:    cert,
	}
}

// Classes returns equivalence classes of interned terms (only non-trivial classes or all singletons).
func (e *EUFSolver) Classes() [][]TermID {
	groups := make(map[TermID][]TermID)
	var order []TermID
	for i := range e.terms {
		id := TermID(i)
		r := e.Find(id)
		if _, ok := groups[r]; !ok {
			order = append(order, r)
		}
		groups[r] = append(groups[r], id)
	}
	out := make([][]TermID, 0, len(order))
	for _, r := range order {
		out = append(out, groups[r])
	}
	return out
}

// ClassesStr returns equivalence classes formatted as readable term strings.
func (e *EUFSolver) ClassesStr() [][]string {
	cls := e.Classes()
	out := make([][]string, len(cls))
	for i, c := range cls {
		row := make([]string, len(c))
		for j, id := range c {
			row[j] = e.TermString(id)
		}
		out[i] = row
	}
	return out
}
