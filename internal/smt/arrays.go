package smt

import "math/big"

// ArrayHelper builds select/store terms over an EUFSolver and records ground
// read-over-write (ROW) and sorted(a) E-matching axioms.
type ArrayHelper struct {
	EUF *EUFSolver

	selects []selectTerm
	stores  []storeTerm
	sorted  map[TermID]bool
	byArray map[TermID][]selectTerm
}

type selectTerm struct {
	id  TermID
	arr TermID
	idx TermID
}

type storeTerm struct {
	id  TermID
	arr TermID
	idx TermID
	val TermID
}

// NewArrayHelper creates an ArrayHelper attached to euf.
func NewArrayHelper(euf *EUFSolver) *ArrayHelper {
	return &ArrayHelper{
		EUF:     euf,
		sorted:  make(map[TermID]bool),
		byArray: make(map[TermID][]selectTerm),
	}
}

// Select interns select(arr, idx) in the EUF DAG and registers it for array axioms.
func (a *ArrayHelper) Select(arr, idx TermID) TermID {
	id := a.EUF.Intern("select", arr, idx)
	for _, s := range a.selects {
		if s.id == id {
			return id
		}
	}
	st := selectTerm{id: id, arr: arr, idx: idx}
	a.selects = append(a.selects, st)
	a.byArray[arr] = append(a.byArray[arr], st)
	return id
}

// Store interns store(arr, idx, val) in the EUF DAG and registers it for ROW axioms.
func (a *ArrayHelper) Store(arr, idx, val TermID) TermID {
	id := a.EUF.Intern("store", arr, idx, val)
	for _, st := range a.stores {
		if st.id == id {
			return id
		}
	}
	a.stores = append(a.stores, storeTerm{id: id, arr: arr, idx: idx, val: val})
	return id
}

// MarkSorted records that array term arr obeys sorted(arr):
// forall ground indices i, j selected from arr: i <= j => select(arr, i) <= select(arr, j).
func (a *ArrayHelper) MarkSorted(arr TermID) {
	a.sorted[arr] = true
}

// IsSorted reports whether sorted(arr) has been asserted.
func (a *ArrayHelper) IsSorted(arr TermID) bool {
	return a.sorted[arr]
}

// InstantiateROWAxioms emits ground read-over-write axioms into s:
//   - If select(store(arr, i, v), i) exists: unit equality select(store(arr, i, v), i) == v.
//   - For any select(store(arr, i, v), j) with i != j:
//     (i == j => select(store(arr, i, v), j) == v) AND
//     (i != j => select(store(arr, i, v), j) == select(arr, j)).
func (a *ArrayHelper) InstantiateROWAxioms(s *Solver) {
	type pair struct{ st, sel TermID }
	seen := make(map[pair]bool)
	for {
		added := false
		for _, st := range a.stores {
			// Snapshot current length so we safely handle appends to a.selects.
			nSel := len(a.selects)
			for idx := 0; idx < nSel; idx++ {
				sel := a.selects[idx]
				if sel.arr != st.id {
					continue
				}
				p := pair{st: st.id, sel: sel.id}
				if seen[p] {
					continue
				}
				seen[p] = true
				added = true
				if sel.idx == st.idx {
					eqLit := s.Eq(sel.id, st.val)
					s.AddClause(eqLit)
					s.recordAxiomLemma("array_axiom", []int32{eqLit}, "row_eq_same_index")
					continue
				}
				// General ground ROW-eq & ROW-neq:
				eqIdx := s.Eq(sel.idx, st.idx)
				eqVal := s.Eq(sel.id, st.val)
				origSel := a.Select(st.arr, sel.idx)
				eqOrig := s.Eq(sel.id, origSel)

				c1 := []int32{eqIdx ^ 1, eqVal}
				c2 := []int32{eqIdx, eqOrig}
				s.AddClause(c1...)
				s.AddClause(c2...)
				s.recordAxiomLemma("array_axiom", c1, "row_eq")
				s.recordAxiomLemma("array_axiom", c2, "row_neq")
			}
		}
		if !added {
			break
		}
	}
}

// InstantiateSortedAxioms performs ground E-matching for every array marked sorted(arr):
// for every pair of ground select terms select(arr, i) and select(arr, j) where both
// indices and select terms have arithmetic expressions, emits:
//   (i > j) || (select(arr, i) <= select(arr, j)).
func (a *ArrayHelper) InstantiateSortedAxioms(s *Solver) {
	for arr := range a.sorted {
		sels := a.byArray[arr]
		for p := 0; p < len(sels); p++ {
			for q := 0; q < len(sels); q++ {
				if p == q {
					continue
				}
				si, sj := sels[p], sels[q]
				idxI, okI := s.termExpr[si.idx]
				idxJ, okJ := s.termExpr[sj.idx]
				valI, okVI := s.termExpr[si.id]
				valJ, okVJ := s.termExpr[sj.id]
				if !okI || !okJ || !okVI || !okVJ {
					continue
				}
				// (idxI <= idxJ) => (valI <= valJ)  <=>  (idxI > idxJ) || (valI <= valJ)
				leIdx := s.Arith(LinearConstraint{
					Coeffs: idxI.Sub(idxJ),
					Op:     OpLE,
					RHS:    new(big.Rat),
				})
				leVal := s.Arith(LinearConstraint{
					Coeffs: valI.Sub(valJ),
					Op:     OpLE,
					RHS:    new(big.Rat),
				})
				clause := []int32{leIdx ^ 1, leVal}
				s.AddClause(clause...)
				s.recordAxiomLemma("sorted_axiom", clause, "sorted_ground_ematch")
			}
		}
	}
}
