package sat

import "noether/internal/sat/rup"

// BoolExpr is a sealed propositional formula AST node for Tseitin CNF encoding.
type BoolExpr interface {
	isBoolExpr()
}

type BVar struct{ Name string }
type BConst struct{ Val bool }
type BNot struct{ X BoolExpr }
type BAnd struct{ L, R BoolExpr }
type BOr struct{ L, R BoolExpr }
type BImp struct{ L, R BoolExpr }
type BIff struct{ L, R BoolExpr }
type BXor struct{ L, R BoolExpr }

func (BVar) isBoolExpr()   {}
func (BConst) isBoolExpr() {}
func (BNot) isBoolExpr()   {}
func (BAnd) isBoolExpr()   {}
func (BOr) isBoolExpr()    {}
func (BImp) isBoolExpr()   {}
func (BIff) isBoolExpr()   {}
func (BXor) isBoolExpr()   {}

// EncodeTseitin converts a BoolExpr into an equisatisfiable CNF using O(|AST|) gate variables
// and appends the root unit clause. The returned map maps each named BVar to its 0-indexed var.
func EncodeTseitin(e BoolExpr) (CNF, map[string]int) {
	vars := make(map[string]int)
	var clauses []rup.Clause
	numVars := 0

	newVar := func() int {
		v := numVars
		numVars++
		return v
	}
	emit := func(lits ...int32) {
		clauses = append(clauses, rup.Clause(lits))
	}

	trueVar, falseVar := -1, -1

	var encode func(BoolExpr) int32
	encode = func(ex BoolExpr) int32 {
		switch n := ex.(type) {
		case BVar:
			v, ok := vars[n.Name]
			if !ok {
				v = newVar()
				vars[n.Name] = v
			}
			return rup.Lit(v, false)
		case BConst:
			if n.Val {
				if trueVar < 0 {
					trueVar = newVar()
					emit(rup.Lit(trueVar, false))
				}
				return rup.Lit(trueVar, false)
			}
			if falseVar < 0 {
				falseVar = newVar()
				emit(rup.Lit(falseVar, true))
			}
			return rup.Lit(falseVar, false)
		case BNot:
			a := encode(n.X)
			g := rup.Lit(newVar(), false)
			emit(rup.Neg(g), rup.Neg(a))
			emit(g, a)
			return g
		case BAnd:
			a, b := encode(n.L), encode(n.R)
			g := rup.Lit(newVar(), false)
			emit(rup.Neg(g), a)
			emit(rup.Neg(g), b)
			emit(g, rup.Neg(a), rup.Neg(b))
			return g
		case BOr:
			a, b := encode(n.L), encode(n.R)
			g := rup.Lit(newVar(), false)
			emit(g, rup.Neg(a))
			emit(g, rup.Neg(b))
			emit(rup.Neg(g), a, b)
			return g
		case BImp:
			a, b := encode(n.L), encode(n.R)
			g := rup.Lit(newVar(), false)
			emit(g, a)
			emit(g, rup.Neg(b))
			emit(rup.Neg(g), rup.Neg(a), b)
			return g
		case BIff:
			a, b := encode(n.L), encode(n.R)
			g := rup.Lit(newVar(), false)
			emit(rup.Neg(g), rup.Neg(a), b)
			emit(rup.Neg(g), a, rup.Neg(b))
			emit(g, a, b)
			emit(g, rup.Neg(a), rup.Neg(b))
			return g
		case BXor:
			a, b := encode(n.L), encode(n.R)
			g := rup.Lit(newVar(), false)
			emit(rup.Neg(g), rup.Neg(a), rup.Neg(b))
			emit(rup.Neg(g), a, b)
			emit(g, rup.Neg(a), b)
			emit(g, a, rup.Neg(b))
			return g
		default:
			panic("sat: unknown BoolExpr node")
		}
	}

	root := encode(e)
	emit(root)
	return CNF{NumVars: numVars, Clauses: clauses}, vars
}

// RamseyCNF encodes whether K_n admits a 2-coloring avoiding monochromatic K_r (false)
// and monochromatic K_s (true). Returns the CNF and an n x n symmetric edge->var matrix
// (with -1 on the diagonal).
func RamseyCNF(n, r, s int) (CNF, [][]int) {
	if n <= 0 {
		return CNF{}, nil
	}
	edgeVar := make([][]int, n)
	for i := 0; i < n; i++ {
		edgeVar[i] = make([]int, n)
		for j := 0; j < n; j++ {
			edgeVar[i][j] = -1
		}
	}
	numVars := 0
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			edgeVar[i][j] = numVars
			edgeVar[j][i] = numVars
			numVars++
		}
	}

	var clauses []rup.Clause
	addCliques := func(k int, neg bool) {
		if k <= 0 {
			return
		}
		if k == 1 {
			if n >= 1 {
				clauses = append(clauses, rup.Clause{})
			}
			return
		}
		if k > n {
			return
		}
		comb := make([]int, k)
		var gen func(start, depth int)
		gen = func(start, depth int) {
			if depth == k {
				c := make(rup.Clause, 0, k*(k-1)/2)
				for a := 0; a < k; a++ {
					for b := a + 1; b < k; b++ {
						c = append(c, rup.Lit(edgeVar[comb[a]][comb[b]], neg))
					}
				}
				clauses = append(clauses, c)
				return
			}
			limit := n - (k - depth)
			for v := start; v <= limit; v++ {
				comb[depth] = v
				gen(v+1, depth+1)
			}
		}
		gen(0, 0)
	}

	addCliques(r, false) // forbid all-false K_r
	addCliques(s, true)  // forbid all-true K_s
	return CNF{NumVars: numVars, Clauses: clauses}, edgeVar
}
