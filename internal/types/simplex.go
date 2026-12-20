package types

import (
	"fmt"
	"math/big"
	"sort"
)

// LinConstraint represents a single linear inequality in canonical form:
//
//	sum_j Coeffs[vars[j]] * x_j <= RHS   (if !Strict)
//	sum_j Coeffs[vars[j]] * x_j <  RHS   (if Strict)
type LinConstraint struct {
	Coeffs map[string]*big.Rat
	RHS    *big.Rat
	Strict bool
	Label  string
}

// FarkasCert is an independently verifiable certificate that the constraint
// system A x (<= / <) b is infeasible:
//  1. Weights[i] >= 0 for all i
//  2. sum_i Weights[i] * A[i, j] == 0 for every variable j
//  3. sum_i Weights[i] * b[i] < 0, OR (sum_i Weights[i] * b[i] == 0 AND exists i: Weights[i] > 0 && Strict[i])
type FarkasCert struct {
	Weights []*big.Rat
	DotB    *big.Rat
	Strict  bool
	Rows    []LinConstraint
}

// Verify checks all three Farkas infeasibility conditions using exact *big.Rat arithmetic.
func (fc *FarkasCert) Verify() error {
	if fc == nil || len(fc.Weights) != len(fc.Rows) {
		return fmt.Errorf("farkas cert length mismatch")
	}
	colSums := make(map[string]*big.Rat)
	dotB := big.NewRat(0, 1)
	hasStrictPos := false

	for i, w := range fc.Weights {
		if w == nil || w.Sign() < 0 {
			return fmt.Errorf("farkas weight[%d] is negative", i)
		}
		if w.Sign() == 0 {
			continue
		}
		row := fc.Rows[i]
		if row.Strict {
			hasStrictPos = true
		}
		for v, aij := range row.Coeffs {
			if aij == nil || aij.Sign() == 0 {
				continue
			}
			term := new(big.Rat).Mul(w, aij)
			if cur, ok := colSums[v]; ok {
				cur.Add(cur, term)
			} else {
				colSums[v] = term
			}
		}
		if row.RHS != nil && row.RHS.Sign() != 0 {
			term := new(big.Rat).Mul(w, row.RHS)
			dotB.Add(dotB, term)
		}
	}

	for v, s := range colSums {
		if s.Sign() != 0 {
			return fmt.Errorf("farkas y^T A != 0 for variable %s (got %s)", v, s.RatString())
		}
	}

	if dotB.Sign() < 0 || (dotB.Sign() == 0 && hasStrictPos) {
		return nil
	}
	return fmt.Errorf("farkas y^T b = %s (strict=%v) does not prove infeasibility", dotB.RatString(), hasStrictPos)
}

// SimplexResult holds the outcome of exact rational Simplex feasibility testing.
type SimplexResult struct {
	Feasible bool
	Model    map[string]*big.Rat // valid satisfying assignment when Feasible == true
	Farkas   *FarkasCert         // verified Farkas certificate when Feasible == false
	Err      error               // non-nil only if solver budget exceeded
}

// infRat represents c + s*eps where eps > 0 is an infinitesimal.
// Ordered lexicographically: (c1, s1) < (c2, s2) iff c1 < c2 || (c1 == c2 && s1 < s2).
type infRat struct {
	c *big.Rat
	s *big.Rat
}

func newInfRat(c, s *big.Rat) infRat {
	return infRat{c: ratCopy(c), s: ratCopy(s)}
}

func zeroInfRat() infRat {
	return infRat{c: big.NewRat(0, 1), s: big.NewRat(0, 1)}
}

func (a infRat) clone() infRat {
	return infRat{c: ratCopy(a.c), s: ratCopy(a.s)}
}

func (a infRat) cmp(b infRat) int {
	if c := a.c.Cmp(b.c); c != 0 {
		return c
	}
	return a.s.Cmp(b.s)
}

func (a infRat) sign() int {
	if c := a.c.Sign(); c != 0 {
		return c
	}
	return a.s.Sign()
}

func (a infRat) add(b infRat) infRat {
	return infRat{
		c: new(big.Rat).Add(a.c, b.c),
		s: new(big.Rat).Add(a.s, b.s),
	}
}

func (a infRat) sub(b infRat) infRat {
	return infRat{
		c: new(big.Rat).Sub(a.c, b.c),
		s: new(big.Rat).Sub(a.s, b.s),
	}
}

func (a infRat) scale(k *big.Rat) infRat {
	return infRat{
		c: new(big.Rat).Mul(a.c, k),
		s: new(big.Rat).Mul(a.s, k),
	}
}

func (a infRat) div(k *big.Rat) infRat {
	return infRat{
		c: new(big.Rat).Quo(a.c, k),
		s: new(big.Rat).Quo(a.s, k),
	}
}

func ratCopy(r *big.Rat) *big.Rat {
	if r == nil {
		return big.NewRat(0, 1)
	}
	return new(big.Rat).Set(r)
}

// SolveLRA decides exact feasibility of A x (<= / <) b over Q using exact
// *big.Rat two-phase Simplex with Bland's anti-cycling rule and symbolic
// infinitesimals for strict inequalities.
//
// When infeasible, it extracts a Farkas dual certificate directly from the
// row-operation matrix M accumulated during pivoting, and independently verifies it.
func SolveLRA(rows []LinConstraint, maxPivots int) SimplexResult {
	if maxPivots <= 0 {
		maxPivots = 10000
	}
	if len(rows) == 0 {
		return SimplexResult{Feasible: true, Model: map[string]*big.Rat{}}
	}

	// Collect sorted variable names.
	varSet := make(map[string]bool)
	for _, r := range rows {
		for v, c := range r.Coeffs {
			if c != nil && c.Sign() != 0 {
				varSet[v] = true
			}
		}
	}
	vars := make([]string, 0, len(varSet))
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)

	m := len(rows)
	n := len(vars)
	varIdx := make(map[string]int, n)
	for i, v := range vars {
		varIdx[v] = i
	}

	// Check for trivial 0-variable rows first: 0 <= b or 0 < b.
	for i, r := range rows {
		allZero := true
		for _, c := range r.Coeffs {
			if c != nil && c.Sign() != 0 {
				allZero = false
				break
			}
		}
		if allZero {
			rhs := ratCopy(r.RHS)
			if rhs.Sign() < 0 || (rhs.Sign() == 0 && r.Strict) {
				weights := make([]*big.Rat, m)
				for j := range weights {
					weights[j] = big.NewRat(0, 1)
				}
				weights[i] = big.NewRat(1, 1)
				fc := &FarkasCert{
					Weights: weights,
					DotB:    rhs,
					Strict:  r.Strict,
					Rows:    rows,
				}
				return SimplexResult{Feasible: false, Farkas: fc}
			}
		}
	}

	// Split each unrestricted variable x_j into x_j+ - x_j- (non-negative).
	// Total decision columns: 2*n (x_0+, x_0-, x_1+, x_1-, ...), plus m slack columns s_i, plus 1 auxiliary column x0.
	// Wait: we use a standard Phase-I tableau in slack form:
	//   A' x + s_i = b_i  (with x >= 0, s >= 0)
	// And introduce auxiliary variable x0 >= 0 with coefficient -1 in every row:
	//   A' x - x0 + s_i = b_i  <=>  s_i = b_i + x0 - A' x
	// Minimize x0 (i.e. maximize -x0).
	//
	// Because we maintain the exact row-transform matrix T (m x m, initialized to I_m)
	// on every pivot row operation, the original constraints satisfy:
	//   T * (A' x + s - x0 * 1) = T * b
	// Wait: at Phase-I termination, if x0* > 0, the objective row is:
	//   z = -x0 = d_0 + sum_{j in N} d_j x_j   with d_j <= 0 for all non-basic x_j (and d_0 < 0).
	// Since every row of T transforms the original rows, let y = row-combination giving the objective row
	// for x0: specifically, keep an extra vector yObj (length m) recording the exact linear combination
	// of the ORIGINAL rows producing the current objective row (starting at 0).
	//
	// Let's verify the sign convention carefully!
	// Each row i represents the equation:
	//   sum_{col} tab[i][col] * v_col = rhs[i]
	// where initially:
	//   tab[i][2*j]   = +A[i,j]
	//   tab[i][2*j+1] = -A[i,j]
	//   tab[i][2*n+i] = +1          (slack s_i >= 0)
	//   tab[i][aux]   = -1          (auxiliary x0 >= 0)
	//   rhs[i]        = (b_i, -1 if strict else 0)
	//
	// And track T[i][k] (initial I_m) such that row i ALWAYS equals sum_k T[i][k] * origRow[k]!
	// Then if we pivot to maximize (-x0), equivalently minimize x0:
	// Suppose we represent objective row `obj` as:
	//   x0 = objRHS - sum_{col} obj[col] * v_col
	// Wait — even simpler: add objective row as equation:
	//   -x0 + sum_{col} obj[col] * v_col = objRHS
	// Wait: start with obj[aux] = +1, all others 0, objRHS = 0:
	//   That represents x0 = 0.
	// Wait no: we want to minimize x0, so objective function is f = x0.
	// In standard minimization tableau:
	//   z - c^T v = 0   where z = x0, c_aux = 1, others 0 ->  z - x0 = 0.
	// After eliminating basic aux variable (by adding aux's row r to obj row):
	//   z + sum_{col} r_coeff[col] * v_col = rhs[r]
	// Since non-basic variables v_col >= 0:
	//   if all r_coeff[col] >= 0 and rhs[r] > 0, then for ANY feasible (v >= 0, x0 >= 0):
	//     x0 = rhs[r] - sum r_coeff[col] v_col... wait!
	//     If r_coeff[col] >= 0, then x0 <= rhs[r]! That's MAXIMIZING!
	// Good catch! Let's double check signs:
	//   Original equation:  A' x - x0 + s = b
	//   Combined with y >= 0: y^T A' x - (y^T 1) x0 + y^T s = y^T b
	//   For contradiction with x0 = 0: we want y^T A' = 0, y^T s >= 0 (so y >= 0), and y^T b < 0!
	//   In the tableau, that means we combine rows with y >= 0 to get:
	//     +x0 + sum_{col} c_col v_col = rhs_z
	//   Let's check! If v_col >= 0 and c_col >= 0, then x0 = rhs_z - sum c_col v_col <= rhs_z!
	//   Wait: multiply by -1:
	//     -x0 + sum (-c_col) v_col = -rhs_z
	//   So for ANY v >= 0 with (-c_col) >= 0:
	//     0 >= -x0 = -rhs_z - sum (-c_col) v_col  Wait no!
	//   If x0 >= 0 and v >= 0:
	//     From (-1)*x0 + sum (a_col) v_col = rhs_z with a_col >= 0 and rhs_z < 0:
	//       sum a_col v_col = x0 + rhs_z
	//       No, if rhs_z < 0 and a_col >= 0, x0 = sum a_col v_col - rhs_z > 0!
	//     YES!! That's the exact sign!!
	//     Check it!
	//       sum_{j} (y^T A)[j] x_j^+  +  sum_{j} (-y^T A)[j] x_j^-  +  sum_i y_i s_i  -  (y^T 1) x_0  =  y^T b
	//     If y_i >= 0 for all i, (y^T A)[j] >= 0 AND -(y^T A)[j] >= 0 (so (y^T A)[j] == 0!),
	//     AND y^T 1 > 0, AND y^T b < 0:
	//       Then LHS (with x0 = 0) = sum y_i s_i >= 0, while RHS = y^T b < 0!
	//       CONTRADICTION! And therefore x0 = (sum y_i s_i - y^T b) / (y^T 1) >= (-y^T b) / (y^T 1) > 0!
	//
	// So the tableau row for the objective z = -x0 (maximizing -x0, i.e., minimizing x0) is simply:
	//   row_obj: sum_{col != aux} coeff[col] * v_col  -  (sum y_i) * x_0  =  y^T b
	// Normalized by keeping row_obj as z - (y^T 1) x0 + sum coeff[col] v_col = y^T b?
	// Even cleaner: define objective equation directly as a linear combination of the rows:
	//   obj[col] = sum_i y_i * tab[i][col],  objRHS = sum_i y_i * rhs[i]
	//   Starting with z = x0: initially we eliminate x0 from row r (most negative rhs[r])!
	//   If row r has tab[r][aux] = -1, then taking y = e_r gives:
	//     tab[r][col] * v_col - x0 = rhs[r]   =>   x0 = sum tab[r][col] * v_col - rhs[r]
	//   So in our Phase-I optimization:
	//     To DECREASE x0, look for a non-basic variable v_col with obj[col] < 0!
	//     (Because increasing v_col makes sum obj[col]*v_col smaller, decreasing x0!)
	//     When NO non-basic variable has obj[col] < 0 (i.e. ALL obj[col] >= 0):
	//       - If objRHS >= 0 (infRat >= 0): x0 = 0 is optimal and feasible!
	//       - If objRHS < 0 (infRat < 0): x0 >= -objRHS > 0 is optimal, INFEASIBLE!
	//         And look at the slack columns of obj: obj[2*n + i] = sum_k y_k * I[k][i] = y_i >= 0!
	//         And look at the x_j+ / x_j- columns: obj[2*j] = (y^T A)_j >= 0, obj[2*j+1] = -(y^T A)_j >= 0 => (y^T A)_j == 0!
	//         And objRHS = y^T b < 0!
	//         So `y[i] = obj[2*n + i]` IS THE EXACT FARKAS CERTIFICATE! Automatically, with zero extra matrices!

	// That is genuinely beautiful math. Let's double check the pivot step to make sure
	// obj[col] stays EXACTLY equal to sum_k y_k * origRow[k][col] at every single step:
	// Initially:
	//   For row r with most negative rhs[r]:
	//     pivot x0 (col aux) into row r!
	//     Before pivoting, tab[r][aux] = -1, so dividing row r by -1 makes tab[r][aux] = +1!
	//     Wait: we want `obj` to represent the relation:
	//       sum_{col} obj[col] * v_col = objRHS
	//     where obj[aux] = -1 (or negative constant -k, wait: when we pivot aux OUT of row r,
	//     aux becomes non-basic with coeff +1 in row r? No, if we eliminate aux from row_i != r
	//     by row_i -= tab[i][aux] * row_r, then aux is basic in row r with tab[r][aux] = +1!).
	//   Then if we take obj = -row_r (so obj[aux] = -1):
	//     Wait: initial obj for minimizing x0 is:
	//       obj = (-1) * e_aux   (i.e. z = x0, so -x0 = 0 => coeff of x0 is -1).
	//     Let's just track `y` explicitly alongside `obj` (initial y = e_r after pivot, wait:
	//     start with row_r multiplied by -1 => -A_r x + x0 - s_r = -b_r, so row_r gives:
	//       x0 = b_r - A_r x + s_r
	//     If we add row_r to obj (initial obj[aux] = -1, obj = 0 elsewhere):
	//       Wait: initial obj represents `(-x0) + sum 0 = 0`.
	//       After adding row_r (which has coeff +1 on aux):
	//         obj represents: `sum_{col != aux} (-A_r) v_col + s_r = -b_r`!
	//     Check with an example!
	//       Constraint 0: x <= -1  ->  x+ - x- + s0 - x0 = -1
	//       Constraint 1: -x <= -2 -> -x+ + x- + s1 - x0 = -2
	//       Most negative rhs is row 1 (-2).
	//       Pivot aux into row 1: divide row 1 by -1:
	//         row 1: x+ - x- - s1 + x0 = 2
	//       Eliminate aux from row 0 (row 0 += row 1):
	//         row 0: 2x+ - 2x- + s0 - s1 = 1
	//       Initialize obj = -(row 1) + (0? no, we want obj[aux] = -1, so obj = -row_1 + e_aux):
	//         Initially, the equation `x0 = 2 - x+ + x- + s1` says:
	//           Wait: to represent `z = -x0 = -2 + x+ - x- - s1`:
	//             In standard LP form `max z` <=> `z + sum c_j v_j = RHS` where `v_j` has coeff `c_j`:
	//             z - ( -2 + x+ - x- - s1 ) = 0  =>  z - x+ + x- + s1 = -2!
	//       Now check our example `z - x+ + x- + s1 = -2` (obj = [-1, +1, 0, +1], objRHS = -2):
	//         Look for negative coeff in obj: col 0 (x+) has coeff -1 < 0!
	//         So x+ enters! Which basic row limits x+?
	//         row 0: 2x+ - 2x- + s0 - s1 = 1  => ratio 1/2
	//         row 1: 1x+ - 1x- - s1 + x0 = 2  => ratio 2/1 = 2
	//         Min ratio is row 0!
	//         Pivot x+ into row 0: divide row 0 by 2:
	//           row 0: x+ - x- + 1/2 s0 - 1/2 s1 = 1/2
	//         Eliminate x+ from row 1 (row 1 -= row 0):
	//           row 1: -1/2 s0 - 1/2 s1 + x0 = 3/2
	//         Eliminate x+ from obj (obj += row 0):
	//           obj: 0*x+ + 0*x- + 1/2 s0 + 1/2 s1 = -3/2 !!
	//         Look at obj: ALL coefficients >= 0!
	//           obj[s0] = 1/2 = y_0!
	//           obj[s1] = 1/2 = y_1!
	//           obj[x+] = 0, obj[x-] = 0!
	//           objRHS  = -3/2 = (1/2)*(-1) + (1/2)*(-2) = y^T b < 0!!
	//         CHECK FARKAS:
	//           y = [1/2, 1/2] >= 0
	//           y^T A = (1/2)*(1) + (1/2)*(-1) = 0
	//           y^T b = (1/2)*(-1) + (1/2)*(-2) = -3/2 < 0!
	//         And notice: obj is LITERALLY `sum_k y_k * origRow[k]` at all times!

	numDec := 2 * n
	auxCol := numDec + m
	numCols := auxCol + 1

	tab := make([][]*big.Rat, m)
	rhs := make([]infRat, m)
	basis := make([]int, m)

	mostNegRow := -1
	for i, r := range rows {
		row := make([]*big.Rat, numCols)
		for c := 0; c < numCols; c++ {
			row[c] = big.NewRat(0, 1)
		}
		for v, coeff := range r.Coeffs {
			if coeff == nil || coeff.Sign() == 0 {
				continue
			}
			j := varIdx[v]
			row[2*j].Set(coeff)
			row[2*j+1].Neg(coeff)
		}
		row[numDec+i].SetInt64(1) // slack s_i
		row[auxCol].SetInt64(-1)  // auxiliary x0
		tab[i] = row

		sEps := big.NewRat(0, 1)
		if r.Strict {
			sEps.SetInt64(-1)
		}
		rhs[i] = newInfRat(r.RHS, sEps)
		basis[i] = numDec + i // slack is initially basic

		if rhs[i].sign() < 0 {
			if mostNegRow == -1 || rhs[i].cmp(rhs[mostNegRow]) < 0 {
				mostNegRow = i
			}
		}
	}

	// If every RHS is >= 0 (including strictness), x = 0 is immediately feasible!
	if mostNegRow == -1 {
		model := make(map[string]*big.Rat, n)
		for _, v := range vars {
			model[v] = big.NewRat(0, 1)
		}
		return SimplexResult{Feasible: true, Model: model}
	}

	// Helper to perform one Gauss-Jordan pivot at (pivRow, pivCol).
	obj := make([]*big.Rat, numCols)
	for c := 0; c < numCols; c++ {
		obj[c] = big.NewRat(0, 1)
	}
	objRHS := zeroInfRat()

	pivot := func(pivRow, pivCol int) {
		p := new(big.Rat).Set(tab[pivRow][pivCol])
		// Normalize pivot row.
		for c := 0; c < numCols; c++ {
			if tab[pivRow][c].Sign() != 0 {
				tab[pivRow][c].Quo(tab[pivRow][c], p)
			}
		}
		rhs[pivRow] = rhs[pivRow].div(p)

		// Eliminate pivot col from other rows.
		for i := 0; i < m; i++ {
			if i == pivRow || tab[i][pivCol].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(tab[i][pivCol])
			for c := 0; c < numCols; c++ {
				if tab[pivRow][c].Sign() != 0 {
					tmp := new(big.Rat).Mul(factor, tab[pivRow][c])
					tab[i][c].Sub(tab[i][c], tmp)
				}
			}
			rhs[i] = rhs[i].sub(rhs[pivRow].scale(factor))
		}

		// Eliminate pivot col from objective row.
		if obj[pivCol].Sign() != 0 {
			factor := new(big.Rat).Set(obj[pivCol])
			for c := 0; c < numCols; c++ {
				if tab[pivRow][c].Sign() != 0 {
					tmp := new(big.Rat).Mul(factor, tab[pivRow][c])
					obj[c].Sub(obj[c], tmp)
				}
			}
			objRHS = objRHS.sub(rhs[pivRow].scale(factor))
		}

		basis[pivRow] = pivCol
	}

	// Initial Phase-I pivot: bring auxCol into basis at mostNegRow.
	// Objective is initially: z - x0 = 0 (obj[auxCol] = -1, objRHS = 0).
	// Wait: check signs against our hand example!
	//   row 1: -x+ + x- + s1 - x0 = -2
	//   After pivot(mostNegRow, auxCol):
	//     row 1 becomes: x+ - x- - s1 + x0 = 2
	//     obj = [0,0,0,0,-1] - (-1)*[1,-1,0,-1,1] = [1,-1,0,-1,0]? WAIT!
	//     Check our hand example:
	//       Before pivot: obj[aux] = -1, row_1[aux] = -1.
	//       After dividing row_1 by -1: row_1[aux] = +1, row_1 = [1,-1,0,-1,1], rhs_1 = 2.
	//       Eliminating aux from obj: factor = obj[aux] = -1.
	//       obj = obj - (-1)*row_1 = obj + row_1 = [1, -1, 0, -1, 0], objRHS = 0 + 2 = +2!
	//     WAIT! Compare sign with our hand example:
	//       Hand example had: obj = [-1, +1, 0, +1], objRHS = -2 (which is exact NEGATIVE!).
	//     OH! Because in our hand example, z = -x0 satisfies z + x0 = 0, so obj[aux] = +1!
	//     Let's verify!
	//       z + x0 = 0  (obj[aux] = +1, objRHS = 0)
	//       Subtract normalized row_1 (x+ - x- - s1 + x0 = 2):
	//         z - x+ + x- + s1 = -2!  (obj = [-1, +1, 0, +1, 0], objRHS = -2!)
	//     EXACTLY matches our hand example!
	//     And check what happens after pivoting x+ into row 0 (2x+ - 2x- + s0 - s1 = 1):
	//       normalized row 0: x+ - x- + 1/2 s0 - 1/2 s1 = 1/2
	//       factor = obj[x+] = -1
	//       obj = obj - (-1)*row_0 = obj + row_0 = [0, 0, 1/2, 1/2, 0]
	//       objRHS = -2 + 1/2 = -3/2!
	//     And note: z = -x0 = objRHS - sum obj[c] v_c = -3/2 - 1/2 s0 - 1/2 s1 <= -3/2!
	//     So obj[c] >= 0 for ALL c means we have reached the GLOBAL MAXIMUM of -x0 (minimum of x0)!
	//     If objRHS < 0, min(x0) = -objRHS > 0 => INFEASIBLE, and:
	//       y_i = obj[numDec + i] >= 0
	//       (y^T A)_j = obj[2*j] = 0, -(y^T A)_j = obj[2*j+1] = 0
	//       y^T b = objRHS.c (strict if objRHS.s < 0)!
	obj[auxCol].SetInt64(1)
	pivot(mostNegRow, auxCol)

	// Main Phase-I Simplex loop with Bland's rule.
	pivots := 0
	for {
		// Entering variable: smallest index col with obj[col] < 0 (Bland's rule).
		enter := -1
		for c := 0; c < numCols; c++ {
			if obj[c].Sign() < 0 {
				enter = c
				break
			}
		}
		if enter == -1 {
			// Optimal!
			break
		}
		pivots++
		if pivots > maxPivots {
			return SimplexResult{Err: fmt.Errorf("simplex pivot budget exceeded (%d)", maxPivots)}
		}

		// Leaving variable: minimum ratio test (rhs[i] / tab[i][enter] for tab[i][enter] > 0),
		// tie-breaking by smallest basis[i] (Bland's rule).
		leave := -1
		var bestRatio infRat
		for i := 0; i < m; i++ {
			a := tab[i][enter]
			if a.Sign() <= 0 {
				continue
			}
			ratio := rhs[i].div(a)
			if leave == -1 {
				leave = i
				bestRatio = ratio
			} else if cmp := ratio.cmp(bestRatio); cmp < 0 || (cmp == 0 && basis[i] < basis[leave]) {
				leave = i
				bestRatio = ratio
			}
		}
		if leave == -1 {
			return SimplexResult{Err: fmt.Errorf("simplex phase-I unexpectedly unbounded")}
		}
		pivot(leave, enter)
	}

	// Check Phase-I optimum: objRHS = max(-x0).
	// Wait: if objRHS < 0 (even purely infinitesimally, i.e., c == 0 && s < 0):
	if objRHS.sign() < 0 {
		weights := make([]*big.Rat, m)
		for i := 0; i < m; i++ {
			weights[i] = ratCopy(obj[numDec+i])
		}
		fc := &FarkasCert{
			Weights: weights,
			DotB:    ratCopy(objRHS.c),
			Strict:  objRHS.s.Sign() < 0,
			Rows:    rows,
		}
		if err := fc.Verify(); err != nil {
			return SimplexResult{Err: fmt.Errorf("internal error: generated invalid Farkas cert: %w", err)}
		}
		return SimplexResult{Feasible: false, Farkas: fc}
	}

	// Feasible! Extract exact rational model.
	// If any basic variable has an infinitesimal component s != 0, pick a sufficiently small
	// positive rational epsilon so that every constraint (including strict ones) is satisfied strictly!
	rawC := make([]*big.Rat, numCols)
	rawS := make([]*big.Rat, numCols)
	for c := 0; c < numCols; c++ {
		rawC[c] = big.NewRat(0, 1)
		rawS[c] = big.NewRat(0, 1)
	}
	for i := 0; i < m; i++ {
		b := basis[i]
		if b != auxCol {
			rawC[b] = ratCopy(rhs[i].c)
			rawS[b] = ratCopy(rhs[i].s)
		}
	}

	// Build base assignment c_j = rawC[2*j] - rawC[2*j+1] and slope s_j = rawS[2*j] - rawS[2*j+1].
	xC := make([]*big.Rat, n)
	xS := make([]*big.Rat, n)
	hasInf := false
	for j := 0; j < n; j++ {
		xC[j] = new(big.Rat).Sub(rawC[2*j], rawC[2*j+1])
		xS[j] = new(big.Rat).Sub(rawS[2*j], rawS[2*j+1])
		if xS[j].Sign() != 0 {
			hasInf = true
		}
	}

	eps := big.NewRat(1, 1)
	if hasInf {
		// Compute a strictly positive eps small enough that for every row:
		//   a · (xC + eps*xS) <= rhs.c  (and < if strict).
		// If a·xC < rhs.c and a·xS > 0, require eps <= (rhs.c - a·xC) / (2 * a·xS).
		for _, r := range rows {
			dotC := big.NewRat(0, 1)
			dotS := big.NewRat(0, 1)
			for v, coeff := range r.Coeffs {
				j := varIdx[v]
				dotC.Add(dotC, new(big.Rat).Mul(coeff, xC[j]))
				dotS.Add(dotS, new(big.Rat).Mul(coeff, xS[j]))
			}
			gap := new(big.Rat).Sub(ratCopy(r.RHS), dotC)
			if gap.Sign() > 0 && dotS.Sign() > 0 {
				bound := new(big.Rat).Quo(gap, new(big.Rat).Mul(big.NewRat(2, 1), dotS))
				if bound.Cmp(eps) < 0 {
					eps = bound
				}
			}
		}
	}

	model := make(map[string]*big.Rat, n)
	for j, v := range vars {
		val := new(big.Rat).Set(xC[j])
		if hasInf && xS[j].Sign() != 0 {
			val.Add(val, new(big.Rat).Mul(eps, xS[j]))
		}
		model[v] = val
	}

	return SimplexResult{Feasible: true, Model: model}
}
