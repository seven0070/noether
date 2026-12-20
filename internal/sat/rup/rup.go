// Package rup is the isolated, stdlib-only TCB verifier for RUP UNSAT proofs and SAT models.
package rup

import (
	"fmt"
	"slices"
)

// Clause is a disjunction of encoded literals: lit = (var<<1)|sign (0-indexed var, sign=1 negated).
type Clause []int32

func Lit(v int, neg bool) int32 {
	if neg {
		return int32(v<<1) | 1
	}
	return int32(v << 1)
}
func Neg(l int32) int32             { return l ^ 1 }
func LitVar(l int32) int            { return int(l >> 1) }
func LitNeg(l int32) bool           { return (l & 1) == 1 }
func litVal(a []int8, l int32) int8 { return a[l>>1] * (1 - 2*int8(l&1)) }

func checkBounds(numVars int, cs []Clause, lbl string) error {
	for i, c := range cs {
		for _, l := range c {
			if l < 0 || int(l>>1) >= numVars {
				return fmt.Errorf("rup: %s clause %d lit %d out of range", lbl, i, l)
			}
		}
	}
	return nil
}

// VerifyModel independently verifies that assignment satisfies every clause in orig.
func VerifyModel(numVars int, orig []Clause, assignment []bool) error {
	if numVars < 0 || numVars > 1_000_000 || len(assignment) != numVars {
		return fmt.Errorf("rup: invalid model length %d for numVars=%d", len(assignment), numVars)
	}
	if err := checkBounds(numVars, orig, "orig"); err != nil {
		return err
	}
	for i, c := range orig {
		ok := false
		for _, l := range c {
			ok = ok || assignment[l>>1] != ((l&1) == 1)
		}
		if !ok {
			return fmt.Errorf("rup: clause %d unsatisfied by model", i)
		}
	}
	return nil
}

// VerifyUNSAT independently verifies that trace derives [] from orig via RUP only.
func VerifyUNSAT(numVars int, orig []Clause, trace []Clause) error {
	if numVars < 0 || numVars > 1_000_000 {
		return fmt.Errorf("rup: invalid numVars %d", numVars)
	}
	if err := checkBounds(numVars, orig, "orig"); err != nil {
		return err
	}
	if err := checkBounds(numVars, trace, "trace"); err != nil {
		return err
	}
	var db []Clause
	watches, assign, trail, qhead, dead := make([][]int32, 2*numVars), make([]int8, numVars), []int32{}, 0, false
	enq := func(l int32) bool {
		if v := litVal(assign, l); v != 0 {
			return v > 0
		}
		assign[l>>1], trail = 1-2*int8(l&1), append(trail, l)
		return true
	}
	bcp := func() bool {
		for qhead < len(trail) {
			fp := trail[qhead] ^ 1
			qhead++
			ws, j := watches[fp], 0
			for i, cid := range ws {
				c := db[cid]
				if c[0] == fp {
					c[0], c[1] = c[1], c[0]
				}
				if litVal(assign, c[0]) > 0 {
					ws[j], j = cid, j+1
					continue
				}
				k := 2
				for k < len(c) && litVal(assign, c[k]) < 0 {
					k++
				}
				if k < len(c) {
					c[1], c[k] = c[k], c[1]
					watches[c[1]] = append(watches[c[1]], cid)
					continue
				}
				ws[j], j = cid, j+1
				if !enq(c[0]) {
					watches[fp] = ws[:j+copy(ws[j:], ws[i+1:])]
					return false
				}
			}
			watches[fp] = ws[:j]
		}
		return true
	}
	add := func(raw Clause) {
		var c Clause
		for _, l := range raw {
			if v := litVal(assign, l); v > 0 || slices.Contains(c, l^1) {
				return
			} else if v == 0 && !slices.Contains(c, l) {
				c = append(c, l)
			}
		}
		if len(c) == 0 {
			dead = true
		} else if len(c) == 1 {
			dead = dead || !enq(c[0])
		} else {
			cid := int32(len(db))
			db, watches[c[0]], watches[c[1]] = append(db, c), append(watches[c[0]], cid), append(watches[c[1]], cid)
		}
	}
	for _, c := range orig {
		add(c)
	}
	for i, c := range trace {
		if dead = dead || !bcp(); !dead {
			mark, mq, ok := len(trail), qhead, false
			for _, l := range c {
				ok = ok || !enq(l^1)
			}
			ok = ok || !bcp()
			for _, p := range trail[mark:] {
				assign[p>>1] = 0
			}
			if trail, qhead = trail[:mark], mq; !ok {
				return fmt.Errorf("rup: trace clause %d is not RUP", i)
			}
		}
		if len(c) == 0 {
			return nil
		}
		add(c)
	}
	return fmt.Errorf("rup: trace ended without deriving empty clause")
}
