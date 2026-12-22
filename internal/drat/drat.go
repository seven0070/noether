package drat

import (
	"fmt"
	"io"
	"slices"
	"strconv"
	"strings"
	"time"
)

const defV, defC, defS = 1_000_000, 10_000_000, 10_000_000

func parseStream(r io.Reader, dr bool, nv int, o Options) (int, [][]int32, []Step, error) {
	data, err := io.ReadAll(io.LimitReader(r, 256<<20+1))
	if err != nil || len(data) > 256<<20 || (dr && (nv < 0 || nv > defV || (o.MaxVars > 0 && nv > o.MaxVars))) {
		return 0, nil, nil, fmt.Errorf("drat: bad input/size/numVars")
	}
	hdr, inCl, del, cs, st, cur := dr, false, false, [][]int32(nil), []Step(nil), []int32(nil)
	for _, raw := range strings.Split(string(data), "\n") {
		if s := strings.TrimSpace(raw); s == "" || s[0] == 'c' {
			continue
		} else if f := strings.Fields(s); !dr && f[0] == "p" {
			if len(f) != 4 || hdr || inCl || f[1] != "cnf" {
				return 0, nil, nil, fmt.Errorf("drat: bad header %q", s)
			}
			v, e1 := strconv.ParseInt(f[2], 10, 64)
			if c, e2 := strconv.ParseInt(f[3], 10, 64); e1 != nil || e2 != nil || v < 0 || c < 0 || v > defV || (o.MaxVars > 0 && v > int64(o.MaxVars)) || c > defC || (o.MaxClauses > 0 && c > int64(o.MaxClauses)) {
				return 0, nil, nil, fmt.Errorf("drat: bad header %q", s)
			}
			nv, hdr = int(v), true
		} else if !hdr {
			return 0, nil, nil, fmt.Errorf("drat: missing header")
		} else {
			for _, tok := range f {
				if !dr && tok == "%" && !inCl {
					return nv, cs, st, nil
				} else if (!dr && tok == "%") || (dr && inCl && tok == "d") {
					return 0, nil, nil, fmt.Errorf("drat: bad token %q", tok)
				} else if dr && tok == "d" {
					del, inCl = true, true
				} else if v, e := strconv.ParseInt(tok, 10, 64); e != nil || v == -1<<63 || v > int64(nv) || v < -int64(nv) {
					return 0, nil, nil, fmt.Errorf("drat: bad lit %q", tok)
				} else if v == 0 && ((!dr && (len(cs) >= defC || (o.MaxClauses > 0 && len(cs) >= o.MaxClauses))) || (dr && (len(st) >= defS || (o.MaxSteps > 0 && len(st) >= o.MaxSteps)))) {
					return 0, nil, nil, fmt.Errorf("drat: limit exceeded")
				} else if v == 0 {
					if dr {
						st = append(st, Step{del, cur})
					} else {
						cs = append(cs, cur)
					}
					cur, del, inCl = nil, false, false
				} else if inCl = true; v > 0 && !slices.Contains(cur, int32((v-1)<<1)) {
					cur = append(cur, int32((v-1)<<1))
				} else if v < 0 && !slices.Contains(cur, int32((-v-1)<<1)|1) {
					cur = append(cur, int32((-v-1)<<1)|1)
				}
			}
		}
	}
	if !hdr || inCl {
		return 0, nil, nil, fmt.Errorf("drat: malformed input")
	}
	return nv, cs, st, nil
}
func ParseDIMACS(r io.Reader, opts Options) (nv int, cs [][]int32, err error) {
	nv, cs, _, err = parseStream(r, false, 0, opts)
	return
}
func ParseDRAT(r io.Reader, numVars int, opts Options) (st []Step, err error) {
	_, _, st, err = parseStream(r, true, numVars, opts)
	return
}
func FormatDIMACS(numVars int, clauses [][]int32) string {
	var b strings.Builder
	for _, c := range clauses {
		b.WriteString(FormatDRAT([]Step{{Clause: c}}))
	}
	return fmt.Sprintf("p cnf %d %d\n%s", numVars, len(clauses), b.String())
}
func FormatDRAT(steps []Step) string {
	var b strings.Builder
	for _, s := range steps {
		if s.Delete {
			b.WriteString("d ")
		}
		for _, l := range s.Clause {
			fmt.Fprintf(&b, "%d ", (int(l>>1)+1)*(1-2*int(l&1)))
		}
		b.WriteString("0\n")
	}
	return b.String()
}
func VerifyModel(numVars int, orig [][]int32, model []bool) error {
	if numVars < 0 || numVars > defV || len(model) != numVars || slices.ContainsFunc(orig, func(c []int32) bool {
		return slices.ContainsFunc(c, func(l int32) bool { return l < 0 || int(l>>1) >= numVars }) || !slices.ContainsFunc(c, func(l int32) bool { return model[l>>1] != (l&1 == 1) })
	}) {
		return fmt.Errorf("drat: invalid model")
	}
	return nil
}
func Verify(numVars int, orig [][]int32, steps []Step, opts Options) (res VerifyResult, err error) {
	if numVars < 0 || numVars > defV || (opts.MaxVars > 0 && numVars > opts.MaxVars) || len(orig) > defC || (opts.MaxClauses > 0 && len(orig) > opts.MaxClauses) || len(steps) > defS || (opts.MaxSteps > 0 && len(steps) > opts.MaxSteps) {
		return res, fmt.Errorf("drat: bounds exceeded")
	}
	db, units, watches, occ := [][]int32{}, []int32{}, make([][]int32, 2*numVars), make([][]int32, 2*numVars)
	assign, trail, qhead, counts, idByKey, emptyNet, dead, dirty, sk, kb := make([]int8, numVars), make([]int32, 0, numVars), 0, map[string]int{}, map[string]int32{}, 0, false, false, make([]int32, 0, 32), make([]byte, 0, 128)
	lv := func(l int32) int8 { return assign[l>>1] * (1 - 2*int8(l&1)) }
	enq := func(l int32) bool {
		if v := lv(l); v != 0 {
			return v > 0
		}
		assign[l>>1], trail = 1-2*int8(l&1), append(trail, l)
		return true
	}
	rew := func(m, q int) {
		for _, tr := range trail[m:] {
			assign[tr>>1] = 0
		}
		trail, qhead = trail[:m], q
	}
	bcp := func(c []int32, skip int32) (bool, error) {
		for _, l := range c {
			if l != skip && !enq(l^1) {
				return true, nil
			}
		}
		for qhead < len(trail) {
			fp, j, ws := trail[qhead]^1, 0, watches[trail[qhead]^1]
			qhead++
			for i, cid := range ws {
				if cl := db[cid]; cl != nil {
					if res.PropSteps++; opts.MaxPropSteps > 0 && res.PropSteps > opts.MaxPropSteps {
						return true, fmt.Errorf("drat: prop limit")
					}
					if cl[0] == fp {
						cl[0], cl[1] = cl[1], cl[0]
					}
					if lv(cl[0]) > 0 {
						ws[j], j = cid, j+1
						continue
					}
					if k := slices.IndexFunc(cl[2:], func(l int32) bool { return lv(l) >= 0 }); k >= 0 {
						cl[1], cl[k+2] = cl[k+2], cl[1]
						watches[cl[1]] = append(watches[cl[1]], cid)
					} else if ws[j], j = cid, j+1; !enq(cl[0]) {
						watches[fp] = ws[:j+copy(ws[j:], ws[i+1:])]
						return true, nil
					}
				}
			}
			watches[fp] = ws[:j]
		}
		return false, nil
	}
	for i := -len(orig); i < len(steps); i++ {
		s := Step{}
		if i < 0 {
			s.Clause = orig[i+len(orig)]
		} else if i&1023 == 0 && !opts.Deadline.IsZero() && time.Now().After(opts.Deadline) {
			return res, fmt.Errorf("drat: deadline at %d", i)
		} else {
			s = steps[i]
		}
		if slices.ContainsFunc(s.Clause, func(l int32) bool { return l < 0 || int(l>>1) >= numVars }) {
			return res, fmt.Errorf("drat: lit oob at %d", i)
		}
		norm, taut := make([]int32, 0, len(s.Clause)), false
		for _, l := range s.Clause {
			if taut = taut || slices.Contains(norm, l^1); !taut && !slices.Contains(norm, l) {
				norm = append(norm, l)
			}
		}
		if taut {
			continue
		}
		sk, kb = append(sk[:0], norm...), kb[:0]
		slices.Sort(sk)
		for _, l := range sk {
			kb = append(kb, byte(l), byte(l>>8), byte(l>>16), byte(l>>24))
		}
		key := string(kb)
		if s.Delete {
			if cnt := counts[key]; cnt == 0 && !opts.AllowDanglingDelete {
				return res, fmt.Errorf("drat: dangling delete at %d", i)
			} else if cnt == 0 {
				continue
			} else if counts[key] = cnt - 1; cnt == 1 {
				if len(norm) > 0 {
					db[idByKey[key]] = nil
				}
				dirty = dirty || len(norm) <= 1 || len(trail) > 0 || dead
			}
			if len(norm) == 0 && emptyNet > 0 {
				emptyNet--
			}
			res.DelSteps++
			continue
		}
		if i >= 0 {
			if dirty {
				rew(0, 0)
				j := 0
				dead, dirty = counts[""] > 0, false
				for _, id := range units {
					if db[id] != nil {
						units[j], j, dead = id, j+1, dead || !enq(db[id][0])
					}
				}
				if units = units[:j]; !dead {
					if dead, err = bcp(nil, -1); err != nil {
						return
					}
				}
			}
			if dead {
				res.RUPSteps++
			} else if mark, mq := len(trail), qhead; true {
				if ok, e := bcp(norm, -1); e != nil {
					return res, e
				} else if ok {
					res.RUPSteps++
				} else if len(norm) == 0 {
					return res, fmt.Errorf("drat: empty clause not RUP at %d", i)
				} else {
					for oi, did := range occ[norm[0]^1] {
						if oi&1023 == 0 && !opts.Deadline.IsZero() && time.Now().After(opts.Deadline) {
							return res, fmt.Errorf("drat: deadline at %d", i)
						} else if cl := db[did]; cl != nil && !slices.ContainsFunc(cl, func(q int32) bool { return q != norm[0]^1 && slices.Contains(norm, q^1) }) {
							dm, dq := len(trail), qhead
							if dok, e := bcp(cl, norm[0]^1); e != nil || !dok {
								return res, fmt.Errorf("drat: step %d not RUP/RAT (%v)", i, e)
							}
							rew(dm, dq)
						}
					}
					res.RATSteps++
				}
				rew(mark, mq)
			}
			if len(norm) == 0 {
				emptyNet++
			}
		}
		if counts[key]++; counts[key] > 1 {
			continue
		} else if len(norm) == 0 {
			dirty = true
			continue
		}
		id := int32(len(db))
		db, idByKey[key] = append(db, norm), id
		for _, l := range norm {
			occ[l] = append(occ[l], id)
		}
		if len(norm) == 1 {
			units, dirty = append(units, id), true
		} else {
			if len(trail) > 0 {
				slices.SortFunc(norm, func(a, b int32) int { return int(lv(b) - lv(a)) })
				dirty = dirty || (lv(norm[0]) <= 0 && lv(norm[1]) < 0)
			}
			watches[norm[0]], watches[norm[1]] = append(watches[norm[0]], id), append(watches[norm[1]], id)
		}
	}
	if res.Valid = emptyNet > 0; !res.Valid {
		err = fmt.Errorf("drat: missing terminal empty clause")
	}
	return
}
