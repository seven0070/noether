package codegen

const runtimeSymSource = `
// ---- Standalone Symbolic / Exact Multivariate Polynomial / Interval / Mechanics / Buckingham Pi Runtime ----

type noeSymKind int

const (
	noeSymNum noeSymKind = iota
	noeSymVarK
	noeSymAddK
	noeSymSubK
	noeSymMulK
	noeSymDivK
	noeSymPowK
	noeSymNegK
	noeSymSqrtK
)

type noeSym struct {
	kind noeSymKind
	num  *noebig.Rat
	name string
	l, r *noeSym
	exp  int64
}

func noeSymI(n int64) *noeSym         { return &noeSym{kind: noeSymNum, num: noebig.NewRat(n, 1)} }
func noeSymR(r *noebig.Rat) *noeSym   { return &noeSym{kind: noeSymNum, num: new(noebig.Rat).Set(r)} }
func noeSymVar(s string) *noeSym      { return &noeSym{kind: noeSymVarK, name: s} }
func noeSymAdd(a, b *noeSym) *noeSym  { return &noeSym{kind: noeSymAddK, l: a, r: b} }
func noeSymSub(a, b *noeSym) *noeSym  { return &noeSym{kind: noeSymSubK, l: a, r: b} }
func noeSymMul(a, b *noeSym) *noeSym  { return &noeSym{kind: noeSymMulK, l: a, r: b} }
func noeSymDiv(a, b *noeSym) *noeSym  { return &noeSym{kind: noeSymDivK, l: a, r: b} }
func noeSymPow(a *noeSym, e int64) *noeSym { return &noeSym{kind: noeSymPowK, l: a, exp: e} }
func noeSymNeg(a *noeSym) *noeSym     { return &noeSym{kind: noeSymNegK, l: a} }
func noeSymSqrt(a *noeSym) *noeSym    { return &noeSym{kind: noeSymSqrtK, l: a} }

func (s *noeSym) noeFmt() string {
	if rf, ok := noeSymToRatFunc(s); ok {
		return rf.format()
	}
	return s.rawStr()
}

func (s *noeSym) rawStr() string {
	switch s.kind {
	case noeSymNum:
		return s.num.RatString()
	case noeSymVarK:
		return s.name
	case noeSymNegK:
		return "-" + s.l.rawStr()
	case noeSymAddK:
		return "(" + s.l.rawStr() + " + " + s.r.rawStr() + ")"
	case noeSymSubK:
		return "(" + s.l.rawStr() + " - " + s.r.rawStr() + ")"
	case noeSymMulK:
		return "(" + s.l.rawStr() + "*" + s.r.rawStr() + ")"
	case noeSymDivK:
		return "(" + s.l.rawStr() + "/" + s.r.rawStr() + ")"
	case noeSymPowK:
		return "(" + s.l.rawStr() + "^" + strconv.FormatInt(s.exp, 10) + ")"
	case noeSymSqrtK:
		return "sqrt(" + s.l.rawStr() + ")"
	}
	return "0"
}

func (s *noeSym) noeEq(o any) bool {
	y, ok := o.(*noeSym)
	if !ok {
		return false
	}
	r1, ok1 := noeSymToRatFunc(s)
	r2, ok2 := noeSymToRatFunc(y)
	if ok1 && ok2 {
		diff := noeRFSub(r1, r2)
		return diff.num.isZero()
	}
	return s.rawStr() == y.rawStr()
}

// ---- Exact Multivariate Polynomial over Q ----

type noeVarPow struct {
	v string
	e int
}

type noeMono struct {
	vars []noeVarPow // sorted by v, e > 0
}

func (m noeMono) key() string {
	if len(m.vars) == 0 {
		return ""
	}
	var b strings.Builder
	for i, vp := range m.vars {
		if i > 0 {
			b.WriteByte('*')
		}
		b.WriteString(vp.v)
		if vp.e > 1 {
			b.WriteByte('^')
			b.WriteString(strconv.Itoa(vp.e))
		}
	}
	return b.String()
}

func noeMonoMul(a, b noeMono) noeMono {
	var out []noeVarPow
	i, j := 0, 0
	for i < len(a.vars) && j < len(b.vars) {
		if a.vars[i].v == b.vars[j].v {
			out = append(out, noeVarPow{v: a.vars[i].v, e: a.vars[i].e + b.vars[j].e})
			i++
			j++
		} else if a.vars[i].v < b.vars[j].v {
			out = append(out, a.vars[i])
			i++
		} else {
			out = append(out, b.vars[j])
			j++
		}
	}
	out = append(out, a.vars[i:]...)
	out = append(out, b.vars[j:]...)
	return noeMono{vars: out}
}

func noeMonoDiv(a, b noeMono) (noeMono, bool) {
	var out []noeVarPow
	i, j := 0, 0
	for i < len(a.vars) && j < len(b.vars) {
		if a.vars[i].v == b.vars[j].v {
			if a.vars[i].e < b.vars[j].e {
				return noeMono{}, false
			}
			if a.vars[i].e > b.vars[j].e {
				out = append(out, noeVarPow{v: a.vars[i].v, e: a.vars[i].e - b.vars[j].e})
			}
			i++
			j++
		} else if a.vars[i].v < b.vars[j].v {
			out = append(out, a.vars[i])
			i++
		} else {
			return noeMono{}, false
		}
	}
	if j < len(b.vars) {
		return noeMono{}, false
	}
	out = append(out, a.vars[i:]...)
	return noeMono{vars: out}, true
}

func noeMonoGcd(a, b noeMono) noeMono {
	var out []noeVarPow
	i, j := 0, 0
	for i < len(a.vars) && j < len(b.vars) {
		if a.vars[i].v == b.vars[j].v {
			e := a.vars[i].e
			if b.vars[j].e < e {
				e = b.vars[j].e
			}
			out = append(out, noeVarPow{v: a.vars[i].v, e: e})
			i++
			j++
		} else if a.vars[i].v < b.vars[j].v {
			i++
		} else {
			j++
		}
	}
	return noeMono{vars: out}
}

type noePolyTerm struct {
	m noeMono
	c *noebig.Rat
}

type noePoly struct {
	terms map[string]noePolyTerm
}

func noePolyZero() noePoly { return noePoly{terms: map[string]noePolyTerm{}} }

func noePolyConst(r *noebig.Rat) noePoly {
	p := noePolyZero()
	if r.Sign() != 0 {
		p.terms[""] = noePolyTerm{m: noeMono{}, c: new(noebig.Rat).Set(r)}
	}
	return p
}

func noePolyVar(v string) noePoly {
	p := noePolyZero()
	m := noeMono{vars: []noeVarPow{{v: v, e: 1}}}
	p.terms[m.key()] = noePolyTerm{m: m, c: noebig.NewRat(1, 1)}
	return p
}

func (p noePoly) isZero() bool { return len(p.terms) == 0 }

func (p noePoly) addTerm(m noeMono, c *noebig.Rat) {
	if c.Sign() == 0 {
		return
	}
	k := m.key()
	if old, ok := p.terms[k]; ok {
		s := new(noebig.Rat).Add(old.c, c)
		if s.Sign() == 0 {
			delete(p.terms, k)
		} else {
			p.terms[k] = noePolyTerm{m: m, c: s}
		}
	} else {
		p.terms[k] = noePolyTerm{m: m, c: new(noebig.Rat).Set(c)}
	}
}

func noePolyAdd(a, b noePoly) noePoly {
	out := noePolyZero()
	for _, t := range a.terms {
		out.addTerm(t.m, t.c)
	}
	for _, t := range b.terms {
		out.addTerm(t.m, t.c)
	}
	return out
}

func noePolySub(a, b noePoly) noePoly {
	out := noePolyZero()
	for _, t := range a.terms {
		out.addTerm(t.m, t.c)
	}
	for _, t := range b.terms {
		out.addTerm(t.m, new(noebig.Rat).Neg(t.c))
	}
	return out
}

func noePolyNeg(a noePoly) noePoly {
	out := noePolyZero()
	for _, t := range a.terms {
		out.addTerm(t.m, new(noebig.Rat).Neg(t.c))
	}
	return out
}

func noePolyMul(a, b noePoly) noePoly {
	out := noePolyZero()
	for _, ta := range a.terms {
		for _, tb := range b.terms {
			out.addTerm(noeMonoMul(ta.m, tb.m), new(noebig.Rat).Mul(ta.c, tb.c))
		}
	}
	return out
}

func noePolyPow(a noePoly, e int64) noePoly {
	res := noePolyConst(noebig.NewRat(1, 1))
	base := a
	for e > 0 {
		if e&1 == 1 {
			res = noePolyMul(res, base)
		}
		e >>= 1
		if e > 0 {
			base = noePolyMul(base, base)
		}
	}
	return res
}

func (p noePoly) sortedTerms() []noePolyTerm {
	ts := make([]noePolyTerm, 0, len(p.terms))
	for _, t := range p.terms {
		ts = append(ts, t)
	}
	for i := 1; i < len(ts); i++ {
		for j := i; j > 0 && ts[j].m.key() < ts[j-1].m.key(); j-- {
			ts[j], ts[j-1] = ts[j-1], ts[j]
		}
	}
	return ts
}

func (p noePoly) vars() []string {
	seen := map[string]bool{}
	var vs []string
	for _, t := range p.terms {
		for _, vp := range t.m.vars {
			if !seen[vp.v] {
				seen[vp.v] = true
				vs = append(vs, vp.v)
			}
		}
	}
	for i := 1; i < len(vs); i++ {
		for j := i; j > 0 && vs[j] < vs[j-1]; j-- {
			vs[j], vs[j-1] = vs[j-1], vs[j]
		}
	}
	return vs
}

func (p noePoly) eval(env map[string]*noebig.Rat) *noebig.Rat {
	sum := noebig.NewRat(0, 1)
	for _, t := range p.terms {
		val := new(noebig.Rat).Set(t.c)
		for _, vp := range t.m.vars {
			v := env[vp.v]
			if v == nil {
				v = noebig.NewRat(0, 1)
			}
			for k := 0; k < vp.e; k++ {
				val.Mul(val, v)
			}
		}
		sum.Add(sum, val)
	}
	return sum
}

func (m noeMono) fmtStr() string {
	var parts []string
	for _, vp := range m.vars {
		if vp.e == 1 {
			parts = append(parts, vp.v)
		}
	}
	for _, vp := range m.vars {
		if vp.e > 1 {
			parts = append(parts, vp.v+"^"+strconv.Itoa(vp.e))
		}
	}
	return strings.Join(parts, "*")
}

func (p noePoly) format() string {
	if p.isZero() {
		return "0"
	}
	ts := p.sortedTerms()
	var b strings.Builder
	for i, t := range ts {
		neg := t.c.Sign() < 0
		absC := new(noebig.Rat).Abs(t.c)
		if i > 0 {
			if neg {
				b.WriteString(" - ")
			} else {
				b.WriteString(" + ")
			}
		} else if neg {
			b.WriteByte('-')
		}
		mk := t.m.fmtStr()
		if mk == "" {
			b.WriteString(absC.RatString())
		} else if absC.Cmp(noebig.NewRat(1, 1)) == 0 {
			b.WriteString(mk)
		} else if absC.IsInt() {
			b.WriteString(absC.Num().String())
			b.WriteByte('*')
			b.WriteString(mk)
		} else {
			b.WriteString("(")
			b.WriteString(absC.RatString())
			b.WriteString(")*")
			b.WriteString(mk)
		}
	}
	return b.String()
}

// ---- Rational Function num / den ----

type noeRatFunc struct {
	num noePoly
	den noePoly
}

func noeRFNormalize(num, den noePoly) noeRatFunc {
	if num.isZero() {
		return noeRatFunc{num: noePolyZero(), den: noePolyConst(noebig.NewRat(1, 1))}
	}
	// Cancel common monomial factor
	var common noeMono
	first := true
	for _, t := range num.terms {
		if first {
			common = t.m
			first = false
		} else {
			common = noeMonoGcd(common, t.m)
		}
	}
	for _, t := range den.terms {
		common = noeMonoGcd(common, t.m)
	}
	if len(common.vars) > 0 {
		nn := noePolyZero()
		for _, t := range num.terms {
			m, _ := noeMonoDiv(t.m, common)
			nn.addTerm(m, t.c)
		}
		dd := noePolyZero()
		for _, t := range den.terms {
			m, _ := noeMonoDiv(t.m, common)
			dd.addTerm(m, t.c)
		}
		num, den = nn, dd
	}
	// Normalize denominator leading coefficient to 1 if single term or positive
	dts := den.sortedTerms()
	if len(dts) > 0 {
		lc := dts[0].c
		if len(dts) == 1 && len(dts[0].m.vars) == 0 {
			// Divide num by scalar den
			inv := new(noebig.Rat).Inv(lc)
			nn := noePolyZero()
			for _, t := range num.terms {
				nn.addTerm(t.m, new(noebig.Rat).Mul(t.c, inv))
			}
			return noeRatFunc{num: nn, den: noePolyConst(noebig.NewRat(1, 1))}
		}
		if lc.Sign() < 0 {
			num = noePolyNeg(num)
			den = noePolyNeg(den)
		}
	}
	return noeRatFunc{num: num, den: den}
}

func noeRFAdd(a, b noeRatFunc) noeRatFunc {
	return noeRFNormalize(noePolyAdd(noePolyMul(a.num, b.den), noePolyMul(b.num, a.den)), noePolyMul(a.den, b.den))
}
func noeRFSub(a, b noeRatFunc) noeRatFunc {
	return noeRFNormalize(noePolySub(noePolyMul(a.num, b.den), noePolyMul(b.num, a.den)), noePolyMul(a.den, b.den))
}
func noeRFMul(a, b noeRatFunc) noeRatFunc {
	return noeRFNormalize(noePolyMul(a.num, b.num), noePolyMul(a.den, b.den))
}
func noeRFDiv(a, b noeRatFunc) noeRatFunc {
	if b.num.isZero() {
		noeFail("E_DIV_ZERO", "symbolic division by zero")
	}
	return noeRFNormalize(noePolyMul(a.num, b.den), noePolyMul(a.den, b.num))
}

func noeSymToRatFunc(s *noeSym) (noeRatFunc, bool) {
	switch s.kind {
	case noeSymNum:
		return noeRatFunc{num: noePolyConst(s.num), den: noePolyConst(noebig.NewRat(1, 1))}, true
	case noeSymVarK:
		return noeRatFunc{num: noePolyVar(s.name), den: noePolyConst(noebig.NewRat(1, 1))}, true
	case noeSymNegK:
		a, ok := noeSymToRatFunc(s.l)
		if !ok {
			return noeRatFunc{}, false
		}
		return noeRatFunc{num: noePolyNeg(a.num), den: a.den}, true
	case noeSymAddK:
		a, ok1 := noeSymToRatFunc(s.l)
		b, ok2 := noeSymToRatFunc(s.r)
		if !ok1 || !ok2 {
			return noeRatFunc{}, false
		}
		return noeRFAdd(a, b), true
	case noeSymSubK:
		a, ok1 := noeSymToRatFunc(s.l)
		b, ok2 := noeSymToRatFunc(s.r)
		if !ok1 || !ok2 {
			return noeRatFunc{}, false
		}
		return noeRFSub(a, b), true
	case noeSymMulK:
		a, ok1 := noeSymToRatFunc(s.l)
		b, ok2 := noeSymToRatFunc(s.r)
		if !ok1 || !ok2 {
			return noeRatFunc{}, false
		}
		return noeRFMul(a, b), true
	case noeSymDivK:
		a, ok1 := noeSymToRatFunc(s.l)
		b, ok2 := noeSymToRatFunc(s.r)
		if !ok1 || !ok2 {
			return noeRatFunc{}, false
		}
		return noeRFDiv(a, b), true
	case noeSymPowK:
		a, ok := noeSymToRatFunc(s.l)
		if !ok {
			return noeRatFunc{}, false
		}
		if s.exp >= 0 {
			return noeRFNormalize(noePolyPow(a.num, s.exp), noePolyPow(a.den, s.exp)), true
		}
		return noeRFNormalize(noePolyPow(a.den, -s.exp), noePolyPow(a.num, -s.exp)), true
	}
	return noeRatFunc{}, false
}

func (rf noeRatFunc) format() string {
	if rf.num.isZero() {
		return "0"
	}
	if len(rf.den.terms) == 1 {
		for _, dt := range rf.den.terms {
			if len(dt.m.vars) == 0 && dt.c.Cmp(noebig.NewRat(1, 1)) == 0 {
				return rf.num.format()
			}
		}
	}
	// Format term-by-term if denominator is a single monomial
	if len(rf.den.terms) == 1 {
		var dm noePolyTerm
		for _, t := range rf.den.terms {
			dm = t
		}
		ts := rf.num.sortedTerms()
		var b strings.Builder
		for i, t := range ts {
			// Divide term t by dm
			c := new(noebig.Rat).Quo(t.c, dm.c)
			neg := c.Sign() < 0
			absC := new(noebig.Rat).Abs(c)
			if i > 0 {
				if neg {
					b.WriteString(" - ")
				} else {
					b.WriteString(" + ")
				}
			} else if neg {
				b.WriteByte('-')
			}
			g := noeMonoGcd(t.m, dm.m)
			nm, _ := noeMonoDiv(t.m, g)
			dn, _ := noeMonoDiv(dm.m, g)
			// numerator string
			numStr := ""
			nk := nm.fmtStr()
			if nk == "" {
				numStr = absC.Num().String()
			} else if absC.Num().Cmp(noebig.NewInt(1)) == 0 {
				numStr = nk
			} else {
				numStr = absC.Num().String() + "*" + nk
			}
			// denominator string
			dk := dn.fmtStr()
			denFactors := 0
			denStr := ""
			if absC.Denom().Cmp(noebig.NewInt(1)) != 0 {
				denStr = absC.Denom().String()
				denFactors++
			}
			if dk != "" {
				if denStr != "" {
					denStr += "*" + dk
					denFactors++
				} else {
					denStr = dk
				}
				denFactors += len(dn.vars) - 1
			}
			if denStr == "" {
				b.WriteString(numStr)
			} else if denFactors > 1 || strings.Contains(denStr, "*") {
				b.WriteString(numStr + "/(" + denStr + ")")
			} else {
				b.WriteString(numStr + "/" + denStr)
			}
		}
		return b.String()
	}
	return "(" + rf.num.format() + ")/(" + rf.den.format() + ")"
}

func noeSymToPoly(s *noeSym) (noePoly, bool) {
	rf, ok := noeSymToRatFunc(s)
	if !ok {
		return noePoly{}, false
	}
	if len(rf.den.terms) == 1 {
		for _, t := range rf.den.terms {
			if len(t.m.vars) == 0 && t.c.Cmp(noebig.NewRat(1, 1)) == 0 {
				return rf.num, true
			}
		}
	}
	return noePoly{}, false
}

func noeSymDiff(s *noeSym, v string) *noeSym {
	switch s.kind {
	case noeSymNum:
		return noeSymI(0)
	case noeSymVarK:
		if s.name == v {
			return noeSymI(1)
		}
		return noeSymI(0)
	case noeSymNegK:
		return noeSymNeg(noeSymDiff(s.l, v))
	case noeSymAddK:
		return noeSymAdd(noeSymDiff(s.l, v), noeSymDiff(s.r, v))
	case noeSymSubK:
		return noeSymSub(noeSymDiff(s.l, v), noeSymDiff(s.r, v))
	case noeSymMulK:
		return noeSymAdd(noeSymMul(noeSymDiff(s.l, v), s.r), noeSymMul(s.l, noeSymDiff(s.r, v)))
	case noeSymDivK:
		dl := noeSymDiff(s.l, v)
		dr := noeSymDiff(s.r, v)
		return noeSymDiv(noeSymSub(noeSymMul(dl, s.r), noeSymMul(s.l, dr)), noeSymPow(s.r, 2))
	case noeSymPowK:
		if s.exp == 0 {
			return noeSymI(0)
		}
		return noeSymMul(noeSymMul(noeSymI(s.exp), noeSymPow(s.l, s.exp-1)), noeSymDiff(s.l, v))
	case noeSymSqrtK:
		return noeSymDiv(noeSymDiff(s.l, v), noeSymMul(noeSymI(2), noeSymSqrt(s.l)))
	}
	return noeSymI(0)
}

func noeSymSubst(s *noeSym, env map[string]*noeSym) *noeSym {
	switch s.kind {
	case noeSymNum:
		return s
	case noeSymVarK:
		if rep, ok := env[s.name]; ok {
			return rep
		}
		return s
	case noeSymNegK:
		return noeSymNeg(noeSymSubst(s.l, env))
	case noeSymAddK:
		return noeSymAdd(noeSymSubst(s.l, env), noeSymSubst(s.r, env))
	case noeSymSubK:
		return noeSymSub(noeSymSubst(s.l, env), noeSymSubst(s.r, env))
	case noeSymMulK:
		return noeSymMul(noeSymSubst(s.l, env), noeSymSubst(s.r, env))
	case noeSymDivK:
		return noeSymDiv(noeSymSubst(s.l, env), noeSymSubst(s.r, env))
	case noeSymPowK:
		return noeSymPow(noeSymSubst(s.l, env), s.exp)
	case noeSymSqrtK:
		return noeSymSqrt(noeSymSubst(s.l, env))
	}
	return s
}

func noeSymFromPoly(p noePoly) *noeSym {
	if p.isZero() {
		return noeSymI(0)
	}
	var acc *noeSym
	for _, t := range p.sortedTerms() {
		term := noeSymR(t.c)
		for _, vp := range t.m.vars {
			var f *noeSym
			if vp.e == 1 {
				f = noeSymVar(vp.v)
			} else {
				f = noeSymPow(noeSymVar(vp.v), int64(vp.e))
			}
			term = noeSymMul(term, f)
		}
		if acc == nil {
			acc = term
		} else {
			acc = noeSymAdd(acc, term)
		}
	}
	return acc
}

func noeSymFromRF(rf noeRatFunc) *noeSym {
	if rf.num.isZero() {
		return noeSymI(0)
	}
	if len(rf.den.terms) == 1 {
		for _, dt := range rf.den.terms {
			if len(dt.m.vars) == 0 && dt.c.Cmp(noebig.NewRat(1, 1)) == 0 {
				return noeSymFromPoly(rf.num)
			}
		}
	}
	return noeSymDiv(noeSymFromPoly(rf.num), noeSymFromPoly(rf.den))
}

// ---- poly_eq ----

type noePolyEqRec struct {
	status   noeStatus
	residual *noeSym
	witness  string
	cert     noeCert
}

func noePolyEq(a, b *noeSym) noePolyEqRec {
	rfa, ok1 := noeSymToRatFunc(a)
	rfb, ok2 := noeSymToRatFunc(b)
	if !ok1 || !ok2 {
		noeFail("E_RUNTIME_DOMAIN", "poly_eq() requires polynomial or rational symbolic expressions")
	}
	diff := noeRFSub(rfa, rfb)
	if diff.num.isZero() {
		cert := noeCert{
			kind: "poly_eq",
			verify: func() bool {
				ra, o1 := noeSymToRatFunc(a)
				rb, o2 := noeSymToRatFunc(b)
				return o1 && o2 && noeRFSub(ra, rb).num.isZero()
			},
		}
		return noePolyEqRec{
			status:   noeStatus("PROVED"),
			residual: noeSymI(0),
			witness:  "",
			cert:     cert,
		}
	}
	// Find concrete rational witness where diff.num != 0 and diff.den != 0
	vs := diff.num.vars()
	for _, dv := range diff.den.vars() {
		found := false
		for _, v := range vs {
			if v == dv {
				found = true
				break
			}
		}
		if !found {
			vs = append(vs, dv)
		}
	}
	for i := 1; i < len(vs); i++ {
		for j := i; j > 0 && vs[j] < vs[j-1]; j-- {
			vs[j], vs[j-1] = vs[j-1], vs[j]
		}
	}
	wit := map[string]*noebig.Rat{}
	cands := []int64{1, 2, 3, -1, 5, 7, 11, 13}
	var search func(idx int) bool
	search = func(idx int) bool {
		if idx == len(vs) {
			return diff.den.eval(wit).Sign() != 0 && diff.num.eval(wit).Sign() != 0
		}
		for _, c := range cands {
			wit[vs[idx]] = noebig.NewRat(c, 1)
			if search(idx + 1) {
				return true
			}
		}
		return false
	}
	search(0)
	var parts []string
	for _, v := range vs {
		parts = append(parts, v+"="+wit[v].RatString())
	}
	witStr := strings.Join(parts, ", ")
	witCopy := map[string]*noebig.Rat{}
	for k, v := range wit {
		witCopy[k] = new(noebig.Rat).Set(v)
	}
	cert := noeCert{
		kind: "poly_eq_refuted",
		verify: func() bool {
			return diff.den.eval(witCopy).Sign() != 0 && diff.num.eval(witCopy).Sign() != 0
		},
	}
	return noePolyEqRec{
		status:   noeStatus("REFUTED"),
		residual: noeSymFromRF(diff),
		witness:  witStr,
		cert:     cert,
	}
}

// ---- verify_sos ----

type noeSosTerm struct {
	coeff *noebig.Rat
	poly  *noeSym
}

type noeSosRec struct {
	status noeStatus
	cert   noeCert
}

func noeVerifySos(p *noeSym, terms []noeSosTerm, lower *noebig.Rat) noeSosRec {
	check := func() bool {
		pp, ok := noeSymToPoly(p)
		if !ok {
			return false
		}
		acc := noePolyConst(lower)
		for _, t := range terms {
			if t.coeff.Sign() < 0 {
				return false
			}
			qp, ok := noeSymToPoly(t.poly)
			if !ok {
				return false
			}
			q2 := noePolyMul(qp, qp)
			acc = noePolyAdd(acc, noePolyMul(noePolyConst(t.coeff), q2))
		}
		return noePolySub(pp, acc).isZero()
	}
	ok := check()
	st := noeStatus("PROVED")
	if !ok {
		st = noeStatus("REFUTED")
	}
	return noeSosRec{
		status: st,
		cert:   noeCert{kind: "sos", verify: check},
	}
}

// ---- Outward-rounded 128-bit Interval Arithmetic & bisect_root ----

type noeIv struct {
	lo *noebig.Float
	hi *noebig.Float
}

func noeIvFromRat(r *noebig.Rat) noeIv {
	lo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).SetRat(r)
	hi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).SetRat(r)
	return noeIv{lo: lo, hi: hi}
}

func noeIvFromF64(a, b float64) noeIv {
	if a > b {
		noeFail("E_RUNTIME_DOMAIN", "interval lo > hi")
	}
	lo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).SetFloat64(a)
	hi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).SetFloat64(b)
	return noeIv{lo: lo, hi: hi}
}

func (iv noeIv) loF64() float64 {
	f, acc := iv.lo.Float64()
	if acc == noebig.Above {
		f = math.Nextafter(f, math.Inf(-1))
	}
	return f
}
func (iv noeIv) hiF64() float64 {
	f, acc := iv.hi.Float64()
	if acc == noebig.Below {
		f = math.Nextafter(f, math.Inf(1))
	}
	return f
}
func (iv noeIv) noeFmt() string {
	return "[" + iv.lo.Text('g', 17) + ", " + iv.hi.Text('g', 17) + "]"
}

func noeIvAdd(a, b noeIv) noeIv {
	lo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).Add(a.lo, b.lo)
	hi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Add(a.hi, b.hi)
	return noeIv{lo: lo, hi: hi}
}

func noeIvSub(a, b noeIv) noeIv {
	lo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).Sub(a.lo, b.hi)
	hi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Sub(a.hi, b.lo)
	return noeIv{lo: lo, hi: hi}
}

func noeIvNeg(a noeIv) noeIv {
	lo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).Neg(a.hi)
	hi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Neg(a.lo)
	return noeIv{lo: lo, hi: hi}
}

func noeIvMul(a, b noeIv) noeIv {
	pairs := [4][2]*noebig.Float{{a.lo, b.lo}, {a.lo, b.hi}, {a.hi, b.lo}, {a.hi, b.hi}}
	var lo, hi *noebig.Float
	for i, pr := range pairs {
		pLo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).Mul(pr[0], pr[1])
		pHi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Mul(pr[0], pr[1])
		if i == 0 || pLo.Cmp(lo) < 0 {
			lo = pLo
		}
		if i == 0 || pHi.Cmp(hi) > 0 {
			hi = pHi
		}
	}
	return noeIv{lo: lo, hi: hi}
}

func noeIvDiv(a, b noeIv) noeIv {
	if b.lo.Sign() <= 0 && b.hi.Sign() >= 0 {
		noeFail("E_DIV_ZERO", "interval division by zero")
	}
	one := new(noebig.Float).SetPrec(256).SetInt64(1)
	invLo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).Quo(one, b.hi)
	invHi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Quo(one, b.lo)
	return noeIvMul(a, noeIv{lo: invLo, hi: invHi})
}

func noeIvPow(a noeIv, e int64) noeIv {
	if e == 0 {
		return noeIvFromRat(noebig.NewRat(1, 1))
	}
	if e < 0 {
		return noeIvDiv(noeIvFromRat(noebig.NewRat(1, 1)), noeIvPow(a, -e))
	}
	res := a
	for i := int64(1); i < e; i++ {
		res = noeIvMul(res, a)
	}
	return res
}

func noeSymEvalIv(s *noeSym, v string, x noeIv) noeIv {
	switch s.kind {
	case noeSymNum:
		return noeIvFromRat(s.num)
	case noeSymVarK:
		if s.name == v {
			return x
		}
		noeFail("E_RUNTIME_DOMAIN", "unbound symbol "+s.name+" in interval evaluation")
	case noeSymNegK:
		return noeIvNeg(noeSymEvalIv(s.l, v, x))
	case noeSymAddK:
		return noeIvAdd(noeSymEvalIv(s.l, v, x), noeSymEvalIv(s.r, v, x))
	case noeSymSubK:
		return noeIvSub(noeSymEvalIv(s.l, v, x), noeSymEvalIv(s.r, v, x))
	case noeSymMulK:
		return noeIvMul(noeSymEvalIv(s.l, v, x), noeSymEvalIv(s.r, v, x))
	case noeSymDivK:
		return noeIvDiv(noeSymEvalIv(s.l, v, x), noeSymEvalIv(s.r, v, x))
	case noeSymPowK:
		return noeIvPow(noeSymEvalIv(s.l, v, x), s.exp)
	}
	noeFail("E_RUNTIME_DOMAIN", "unsupported symbol in interval evaluation")
	return noeIv{}
}

type noeRootRec struct {
	status noeStatus
	root   noeIv
	width  float64
	iters  int64
	cert   noeCert
}

func noeBisectRoot(f *noeSym, vSym *noeSym, aR, bR, tolR *noebig.Rat) noeRootRec {
	if vSym.kind != noeSymVarK {
		noeFail("E_TYPE_MISMATCH", "bisect_root() arg 2 must be a symbol variable")
	}
	v := vSym.name
	df := noeSymDiff(f, v)
	lo := new(noebig.Float).SetPrec(256).SetMode(noebig.ToNegativeInf).SetRat(aR)
	hi := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).SetRat(bR)
	tol := new(noebig.Float).SetPrec(256).SetRat(tolR)
	two := new(noebig.Float).SetPrec(256).SetInt64(2)
	var iters int64
	for iters < 250 {
		w := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Sub(hi, lo)
		if w.Cmp(tol) <= 0 {
			break
		}
		iters++
		mid := new(noebig.Float).SetPrec(256).Add(lo, hi)
		mid.Quo(mid, two)
		midIv := noeIv{lo: new(noebig.Float).Set(mid), hi: new(noebig.Float).Set(mid)}
		curIv := noeIv{lo: lo, hi: hi}
		dfIv := noeSymEvalIv(df, v, curIv)
		if dfIv.lo.Sign() > 0 || dfIv.hi.Sign() < 0 {
			fMid := noeSymEvalIv(f, v, midIv)
			step := noeIvDiv(fMid, dfIv)
			next := noeIvSub(midIv, step)
			nLo := lo
			if next.lo.Cmp(nLo) > 0 {
				nLo = next.lo
			}
			nHi := hi
			if next.hi.Cmp(nHi) < 0 {
				nHi = next.hi
			}
			if nLo.Cmp(nHi) <= 0 {
				lo, hi = nLo, nHi
				continue
			}
		}
		fLo := noeSymEvalIv(f, v, noeIv{lo: lo, hi: lo})
		fMid := noeSymEvalIv(f, v, midIv)
		if (fLo.hi.Sign() < 0 && fMid.lo.Sign() > 0) || (fLo.lo.Sign() > 0 && fMid.hi.Sign() < 0) {
			hi = mid
		} else {
			lo = mid
		}
	}
	wBig := new(noebig.Float).SetPrec(256).SetMode(noebig.ToPositiveInf).Sub(hi, lo)
	wF, _ := new(noebig.Float).SetPrec(53).SetMode(noebig.ToPositiveInf).Set(wBig).Float64()
	rootIv := noeIv{lo: lo, hi: hi}
	rLo, _ := lo.Rat(nil)
	rHi, _ := hi.Rat(nil)
	verify := func() bool {
		fL := noeSymEvalIv(f, v, noeIvFromRat(rLo))
		fH := noeSymEvalIv(f, v, noeIvFromRat(rHi))
		return (fL.hi.Sign() < 0 && fH.lo.Sign() > 0) || (fL.lo.Sign() > 0 && fH.hi.Sign() < 0)
	}
	st := noeStatus("CERTIFIED")
	if !verify() {
		st = noeStatus("UNKNOWN")
	}
	return noeRootRec{
		status: st,
		root:   rootIv,
		width:  wF,
		iters:  iters,
		cert:   noeCert{kind: "interval_root", verify: verify},
	}
}

// ---- Analytical Mechanics: euler_lagrange, legendre, hamilton_eqs, poisson ----

type noeHamiltonEqsRec struct {
	qd []*noeSym
	pd []*noeSym
}

func noeSymVarName(s *noeSym) string {
	if s.kind != noeSymVarK {
		noeFail("E_TYPE_MISMATCH", "expected symbol variable")
	}
	return s.name
}

func noeEulerLagrange(L *noeSym, qs, qds []*noeSym) []*noeSym {
	n := len(qs)
	if n != len(qds) {
		noeFail("E_RUNTIME_DOMAIN", "euler_lagrange() qs and qds must have same length")
	}
	qNames := make([]string, n)
	qdNames := make([]string, n)
	qddNames := make([]string, n)
	for i := 0; i < n; i++ {
		qNames[i] = noeSymVarName(qs[i])
		qdNames[i] = noeSymVarName(qds[i])
		qddNames[i] = qdNames[i] + "d"
	}
	out := make([]*noeSym, n)
	for i := 0; i < n; i++ {
		dLdqd := noeSymDiff(L, qdNames[i])
		var dtd *noeSym
		for j := 0; j < n; j++ {
			t1 := noeSymMul(noeSymDiff(dLdqd, qNames[j]), noeSymVar(qdNames[j]))
			t2 := noeSymMul(noeSymDiff(dLdqd, qdNames[j]), noeSymVar(qddNames[j]))
			sum := noeSymAdd(t1, t2)
			if dtd == nil {
				dtd = sum
			} else {
				dtd = noeSymAdd(dtd, sum)
			}
		}
		eq := noeSymSub(dtd, noeSymDiff(L, qNames[i]))
		if rf, ok := noeSymToRatFunc(eq); ok {
			out[i] = noeSymFromRF(rf)
		} else {
			out[i] = eq
		}
	}
	return out
}

func noeLegendre(L *noeSym, qs, qds, ps []*noeSym) *noeSym {
	n := len(qs)
	if n != len(qds) || n != len(ps) {
		noeFail("E_RUNTIME_DOMAIN", "legendre() qs, qds, ps must have same length")
	}
	qdNames := make([]string, n)
	pNames := make([]string, n)
	for i := 0; i < n; i++ {
		qdNames[i] = noeSymVarName(qds[i])
		pNames[i] = noeSymVarName(ps[i])
	}
	// Build linear system M * qd = p - b where dL/dqd_i = sum_j M_ij * qd_j + b_i
	M := make([][]noeRatFunc, n)
	rhs := make([]noeRatFunc, n)
	zeroEnv := map[string]*noeSym{}
	for _, qdn := range qdNames {
		zeroEnv[qdn] = noeSymI(0)
	}
	for i := 0; i < n; i++ {
		M[i] = make([]noeRatFunc, n)
		dL := noeSymDiff(L, qdNames[i])
		for j := 0; j < n; j++ {
			mij, ok := noeSymToRatFunc(noeSymDiff(dL, qdNames[j]))
			if !ok {
				noeFail("E_RUNTIME_DOMAIN", "legendre() requires rational Hessian")
			}
			M[i][j] = mij
		}
		bi, ok := noeSymToRatFunc(noeSymSubst(dL, zeroEnv))
		if !ok {
			noeFail("E_RUNTIME_DOMAIN", "legendre() requires rational momentum")
		}
		pi, _ := noeSymToRatFunc(noeSymVar(pNames[i]))
		rhs[i] = noeRFSub(pi, bi)
	}
	// Gaussian elimination over Q(vars)
	for col := 0; col < n; col++ {
		piv := -1
		for r := col; r < n; r++ {
			if !M[r][col].num.isZero() {
				piv = r
				break
			}
		}
		if piv < 0 {
			noeFail("E_RUNTIME_DOMAIN", "legendre() singular Hessian")
		}
		M[col], M[piv] = M[piv], M[col]
		rhs[col], rhs[piv] = rhs[piv], rhs[col]
		pv := M[col][col]
		for j := col; j < n; j++ {
			M[col][j] = noeRFDiv(M[col][j], pv)
		}
		rhs[col] = noeRFDiv(rhs[col], pv)
		for r := 0; r < n; r++ {
			if r == col || M[r][col].num.isZero() {
				continue
			}
			f := M[r][col]
			for j := col; j < n; j++ {
				M[r][j] = noeRFSub(M[r][j], noeRFMul(f, M[col][j]))
			}
			rhs[r] = noeRFSub(rhs[r], noeRFMul(f, rhs[col]))
		}
	}
	subEnv := map[string]*noeSym{}
	var pqSum *noeSym
	for i := 0; i < n; i++ {
		qdi := noeSymFromRF(rhs[i])
		subEnv[qdNames[i]] = qdi
		term := noeSymMul(noeSymVar(pNames[i]), qdi)
		if pqSum == nil {
			pqSum = term
		} else {
			pqSum = noeSymAdd(pqSum, term)
		}
	}
	H := noeSymSub(pqSum, noeSymSubst(L, subEnv))
	if rf, ok := noeSymToRatFunc(H); ok {
		return noeSymFromRF(rf)
	}
	return H
}

func noeHamiltonEqs(H *noeSym, qs, ps []*noeSym) noeHamiltonEqsRec {
	n := len(qs)
	qd := make([]*noeSym, n)
	pd := make([]*noeSym, n)
	for i := 0; i < n; i++ {
		dHp := noeSymDiff(H, noeSymVarName(ps[i]))
		dHq := noeSymNeg(noeSymDiff(H, noeSymVarName(qs[i])))
		if rf, ok := noeSymToRatFunc(dHp); ok {
			qd[i] = noeSymFromRF(rf)
		} else {
			qd[i] = dHp
		}
		if rf, ok := noeSymToRatFunc(dHq); ok {
			pd[i] = noeSymFromRF(rf)
		} else {
			pd[i] = dHq
		}
	}
	return noeHamiltonEqsRec{qd: qd, pd: pd}
}

func noePoisson(f, g *noeSym, qs, ps []*noeSym) *noeSym {
	n := len(qs)
	var acc *noeSym
	for i := 0; i < n; i++ {
		qn := noeSymVarName(qs[i])
		pn := noeSymVarName(ps[i])
		t := noeSymSub(
			noeSymMul(noeSymDiff(f, qn), noeSymDiff(g, pn)),
			noeSymMul(noeSymDiff(f, pn), noeSymDiff(g, qn)),
		)
		if acc == nil {
			acc = t
		} else {
			acc = noeSymAdd(acc, t)
		}
	}
	if rf, ok := noeSymToRatFunc(acc); ok {
		return noeSymFromRF(rf)
	}
	return acc
}

// ---- Buckingham Pi (exact Q RREF nullspace) ----

type noeBuckinghamRec struct {
	rank       int64
	num_groups int64
	formatted  []string
	status     noeStatus
	cert       noeCert
}

func noeBuckinghamPi(names []string, exps [][7]*noebig.Rat) noeBuckinghamRec {
	nVars := len(names)
	nRows := 7
	// Build 7 x nVars matrix A
	A := make([][]*noebig.Rat, nRows)
	origA := make([][]*noebig.Rat, nRows)
	for r := 0; r < nRows; r++ {
		A[r] = make([]*noebig.Rat, nVars)
		origA[r] = make([]*noebig.Rat, nVars)
		for c := 0; c < nVars; c++ {
			A[r][c] = new(noebig.Rat).Set(exps[c][r])
			origA[r][c] = new(noebig.Rat).Set(exps[c][r])
		}
	}
	pivCols := []int{}
	isPiv := make([]bool, nVars)
	row := 0
	for col := 0; col < nVars && row < nRows; col++ {
		piv := -1
		for r := row; r < nRows; r++ {
			if A[r][col].Sign() != 0 {
				piv = r
				break
			}
		}
		if piv < 0 {
			continue
		}
		A[row], A[piv] = A[piv], A[row]
		pv := new(noebig.Rat).Set(A[row][col])
		for c := col; c < nVars; c++ {
			A[row][c].Quo(A[row][c], pv)
		}
		for r := 0; r < nRows; r++ {
			if r == row || A[r][col].Sign() == 0 {
				continue
			}
			f := new(noebig.Rat).Set(A[r][col])
			for c := col; c < nVars; c++ {
				A[r][c].Sub(A[r][c], new(noebig.Rat).Mul(f, A[row][c]))
			}
		}
		pivCols = append(pivCols, col)
		isPiv[col] = true
		row++
	}
	rank := len(pivCols)
	var basis [][]*noebig.Rat
	var formatted []string
	for fc := 0; fc < nVars; fc++ {
		if isPiv[fc] {
			continue
		}
		vec := make([]*noebig.Rat, nVars)
		for c := 0; c < nVars; c++ {
			vec[c] = noebig.NewRat(0, 1)
		}
		vec[fc] = noebig.NewRat(1, 1)
		for r, pc := range pivCols {
			vec[pc] = new(noebig.Rat).Neg(A[r][fc])
		}
		// Clear denominators to integer vector with positive first nonzero entry
		lcm := noebig.NewInt(1)
		for _, x := range vec {
			d := x.Denom()
			g := new(noebig.Int).GCD(nil, nil, lcm, d)
			lcm.Mul(lcm, new(noebig.Int).Quo(d, g))
		}
		intVec := make([]*noebig.Int, nVars)
		for i, x := range vec {
			num := new(noebig.Int).Mul(x.Num(), new(noebig.Int).Quo(lcm, x.Denom()))
			intVec[i] = num
		}
		// Divide by GCD
		var g *noebig.Int
		for _, iv := range intVec {
			if iv.Sign() != 0 {
				a := new(noebig.Int).Abs(iv)
				if g == nil {
					g = a
				} else {
					g = new(noebig.Int).GCD(nil, nil, g, a)
				}
			}
		}
		if g != nil && g.Cmp(noebig.NewInt(1)) > 0 {
			for i := range intVec {
				intVec[i].Quo(intVec[i], g)
			}
		}
		// Make first nonzero positive
		for _, iv := range intVec {
			if iv.Sign() != 0 {
				if iv.Sign() < 0 {
					for i := range intVec {
						intVec[i].Neg(intVec[i])
					}
				}
				break
			}
		}
		rVec := make([]*noebig.Rat, nVars)
		var parts []string
		for i, iv := range intVec {
			rVec[i] = new(noebig.Rat).SetInt(iv)
			if iv.Sign() != 0 {
				parts = append(parts, names[i]+"^"+iv.String())
			}
		}
		basis = append(basis, rVec)
		formatted = append(formatted, strings.Join(parts, " * "))
	}
	verify := func() bool {
		if len(basis) != nVars-rank {
			return false
		}
		for _, v := range basis {
			for r := 0; r < nRows; r++ {
				sum := noebig.NewRat(0, 1)
				for c := 0; c < nVars; c++ {
					sum.Add(sum, new(noebig.Rat).Mul(origA[r][c], v[c]))
				}
				if sum.Sign() != 0 {
					return false
				}
			}
		}
		return true
	}
	st := noeStatus("PROVED")
	if !verify() {
		st = noeStatus("UNKNOWN")
	}
	return noeBuckinghamRec{
		rank:       int64(rank),
		num_groups: int64(len(basis)),
		formatted:  formatted,
		status:     st,
		cert:       noeCert{kind: "buckingham_pi", verify: verify},
	}
}
`
