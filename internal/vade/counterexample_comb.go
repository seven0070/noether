package vade

import "math/big"

type callArith struct {
	fn   string
	args []arithNode
}

func evalNoetherFib(n int64) *big.Int {
	if n <= 0 {
		return big.NewInt(0)
	}
	if n == 1 {
		return big.NewInt(1)
	}
	a, b := big.NewInt(0), big.NewInt(1)
	for i := int64(2); i <= n; i++ {
		next := new(big.Int).Add(a, b)
		a, b = b, next
	}
	return b
}

func evalNoetherFact(n int64) *big.Int {
	res := big.NewInt(1)
	for i := int64(2); i <= n; i++ {
		res.Mul(res, big.NewInt(i))
	}
	return res
}

func evalNoetherChoose(n, k int64) *big.Int {
	if k < 0 || k > n {
		return big.NewInt(0)
	}
	return new(big.Int).Binomial(n, k)
}

func (c callArith) eval(env map[string]*big.Int) (*big.Int, error) {
	vals := make([]*big.Int, len(c.args))
	for i, a := range c.args {
		v, err := a.eval(env)
		if err != nil {
			return nil, err
		}
		if v.Sign() < 0 || !v.IsInt64() {
			return nil, errCexUnsupported
		}
		vals[i] = v
	}
	switch c.fn {
	case "noetherFib":
		n := vals[0].Int64()
		if n > 1024 {
			return nil, errCexOverflow
		}
		return evalNoetherFib(n), nil
	case "noetherFact":
		n := vals[0].Int64()
		if n > 15 {
			return nil, errCexOverflow
		}
		return evalNoetherFact(n), nil
	case "noetherChoose":
		n, k := vals[0].Int64(), vals[1].Int64()
		if n > 25 || k > 25 {
			return nil, errCexOverflow
		}
		return evalNoetherChoose(n, k), nil
	case "Nat.gcd":
		return new(big.Int).GCD(nil, nil, vals[0], vals[1]), nil
	default:
		return nil, errCexUnsupported
	}
}

// recArm represents a single pattern-matching arm of an inline `let rec` function:
// either a base case (`| k => expr`, isStep == false) or a recursive step
// (`| v + k => expr`, isStep == true, varName == v, offset == k).
type recArm struct {
	isStep  bool
	baseVal int64
	varName string
	offset  int64
	body    arithNode
}

// recFuncDef stores a parsed inline `let rec f : Nat → Nat/Int` definition with
// memoized evaluation state and cycle/magnitude guards.
type recFuncDef struct {
	name       string
	retIsInt   bool
	arms       []recArm
	memo       map[int64]*big.Int
	inProgress map[int64]bool
}

const (
	cexMaxRecArg  = 200
	cexMaxRecBits = 1024
)

func (fn *recFuncDef) evalAt(n int64) (*big.Int, error) {
	if n < 0 {
		return nil, errCexUnsupported
	}
	if n > cexMaxRecArg {
		return nil, errCexOverflow
	}
	if cached, ok := fn.memo[n]; ok {
		return new(big.Int).Set(cached), nil
	}
	if fn.inProgress[n] {
		return nil, errCexOverflow
	}
	fn.inProgress[n] = true
	defer delete(fn.inProgress, n)

	// Match explicit base cases first (in declaration order).
	for _, arm := range fn.arms {
		if !arm.isStep && arm.baseVal == n {
			val, err := arm.body.eval(map[string]*big.Int{})
			if err != nil {
				return nil, err
			}
			if val.BitLen() > cexMaxRecBits {
				return nil, errCexOverflow
			}
			fn.memo[n] = new(big.Int).Set(val)
			return val, nil
		}
	}
	// Match step arm `| v + k => body` (or catch-all `| v => body` with offset 0).
	for _, arm := range fn.arms {
		if arm.isStep && n >= arm.offset {
			localEnv := map[string]*big.Int{}
			if arm.varName != "" && arm.varName != "_" {
				localEnv[arm.varName] = big.NewInt(n - arm.offset)
			}
			val, err := arm.body.eval(localEnv)
			if err != nil {
				return nil, err
			}
			if val.BitLen() > cexMaxRecBits {
				return nil, errCexOverflow
			}
			fn.memo[n] = new(big.Int).Set(val)
			return val, nil
		}
	}
	return nil, errCexUnsupported
}

// recCallArith evaluates a call to an inline `let rec` function.
type recCallArith struct {
	fn  *recFuncDef
	arg arithNode
}

func (r recCallArith) eval(env map[string]*big.Int) (*big.Int, error) {
	v, err := r.arg.eval(env)
	if err != nil {
		return nil, err
	}
	if v.Sign() < 0 {
		return nil, errCexUnsupported
	}
	if !v.IsInt64() {
		return nil, errCexOverflow
	}
	return r.fn.evalAt(v.Int64())
}

// parseLeadingLetRecs parses zero or more leading `let rec f : Nat → Nat/Int | ... => ...`
// blocks (either multi-line or `;`-terminated single-line) and registers them in p.recDefs.
func (p *cexParser) parseLeadingLetRecs() error {
	for p.peek().kind == tokIdent && p.peek().text == "let" {
		if p.pos+1 >= len(p.toks) || p.toks[p.pos+1].kind != tokIdent || p.toks[p.pos+1].text != "rec" {
			return errCexUnsupported
		}
		p.next() // let
		p.next() // rec

		nameTok := p.next()
		if nameTok.kind != tokIdent {
			return errCexUnsupported
		}
		if p.next().kind != tokColon {
			return errCexUnsupported
		}
		argTyp := p.next()
		if argTyp.kind != tokIdent || argTyp.text != "Nat" {
			return errCexUnsupported
		}
		if p.next().kind != tokArrow {
			return errCexUnsupported
		}
		retTyp := p.next()
		if retTyp.kind != tokIdent || (retTyp.text != "Nat" && retTyp.text != "Int") {
			return errCexUnsupported
		}

		def := &recFuncDef{
			name:       nameTok.text,
			retIsInt:   retTyp.text == "Int",
			memo:       make(map[int64]*big.Int),
			inProgress: make(map[int64]bool),
		}
		if p.recDefs == nil {
			p.recDefs = make(map[string]*recFuncDef)
		}
		p.recDefs[def.name] = def

		if p.peek().kind != tokPipe {
			return errCexUnsupported
		}

		// Save parser state while parsing arms in the return type's arithmetic mode.
		savedSigned := p.signed
		savedVars := p.vars
		savedVarTypes := p.varTypes

		for p.peek().kind == tokPipe {
			p.next() // |
			var arm recArm
			t := p.peek()
			switch t.kind {
			case tokInt:
				p.next()
				v, ok := new(big.Int).SetString(t.text, 10)
				if !ok || !v.IsInt64() || v.Sign() < 0 {
					return errCexUnsupported
				}
				arm = recArm{isStep: false, baseVal: v.Int64()}
			case tokIdent:
				p.next()
				arm = recArm{isStep: true, varName: t.text, offset: 0}
				if p.peek().kind == tokPlus {
					p.next() // +
					offTok := p.next()
					if offTok.kind != tokInt {
						return errCexUnsupported
					}
					ov, ok := new(big.Int).SetString(offTok.text, 10)
					if !ok || !ov.IsInt64() || ov.Sign() < 0 {
						return errCexUnsupported
					}
					arm.offset = ov.Int64()
				}
			default:
				return errCexUnsupported
			}
			if p.next().kind != tokFatArrow {
				return errCexUnsupported
			}

			p.signed = def.retIsInt
			armVars := make(map[string]bool)
			armVarTypes := make(map[string]bool)
			if arm.isStep && arm.varName != "" && arm.varName != "_" {
				armVars[arm.varName] = true
				armVarTypes[arm.varName] = false // pattern variable is Nat
			}
			p.vars = armVars
			p.varTypes = armVarTypes

			bodyExpr, err := p.parseAdd()
			if err != nil {
				p.signed = savedSigned
				p.vars = savedVars
				p.varTypes = savedVarTypes
				return err
			}
			arm.body = bodyExpr
			def.arms = append(def.arms, arm)
		}

		p.signed = savedSigned
		p.vars = savedVars
		p.varTypes = savedVarTypes

		if p.peek().kind == tokSemi {
			p.next()
		}
	}
	return nil
}
