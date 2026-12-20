package sym

import (
	"fmt"
	"math/big"
)

// Diff computes the exact symbolic partial derivative ∂e/∂v.
func Diff(e Expr, v string) Expr {
	if e == nil {
		return ConstInt(0)
	}
	switch x := e.(type) {
	case *ConstExpr:
		return ConstInt(0)
	case *VarExpr:
		if x.Name == v {
			return ConstInt(1)
		}
		return ConstInt(0)
	case *AddExpr:
		terms := make([]Expr, len(x.Terms))
		for i, t := range x.Terms {
			terms[i] = Diff(t, v)
		}
		return Add(terms...)
	case *MulExpr:
		n := len(x.Factors)
		terms := make([]Expr, 0, n)
		for i := 0; i < n; i++ {
			df := Diff(x.Factors[i], v)
			if c, ok := df.(*ConstExpr); ok && c.Val.Sign() == 0 {
				continue
			}
			factors := make([]Expr, n)
			copy(factors, x.Factors)
			factors[i] = df
			terms = append(terms, Mul(factors...))
		}
		return Add(terms...)
	case *PowExpr:
		bHas := containsVar(x.Base, v)
		eHas := containsVar(x.Exp, v)
		if !bHas && !eHas {
			return ConstInt(0)
		}
		if !eHas {
			// Power rule: d(b^c)/dv = c * b^(c-1) * db/dv
			return Mul(x.Exp, Pow(x.Base, Sub(x.Exp, ConstInt(1))), Diff(x.Base, v))
		}
		if !bHas {
			// Exponential rule: d(c^e)/dv = c^e * ln(c) * de/dv
			return Mul(x, Call("ln", x.Base), Diff(x.Exp, v))
		}
		// General rule: d(b^e)/dv = b^e * (e' * ln(b) + e * b' / b)
		return Mul(x, Add(
			Mul(Diff(x.Exp, v), Call("ln", x.Base)),
			Mul(x.Exp, Div(Diff(x.Base, v), x.Base)),
		))
	case *CallExpr:
		if len(x.Args) != 1 {
			return ConstInt(0)
		}
		u := x.Args[0]
		du := Diff(u, v)
		if c, ok := du.(*ConstExpr); ok && c.Val.Sign() == 0 {
			return ConstInt(0)
		}
		switch x.Fn {
		case "sin":
			return Mul(Call("cos", u), du)
		case "cos":
			return Mul(ConstInt(-1), Call("sin", u), du)
		case "tan":
			return Div(du, PowInt(Call("cos", u), 2))
		case "exp":
			return Mul(Call("exp", u), du)
		case "ln":
			return Div(du, u)
		case "sqrt":
			return Div(du, Mul(ConstInt(2), Call("sqrt", u)))
		case "abs":
			return Mul(Div(u, Call("abs", u)), du)
		default:
			return ConstInt(0)
		}
	default:
		return ConstInt(0)
	}
}

// Grad returns the symbolic gradient [∂e/∂v_0, ..., ∂e/∂v_{n-1}].
func Grad(e Expr, vars []string) []Expr {
	out := make([]Expr, len(vars))
	for i, v := range vars {
		out[i] = Diff(e, v)
	}
	return out
}

// Jacobian returns the symbolic Jacobian matrix J[i][j] = ∂es[i]/∂vars[j].
func Jacobian(es []Expr, vars []string) [][]Expr {
	out := make([][]Expr, len(es))
	for i, e := range es {
		out[i] = Grad(e, vars)
	}
	return out
}

// Hessian returns the symbolic Hessian matrix H[i][j] = ∂²e/(∂vars[i] ∂vars[j]).
func Hessian(e Expr, vars []string) [][]Expr {
	g := Grad(e, vars)
	out := make([][]Expr, len(vars))
	for i, gi := range g {
		out[i] = Grad(gi, vars)
	}
	return out
}

// Taylor returns the order-th Taylor polynomial of e in variable v expanded around x0.
func Taylor(e Expr, v string, x0 Expr, order int) (Expr, error) {
	if order < 0 {
		return nil, fmt.Errorf("sym: negative Taylor order %d", order)
	}
	dx := Sub(Var(v), x0)
	env := map[string]Expr{v: x0}

	cur := Simplify(e)
	fact := big.NewInt(1)
	terms := make([]Expr, 0, order+1)
	for k := 0; k <= order; k++ {
		if k > 0 {
			fact = new(big.Int).Mul(fact, big.NewInt(int64(k)))
		}
		fk := Subst(cur, env)
		invFact := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Set(fact))
		term := Mul(ConstRat(invFact), fk, PowInt(dx, k))
		terms = append(terms, term)
		if k < order {
			cur = Diff(cur, v)
		}
	}
	return Add(terms...), nil
}

// Simplify recursively re-canonicalizes e through smart constructors.
// Does NOT apply unsound simplifications such as sqrt(x^2) = x.
func Simplify(e Expr) Expr {
	if e == nil {
		return ConstInt(0)
	}
	switch x := e.(type) {
	case *ConstExpr:
		return ConstRat(x.Val)
	case *VarExpr:
		return x
	case *AddExpr:
		args := make([]Expr, len(x.Terms))
		for i, t := range x.Terms {
			args[i] = Simplify(t)
		}
		return Add(args...)
	case *MulExpr:
		args := make([]Expr, len(x.Factors))
		for i, f := range x.Factors {
			args[i] = Simplify(f)
		}
		return Mul(args...)
	case *PowExpr:
		return Pow(Simplify(x.Base), Simplify(x.Exp))
	case *CallExpr:
		args := make([]Expr, len(x.Args))
		for i, a := range x.Args {
			args[i] = Simplify(a)
		}
		return Call(x.Fn, args...)
	default:
		return e
	}
}
