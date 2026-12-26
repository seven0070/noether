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
