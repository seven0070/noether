package sat

import (
	"fmt"
	"math"
	"strconv"
	"strings"

	"noether/internal/sat/rup"
)

const (
	dimacsMaxVars    = 1_000_000
	dimacsMaxClauses = 10_000_000
)

// ParseDIMACS parses a DIMACS CNF string into a 0-indexed CNF.
func ParseDIMACS(s string) (CNF, error) {
	var f CNF
	hasHeader := false
	var cur rup.Clause

	for lineNo, raw := range strings.Split(s, "\n") {
		line := strings.TrimSpace(raw)
		if line == "" || strings.HasPrefix(line, "c") {
			continue
		}
		if line == "%" {
			if len(cur) > 0 {
				return CNF{}, fmt.Errorf("dimacs line %d: unterminated clause at '%%'", lineNo+1)
			}
			break
		}
		fields := strings.Fields(line)
		if fields[0] == "p" {
			if hasHeader {
				return CNF{}, fmt.Errorf("dimacs line %d: duplicate header", lineNo+1)
			}
			if len(fields) != 4 || fields[1] != "cnf" {
				return CNF{}, fmt.Errorf("dimacs line %d: invalid header %q", lineNo+1, line)
			}
			nv, err := strconv.ParseInt(fields[2], 10, 64)
			if err != nil || nv < 0 || nv > dimacsMaxVars {
				return CNF{}, fmt.Errorf("dimacs line %d: invalid numVars %q", lineNo+1, fields[2])
			}
			nc, err := strconv.ParseInt(fields[3], 10, 64)
			if err != nil || nc < 0 || nc > dimacsMaxClauses {
				return CNF{}, fmt.Errorf("dimacs line %d: invalid numClauses %q", lineNo+1, fields[3])
			}
			f.NumVars = int(nv)
			initCap := int(nc)
			if initCap > 65536 {
				initCap = 65536
			}
			f.Clauses = make([]rup.Clause, 0, initCap)
			hasHeader = true
			continue
		}
		if !hasHeader {
			return CNF{}, fmt.Errorf("dimacs line %d: clause before 'p cnf' header", lineNo+1)
		}
		for _, tok := range fields {
			if tok == "%" {
				if len(cur) > 0 {
					return CNF{}, fmt.Errorf("dimacs line %d: unterminated clause at '%%'", lineNo+1)
				}
				return f, nil
			}
			val, err := strconv.ParseInt(tok, 10, 64)
			if err != nil || val == math.MinInt64 {
				return CNF{}, fmt.Errorf("dimacs line %d: invalid literal %q", lineNo+1, tok)
			}
			if val == 0 {
				f.Clauses = append(f.Clauses, cur)
				cur = nil
				continue
			}
			v := val
			neg := false
			if v < 0 {
				neg = true
				v = -v
			}
			if v > int64(f.NumVars) {
				return CNF{}, fmt.Errorf("dimacs line %d: literal %d exceeds numVars=%d", lineNo+1, val, f.NumVars)
			}
			cur = append(cur, rup.Lit(int(v-1), neg))
		}
	}
	if !hasHeader {
		return CNF{}, fmt.Errorf("dimacs: missing 'p cnf' header")
	}
	if len(cur) > 0 {
		return CNF{}, fmt.Errorf("dimacs: unterminated clause at EOF")
	}
	return f, nil
}

// FormatDIMACS serializes a 0-indexed CNF to standard DIMACS CNF format.
func FormatDIMACS(f CNF) string {
	var b strings.Builder
	fmt.Fprintf(&b, "p cnf %d %d\n", f.NumVars, len(f.Clauses))
	for _, c := range f.Clauses {
		for _, l := range c {
			v := rup.LitVar(l) + 1
			if rup.LitNeg(l) {
				fmt.Fprintf(&b, "-%d ", v)
			} else {
				fmt.Fprintf(&b, "%d ", v)
			}
		}
		b.WriteString("0\n")
	}
	return b.String()
}
