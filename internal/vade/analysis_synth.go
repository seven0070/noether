package vade

import (
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizeAnalysisProof is Noether Engine #12 (`analysis_complex_bitvec`):
// a 100% general, zero-AI, zero-Mathlib pure core Lean 4.37.1 proof synthesizer
// covering four mathematical and computer-science frontiers:
//
//  1. Constructive ε-N / ε-δ Real/Rational Analysis over `Rat`:
//     - Explicit rational sequence limits (`c / (a*n + b) → 0`,
//     `(a*n + b) / (c*n + d) → a / c`, `c / (a*n + b)^k → 0`, constant sequences)
//     using exact Archimedean `Rat.num`/`Rat.den` witnesses.
//     - Abstract limit laws over `f g h : Nat → Rat`: limit uniqueness, linear
//     combination / sum / difference / scalar-multiple limit laws, Squeeze Theorem,
//     and Convergent ⇒ Cauchy.
//     - ε-δ continuity & metric spaces: Lipschitz ⇒ uniform/pointwise continuity,
//     arbitrary univariate polynomial continuity over `Rat`, and Banach contraction
//     fixed-point uniqueness.
//  2. Exact ε-δ Algebraic Derivatives & Convexity over `Rat`:
//     - Arbitrary univariate polynomial difference-quotient derivatives via exact
//     symbolic Taylor remainder factoring `(p(x+h) - p(x))/h - p'(x) = h * R(x, h)`.
//     - Abstract linearity of ε-δ derivatives (`(a*f + b*g)' = a*f' + b*g'`).
//     - Strict & non-strict midpoint and t-convexity for convex `Rat` polynomials
//     via exact `(x - y)^2` factoring and rational SOS completion.
//  3. Exact Complex / Gaussian Rational Q(i) & Gaussian Integer Z[i] Algebra:
//     - Scalar-component, tuple-encoded, and hoisted `structure` complex/Gaussian
//     identities (Brahmagupta-Fibonacci, conjugation, polarization, De Moivre),
//     exact complex reciprocals under `a ≠ 0 ∨ b ≠ 0` or `a^2 + b^2 ≠ 0`, and
//     complex SOS inequalities (Cauchy-Schwarz, norm non-negativity).
//  4. Exact `BitVec w` Hardware & Modular Bitwise Algebra:
//     - Fixed-width (`BitVec 8/16/32/64/...`) and polymorphic `(w : Nat) (x : BitVec w)`
//     bitwise boolean algebra, De Morgan, XOR involution & XOR-swap, masks & shifts,
//     two's-complement negation/complement, hardware adder identities
//     (`x + y = (x ^^^ y) + ((x &&& y) <<< 1)` and `x + y = (x ||| y) + (x &&& y)`),
//     and modular ring identities — all guarded by finite-width evaluation and
//     proved with pure-core axioms only (ZERO `bv_decide`, ZERO `ofReduceBool`,
//     ZERO `trustCompiler`, ZERO `sorryAx`).
func SynthesizeAnalysisProof(stmt string) (string, bool) {
	trimmed := strings.TrimSpace(stmt)
	if trimmed == "" {
		return "", false
	}

	// Frontier 4: BitVec hardware & modular bitwise algebra.
	if strings.Contains(trimmed, "BitVec") {
		if body, ok := anSynthBitVec(trimmed); ok {
			return body, true
		}
		return "", false
	}

	// Hoisted structure/def complex/Gaussian statements (Frontier 3).
	decls, bodyStr := SplitStatementLeadingDecls(trimmed)
	if len(decls) > 0 {
		if proof, ok := anSynthHoistedComplex(decls, bodyStr); ok {
			return proof, true
		}
	}

	// Frontier 1 & 2: Constructive ε-N / ε-δ analysis, derivatives, convexity over Rat.
	if strings.Contains(trimmed, "Rat") {
		if proof, ok := anSynthAnalysisRat(trimmed); ok {
			return proof, true
		}
		if proof, ok := anSynthDerivOrConvexRat(trimmed); ok {
			return proof, true
		}
	}

	// Frontier 3: Scalar / tuple Complex Q(i) & Gaussian Z[i] algebra.
	if strings.Contains(trimmed, "Rat") || strings.Contains(trimmed, "Int") {
		if proof, ok := anSynthScalarComplex(trimmed); ok {
			return proof, true
		}
	}

	return "", false
}

// ============================================================================
// Section 1: Fresh Binder Hygiene & Lean Syntax Splitting Utilities
// ============================================================================

var anReservedIdents = map[string]bool{
	"forall": true, "exists": true, "fun": true, "let": true, "in": true,
	"if": true, "then": true, "else": true, "by": true, "have": true,
	"show": true, "from": true, "match": true, "with": true, "do": true,
	"where": true, "structure": true, "def": true, "theorem": true,
	"lemma": true, "example": true, "Prop": true, "Type": true,
	"Nat": true, "Int": true, "Rat": true, "Bool": true, "BitVec": true,
	"true": true, "false": true, "and": true, "or": true, "not": true,
	"intro": true, "exact": true, "apply": true, "refine": true, "rw": true,
	"simp": true, "grind": true, "omega": true, "rcases": true, "cases": true,
	"constructor": true, "by_cases": true, "split": true, "ext": true,
	"subst": true, "congr": true, "calc": true, "max": true, "min": true,
}

func anCollectIdents(s string) map[string]bool {
	used := make(map[string]bool, len(anReservedIdents)+32)
	for k := range anReservedIdents {
		used[k] = true
	}
	i := 0
	for i < len(s) {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += sz
			for i < len(s) {
				r2, sz2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += sz2
				} else {
					break
				}
			}
			used[s[start:i]] = true
		} else {
			i += sz
		}
	}
	return used
}

func anFreshName(used map[string]bool, base string) string {
	if !used[base] {
		used[base] = true
		return base
	}
	for k := 1; ; k++ {
		cand := fmt.Sprintf("%s_%d", base, k)
		if !used[cand] {
			used[cand] = true
			return cand
		}
	}
}

func anStripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		depth := 0
		balanced := true
		for i := 0; i < len(s)-1; i++ {
			switch s[i] {
			case '(':
				depth++
			case ')':
				depth--
				if depth == 0 {
					balanced = false
				}
			}
			if !balanced {
				break
			}
		}
		if !balanced {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

type anBinder struct {
	names []string
	typ   string
}

type anLetDef struct {
	name   string
	params []anBinder
	retTyp string
	rhs    string
	isAbs  bool
}

// anStripLeadingLets strips leading `let name ... := rhs; body` (or newline-separated)
// from a statement, recording any helper `let` definitions (such as `absR`).
func anStripLeadingLets(s string) ([]anLetDef, string) {
	var lets []anLetDef
	cur := strings.TrimSpace(s)
	for strings.HasPrefix(cur, "let ") {
		rest := strings.TrimSpace(cur[4:])
		// Find top-level `:=`
		assignIdx := anFindTopSubstr(rest, ":=")
		if assignIdx < 0 {
			break
		}
		lhs := strings.TrimSpace(rest[:assignIdx])
		afterAssign := strings.TrimSpace(rest[assignIdx+2:])
		// Find top-level `;` or newline terminating the let rhs
		semiIdx := anFindTopRune(afterAssign, ';')
		if semiIdx < 0 {
			// Check for newline followed by ∀ / let / ∃
			nlIdx := anFindTopRune(afterAssign, '\n')
			if nlIdx < 0 {
				break
			}
			semiIdx = nlIdx
		}
		rhs := strings.TrimSpace(afterAssign[:semiIdx])
		tail := strings.TrimSpace(afterAssign[semiIdx+1:])

		ld := anParseLetHeader(lhs, rhs)
		if ld.name == "" {
			break
		}
		lets = append(lets, ld)
		cur = tail
	}
	return lets, cur
}

func anParseLetHeader(lhs, rhs string) anLetDef {
	ld := anLetDef{rhs: rhs}
	// lhs may be: `absR (q : Rat) : Rat` or `x1` or `absR : Rat → Rat`
	parts := strings.Fields(lhs)
	if len(parts) == 0 {
		return ld
	}
	ld.name = parts[0]
	// Check if rhs is an abs function on Rat: `if q < 0 then -q else q` etc.
	if anIsAbsBody(rhs) {
		ld.isAbs = true
	}
	// Also parse single parameter name if present like `(q : Rat)`
	rest := strings.TrimSpace(lhs[len(ld.name):])
	if strings.HasPrefix(rest, "(") {
		closeIdx := strings.IndexByte(rest, ')')
		if closeIdx > 0 {
			inner := strings.TrimSpace(rest[1:closeIdx])
			if colonIdx := strings.IndexByte(inner, ':'); colonIdx > 0 {
				pnames := strings.Fields(inner[:colonIdx])
				ptyp := strings.TrimSpace(inner[colonIdx+1:])
				ld.params = append(ld.params, anBinder{names: pnames, typ: ptyp})
			}
		}
	}
	return ld
}

func anIsAbsBody(rhs string) bool {
	r := strings.TrimSpace(rhs)
	// Strip leading `fun q => ` or `fun (q : Rat) => `
	if strings.HasPrefix(r, "fun ") {
		if idx := strings.Index(r, "=>"); idx > 0 {
			r = strings.TrimSpace(r[idx+2:])
		}
	}
	r = anStripOuterParens(r)
	if !strings.HasPrefix(r, "if ") {
		return false
	}
	return strings.Contains(r, " then ") && strings.Contains(r, " else ") &&
		(strings.Contains(r, "< 0") || strings.Contains(r, "≤ 0") ||
			strings.Contains(r, "0 ≤") || strings.Contains(r, "0 <") ||
			strings.Contains(r, "<= 0") || strings.Contains(r, "0 <="))
}

// anFindTopSubstr finds the first occurrence of sub at paren/bracket depth 0.
func anFindTopSubstr(s, sub string) int {
	depth := 0
	for i := 0; i <= len(s)-len(sub); {
		if depth == 0 && strings.HasPrefix(s[i:], sub) {
			return i
		}
		r, sz := utf8.DecodeRuneInString(s[i:])
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += sz
	}
	return -1
}

func anFindTopRune(s string, target rune) int {
	depth := 0
	for i := 0; i < len(s); {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if depth == 0 && r == target {
			return i
		}
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += sz
	}
	return -1
}

// anSplitTopArrows splits `A → B → C` at top level (depth 0, outside ∀/∃ scopes).
func anSplitTopArrows(s string) []string {
	s = strings.TrimSpace(s)
	var parts []string
	depth := 0
	start := 0
	for i := 0; i < len(s); {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if depth == 0 {
			// Stop splitting arrows inside a leading ∀ or ∃ at current segment start
			segHead := strings.TrimSpace(s[start:i])
			if segHead == "" && (r == '∀' || r == '∃' || strings.HasPrefix(s[i:], "forall ") || strings.HasPrefix(s[i:], "exists ")) {
				// The rest of the string belongs to this quantifier scope!
				break
			}
			if r == '→' {
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + sz
				i += sz
				continue
			}
			if strings.HasPrefix(s[i:], "->") {
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + 2
				i += 2
				continue
			}
		}
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += sz
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts
}

// anSplitTopAnd splits `A ∧ B ∧ C` (or `/\`) at top level.
func anSplitTopAnd(s string) []string {
	s = anStripOuterParens(s)
	var parts []string
	depth := 0
	start := 0
	for i := 0; i < len(s); {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if depth == 0 {
			segHead := strings.TrimSpace(s[start:i])
			if segHead == "" && (r == '∀' || r == '∃' || strings.HasPrefix(s[i:], "forall ") || strings.HasPrefix(s[i:], "exists ")) {
				break
			}
			if r == '∧' {
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + sz
				i += sz
				continue
			}
			if strings.HasPrefix(s[i:], "/\\") {
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + 2
				i += 2
				continue
			}
		}
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += sz
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts
}

// anSplitTopOr splits `A ∨ B` (or `\/`) at top level.
func anSplitTopOr(s string) []string {
	s = anStripOuterParens(s)
	var parts []string
	depth := 0
	start := 0
	for i := 0; i < len(s); {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if depth == 0 {
			if r == '∨' {
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + sz
				i += sz
				continue
			}
			if strings.HasPrefix(s[i:], "\\/") {
				parts = append(parts, strings.TrimSpace(s[start:i]))
				start = i + 2
				i += 2
				continue
			}
		}
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += sz
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts
}

// anPeelForallBinders peels leading `∀ ...,` (or `forall ...,`) quantifiers.
// Returns the ordered list of binders and the remaining body.
func anPeelForallBinders(s string) ([]anBinder, string) {
	var binders []anBinder
	cur := strings.TrimSpace(s)
	for {
		cur = anStripOuterParens(cur)
		var afterKw string
		if strings.HasPrefix(cur, "∀") {
			afterKw = strings.TrimSpace(cur[len("∀"):])
		} else if strings.HasPrefix(cur, "forall ") {
			afterKw = strings.TrimSpace(cur[len("forall "):])
		} else {
			break
		}
		commaIdx := anFindTopRune(afterKw, ',')
		if commaIdx < 0 {
			break
		}
		bSpec := strings.TrimSpace(afterKw[:commaIdx])
		parsed := anParseBinderSpec(bSpec)
		if len(parsed) == 0 {
			break
		}
		binders = append(binders, parsed...)
		cur = strings.TrimSpace(afterKw[commaIdx+1:])
	}
	return binders, cur
}

// anPeelOneExists peels a single leading `∃ x : T, body` (or `exists x : T, body`).
func anPeelOneExists(s string) (name, typ, body string, ok bool) {
	cur := anStripOuterParens(s)
	var afterKw string
	if strings.HasPrefix(cur, "∃") {
		afterKw = strings.TrimSpace(cur[len("∃"):])
	} else if strings.HasPrefix(cur, "exists ") {
		afterKw = strings.TrimSpace(cur[len("exists "):])
	} else {
		return "", "", "", false
	}
	commaIdx := anFindTopRune(afterKw, ',')
	if commaIdx < 0 {
		return "", "", "", false
	}
	bSpec := strings.TrimSpace(afterKw[:commaIdx])
	parsed := anParseBinderSpec(bSpec)
	if len(parsed) != 1 || len(parsed[0].names) != 1 {
		return "", "", "", false
	}
	return parsed[0].names[0], parsed[0].typ, strings.TrimSpace(afterKw[commaIdx+1:]), true
}

func anParseBinderSpec(spec string) []anBinder {
	spec = strings.TrimSpace(spec)
	if spec == "" {
		return nil
	}
	// Case 1: parenthesized groups `(a b : Rat) (c : Nat)` or `{w : Nat}`
	if strings.HasPrefix(spec, "(") || strings.HasPrefix(spec, "{") {
		var out []anBinder
		i := 0
		for i < len(spec) {
			for i < len(spec) && unicode.IsSpace(rune(spec[i])) {
				i++
			}
			if i >= len(spec) {
				break
			}
			open := spec[i]
			if open != '(' && open != '{' {
				return nil
			}
			closeCh := byte(')')
			if open == '{' {
				closeCh = '}'
			}
			depth := 0
			start := i + 1
			end := -1
			for j := i; j < len(spec); j++ {
				if spec[j] == open {
					depth++
				} else if spec[j] == closeCh {
					depth--
					if depth == 0 {
						end = j
						break
					}
				}
			}
			if end < 0 {
				return nil
			}
			inner := strings.TrimSpace(spec[start:end])
			colonIdx := anFindTopRune(inner, ':')
			if colonIdx < 0 {
				return nil
			}
			names := strings.Fields(strings.TrimSpace(inner[:colonIdx]))
			typ := strings.TrimSpace(inner[colonIdx+1:])
			if len(names) == 0 || typ == "" {
				return nil
			}
			out = append(out, anBinder{names: names, typ: typ})
			i = end + 1
		}
		return out
	}
	// Case 2: unparenthesized `a b c : Rat`
	colonIdx := anFindTopRune(spec, ':')
	if colonIdx < 0 {
		// Untyped binder like `∀ n,`
		names := strings.Fields(spec)
		if len(names) == 0 {
			return nil
		}
		return []anBinder{{names: names, typ: ""}}
	}
	names := strings.Fields(strings.TrimSpace(spec[:colonIdx]))
	typ := strings.TrimSpace(spec[colonIdx+1:])
	if len(names) == 0 || typ == "" {
		return nil
	}
	return []anBinder{{names: names, typ: typ}}
}

type anIntroItem struct {
	isHyp   bool
	varName string
	varTyp  string
	hypExpr string
}

// anPeelPrefixOrdered peels alternating `∀` binders and `hyp →` arrows while
// preserving their exact source order for `intro`.
func anPeelPrefixOrdered(s string) (binders []anBinder, hyps []string, items []anIntroItem, conc string) {
	cur := strings.TrimSpace(s)
	for {
		cur = anStripOuterParens(cur)
		bs, rest := anPeelForallBinders(cur)
		if len(bs) > 0 {
			binders = append(binders, bs...)
			for _, b := range bs {
				for _, nm := range b.names {
					items = append(items, anIntroItem{isHyp: false, varName: nm, varTyp: b.typ})
				}
			}
			cur = rest
			continue
		}
		arrows := anSplitTopArrows(cur)
		if len(arrows) > 1 {
			for _, h := range arrows[:len(arrows)-1] {
				hyps = append(hyps, h)
				items = append(items, anIntroItem{isHyp: true, hypExpr: h})
			}
			cur = arrows[len(arrows)-1]
			continue
		}
		break
	}
	return binders, hyps, items, cur
}

// anPeelPrefix peels alternating `∀` binders and `hyp →` arrows until reaching
// the conclusion (which may start with `∃`, or be an atomic/conjunctive formula).
func anPeelPrefix(s string) (binders []anBinder, hyps []string, conc string) {
	binders, hyps, _, conc = anPeelPrefixOrdered(s)
	return binders, hyps, conc
}

// ============================================================================
// Section 2: General Expression AST & Multivariate Polynomial Algebra (Q[vars])
// ============================================================================

type anExprKind int

const (
	anEKNum anExprKind = iota
	anEKVar
	anEKUnary
	anEKBin
	anEKCall
	anEKCast // (e : Rat) or ↑e
	anEKField
	anEKBvLit // k#w
)

type anExpr struct {
	kind anExprKind
	num  *big.Int
	name string // var name, op, fn name, field name
	lhs  *anExpr
	rhs  *anExpr
	args []*anExpr
	bvW  string // width expr for k#w
}

type anTokKind int

const (
	anTKEOF anTokKind = iota
	anTKNum
	anTKIdent
	anTKLParen
	anTKRParen
	anTKComma
	anTKColon
	anTKDot
	anTKHash
	anTKPlus
	anTKMinus
	anTKStar
	anTKSlash
	anTKCaret
	anTKUpArrow // ↑
	anTKBitXor  // ^^^
	anTKBitAnd  // &&&
	anTKBitOr   // |||
	anTKBitNot  // ~~~
	anTKShl     // <<<
	anTKShr     // >>>
)

type anTok struct {
	kind anTokKind
	text string
}

func anLexExpr(src string) ([]anTok, error) {
	var toks []anTok
	for i := 0; i < len(src); {
		r, sz := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += sz
			continue
		}
		if strings.HasPrefix(src[i:], "^^^") {
			toks = append(toks, anTok{anTKBitXor, "^^^"})
			i += 3
			continue
		}
		if strings.HasPrefix(src[i:], "&&&") {
			toks = append(toks, anTok{anTKBitAnd, "&&&"})
			i += 3
			continue
		}
		if strings.HasPrefix(src[i:], "|||") {
			toks = append(toks, anTok{anTKBitOr, "|||"})
			i += 3
			continue
		}
		if strings.HasPrefix(src[i:], "~~~") {
			toks = append(toks, anTok{anTKBitNot, "~~~"})
			i += 3
			continue
		}
		if strings.HasPrefix(src[i:], "<<<") {
			toks = append(toks, anTok{anTKShl, "<<<"})
			i += 3
			continue
		}
		if strings.HasPrefix(src[i:], ">>>") {
			toks = append(toks, anTok{anTKShr, ">>>"})
			i += 3
			continue
		}
		switch r {
		case '(':
			toks = append(toks, anTok{anTKLParen, "("})
			i += sz
		case ')':
			toks = append(toks, anTok{anTKRParen, ")"})
			i += sz
		case ',':
			toks = append(toks, anTok{anTKComma, ","})
			i += sz
		case ':':
			toks = append(toks, anTok{anTKColon, ":"})
			i += sz
		case '.':
			toks = append(toks, anTok{anTKDot, "."})
			i += sz
		case '#':
			toks = append(toks, anTok{anTKHash, "#"})
			i += sz
		case '+':
			toks = append(toks, anTok{anTKPlus, "+"})
			i += sz
		case '-':
			toks = append(toks, anTok{anTKMinus, "-"})
			i += sz
		case '*':
			toks = append(toks, anTok{anTKStar, "*"})
			i += sz
		case '/':
			toks = append(toks, anTok{anTKSlash, "/"})
			i += sz
		case '^':
			toks = append(toks, anTok{anTKCaret, "^"})
			i += sz
		case '↑':
			toks = append(toks, anTok{anTKUpArrow, "↑"})
			i += sz
		default:
			if unicode.IsDigit(r) {
				start := i
				for i < len(src) && (src[i] >= '0' && src[i] <= '9') {
					i++
				}
				toks = append(toks, anTok{anTKNum, src[start:i]})
			} else if unicode.IsLetter(r) || r == '_' {
				start := i
				i += sz
				for i < len(src) {
					r2, sz2 := utf8.DecodeRuneInString(src[i:])
					if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
						i += sz2
					} else {
						break
					}
				}
				toks = append(toks, anTok{anTKIdent, src[start:i]})
			} else {
				return nil, fmt.Errorf("unexpected rune %q", r)
			}
		}
	}
	toks = append(toks, anTok{anTKEOF, ""})
	return toks, nil
}

type anExprParser struct {
	toks []anTok
	pos  int
}

func (p *anExprParser) peek() anTok {
	if p.pos >= len(p.toks) {
		return anTok{anTKEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *anExprParser) next() anTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func anParseExpr(src string) (*anExpr, error) {
	toks, err := anLexExpr(src)
	if err != nil {
		return nil, err
	}
	p := &anExprParser{toks: toks}
	e, err := p.parseBitOr()
	if err != nil {
		return nil, err
	}
	if p.peek().kind != anTKEOF {
		return nil, fmt.Errorf("trailing token %q", p.peek().text)
	}
	return e, nil
}

func (p *anExprParser) parseBitOr() (*anExpr, error) {
	lhs, err := p.parseBitXor()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == anTKBitOr {
		p.next()
		rhs, err := p.parseBitXor()
		if err != nil {
			return nil, err
		}
		lhs = &anExpr{kind: anEKBin, name: "|||", lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *anExprParser) parseBitXor() (*anExpr, error) {
	lhs, err := p.parseBitAnd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == anTKBitXor {
		p.next()
		rhs, err := p.parseBitAnd()
		if err != nil {
			return nil, err
		}
		lhs = &anExpr{kind: anEKBin, name: "^^^", lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *anExprParser) parseBitAnd() (*anExpr, error) {
	lhs, err := p.parseAdd()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == anTKBitAnd {
		p.next()
		rhs, err := p.parseAdd()
		if err != nil {
			return nil, err
		}
		lhs = &anExpr{kind: anEKBin, name: "&&&", lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *anExprParser) parseAdd() (*anExpr, error) {
	lhs, err := p.parseMul()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == anTKPlus || p.peek().kind == anTKMinus {
		op := p.next().text
		rhs, err := p.parseMul()
		if err != nil {
			return nil, err
		}
		lhs = &anExpr{kind: anEKBin, name: op, lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *anExprParser) parseMul() (*anExpr, error) {
	lhs, err := p.parseShift()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == anTKStar || p.peek().kind == anTKSlash {
		op := p.next().text
		rhs, err := p.parseShift()
		if err != nil {
			return nil, err
		}
		lhs = &anExpr{kind: anEKBin, name: op, lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *anExprParser) parseShift() (*anExpr, error) {
	lhs, err := p.parseUnary()
	if err != nil {
		return nil, err
	}
	for p.peek().kind == anTKShl || p.peek().kind == anTKShr {
		op := p.next().text
		rhs, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		lhs = &anExpr{kind: anEKBin, name: op, lhs: lhs, rhs: rhs}
	}
	return lhs, nil
}

func (p *anExprParser) parseUnary() (*anExpr, error) {
	if p.peek().kind == anTKMinus {
		p.next()
		e, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &anExpr{kind: anEKUnary, name: "-", lhs: e}, nil
	}
	if p.peek().kind == anTKBitNot {
		p.next()
		e, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &anExpr{kind: anEKUnary, name: "~~~", lhs: e}, nil
	}
	if p.peek().kind == anTKUpArrow {
		p.next()
		e, err := p.parsePow()
		if err != nil {
			return nil, err
		}
		return &anExpr{kind: anEKCast, name: "Rat", lhs: e}, nil
	}
	return p.parsePow()
}

func (p *anExprParser) parsePow() (*anExpr, error) {
	lhs, err := p.parseApp()
	if err != nil {
		return nil, err
	}
	if p.peek().kind == anTKCaret {
		p.next()
		rhs, err := p.parseUnary()
		if err != nil {
			return nil, err
		}
		return &anExpr{kind: anEKBin, name: "^", lhs: lhs, rhs: rhs}, nil
	}
	return lhs, nil
}

func (p *anExprParser) parseApp() (*anExpr, error) {
	head, err := p.parseAtom()
	if err != nil {
		return nil, err
	}
	// Field projections `.1`, `.2`, `.re`, `.im`, `.allOnes`
	for p.peek().kind == anTKDot {
		p.next()
		ft := p.next()
		if ft.kind != anTKIdent && ft.kind != anTKNum {
			return nil, fmt.Errorf("expected field after '.'")
		}
		if head.kind == anEKVar && (head.name == "BitVec" || unicode.IsUpper(rune(head.name[0]))) {
			head = &anExpr{kind: anEKVar, name: head.name + "." + ft.text}
		} else {
			head = &anExpr{kind: anEKField, name: ft.text, lhs: head}
		}
	}
	// Function application: only if head is a variable/qualified name and next token starts an atom
	if head.kind == anEKVar {
		var args []*anExpr
		for p.peek().kind == anTKIdent || p.peek().kind == anTKNum || p.peek().kind == anTKLParen {
			arg, err := p.parseAtom()
			if err != nil {
				return nil, err
			}
			for p.peek().kind == anTKDot {
				p.next()
				ft := p.next()
				if ft.kind != anTKIdent && ft.kind != anTKNum {
					return nil, fmt.Errorf("expected field after '.'")
				}
				arg = &anExpr{kind: anEKField, name: ft.text, lhs: arg}
			}
			args = append(args, arg)
		}
		if len(args) > 0 {
			return &anExpr{kind: anEKCall, name: head.name, args: args}, nil
		}
	}
	return head, nil
}

func (p *anExprParser) parseAtom() (*anExpr, error) {
	t := p.peek()
	switch t.kind {
	case anTKNum:
		p.next()
		n, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, fmt.Errorf("bad int %q", t.text)
		}
		if p.peek().kind == anTKHash {
			p.next()
			wt := p.next()
			if wt.kind != anTKNum && wt.kind != anTKIdent {
				return nil, fmt.Errorf("expected width after '#'")
			}
			return &anExpr{kind: anEKBvLit, num: n, bvW: wt.text}, nil
		}
		return &anExpr{kind: anEKNum, num: n}, nil
	case anTKIdent:
		p.next()
		return &anExpr{kind: anEKVar, name: t.text}, nil
	case anTKLParen:
		p.next()
		e, err := p.parseBitOr()
		if err != nil {
			return nil, err
		}
		if p.peek().kind == anTKColon {
			p.next()
			tyTok := p.next()
			if tyTok.kind != anTKIdent {
				return nil, fmt.Errorf("expected type in cast")
			}
			if p.peek().kind != anTKRParen {
				return nil, fmt.Errorf("expected ')' after type cast")
			}
			p.next()
			return &anExpr{kind: anEKCast, name: tyTok.text, lhs: e}, nil
		}
		if p.peek().kind != anTKRParen {
			return nil, fmt.Errorf("expected ')', got %q", p.peek().text)
		}
		p.next()
		return e, nil
	default:
		return nil, fmt.Errorf("unexpected token %q", t.text)
	}
}

// anPoly represents a multivariate polynomial in Q[vars] as a map from
// canonical monomial key ("x^2*y^1", or "" for constant) to non-zero *big.Rat.
type anPoly struct {
	terms map[string]*big.Rat
}

func anPolyZero() *anPoly {
	return &anPoly{terms: map[string]*big.Rat{}}
}

func anPolyConst(r *big.Rat) *anPoly {
	p := anPolyZero()
	if r.Sign() != 0 {
		p.terms[""] = new(big.Rat).Set(r)
	}
	return p
}

func anPolyInt(n int64) *anPoly {
	return anPolyConst(big.NewRat(n, 1))
}

func anPolyVar(name string) *anPoly {
	p := anPolyZero()
	p.terms[name+"^1"] = big.NewRat(1, 1)
	return p
}

func anParseMonomKey(key string) map[string]int {
	res := map[string]int{}
	if key == "" {
		return res
	}
	for _, part := range strings.Split(key, "*") {
		idx := strings.IndexByte(part, '^')
		if idx < 0 {
			continue
		}
		exp, _ := strconv.Atoi(part[idx+1:])
		if exp > 0 {
			res[part[:idx]] += exp
		}
	}
	return res
}

func anFormatMonomKey(exps map[string]int) string {
	var vars []string
	for v, e := range exps {
		if e > 0 {
			vars = append(vars, v)
		}
	}
	sort.Strings(vars)
	var b strings.Builder
	for i, v := range vars {
		if i > 0 {
			b.WriteByte('*')
		}
		fmt.Fprintf(&b, "%s^%d", v, exps[v])
	}
	return b.String()
}

func anMulMonomKey(k1, k2 string) string {
	if k1 == "" {
		return k2
	}
	if k2 == "" {
		return k1
	}
	m := anParseMonomKey(k1)
	for v, e := range anParseMonomKey(k2) {
		m[v] += e
	}
	return anFormatMonomKey(m)
}

func (p *anPoly) isZero() bool {
	return len(p.terms) == 0
}

func (p *anPoly) addTerm(key string, c *big.Rat) {
	if c.Sign() == 0 {
		return
	}
	if cur, ok := p.terms[key]; ok {
		cur.Add(cur, c)
		if cur.Sign() == 0 {
			delete(p.terms, key)
		}
	} else {
		p.terms[key] = new(big.Rat).Set(c)
	}
}

func anPolyAdd(a, b *anPoly) *anPoly {
	out := anPolyZero()
	for k, c := range a.terms {
		out.addTerm(k, c)
	}
	for k, c := range b.terms {
		out.addTerm(k, c)
	}
	return out
}

func anPolySub(a, b *anPoly) *anPoly {
	out := anPolyZero()
	for k, c := range a.terms {
		out.addTerm(k, c)
	}
	for k, c := range b.terms {
		out.addTerm(k, new(big.Rat).Neg(c))
	}
	return out
}

func anPolyNeg(a *anPoly) *anPoly {
	out := anPolyZero()
	for k, c := range a.terms {
		out.terms[k] = new(big.Rat).Neg(c)
	}
	return out
}

func anPolyMul(a, b *anPoly) *anPoly {
	out := anPolyZero()
	for k1, c1 := range a.terms {
		for k2, c2 := range b.terms {
			out.addTerm(anMulMonomKey(k1, k2), new(big.Rat).Mul(c1, c2))
		}
	}
	return out
}

func anPolyPow(a *anPoly, exp int) *anPoly {
	res := anPolyInt(1)
	base := a
	e := exp
	for e > 0 {
		if e&1 == 1 {
			res = anPolyMul(res, base)
		}
		e >>= 1
		if e > 0 {
			base = anPolyMul(base, base)
		}
	}
	return res
}

func (p *anPoly) degIn(v string) int {
	d := 0
	for k := range p.terms {
		e := anParseMonomKey(k)[v]
		if e > d {
			d = e
		}
	}
	return d
}

// coeffInVar returns the polynomial coefficient of v^power in p.
func (p *anPoly) coeffInVar(v string, power int) *anPoly {
	out := anPolyZero()
	for k, c := range p.terms {
		m := anParseMonomKey(k)
		if m[v] == power {
			delete(m, v)
			out.addTerm(anFormatMonomKey(m), c)
		}
	}
	return out
}

// divByVarPow divides p by v^power if every term has degree >= power in v.
func (p *anPoly) divByVarPow(v string, power int) (*anPoly, bool) {
	out := anPolyZero()
	for k, c := range p.terms {
		m := anParseMonomKey(k)
		if m[v] < power {
			return nil, false
		}
		m[v] -= power
		if m[v] == 0 {
			delete(m, v)
		}
		out.addTerm(anFormatMonomKey(m), c)
	}
	return out, true
}

func (p *anPoly) substVar(v string, repl *anPoly) *anPoly {
	out := anPolyZero()
	for k, c := range p.terms {
		m := anParseMonomKey(k)
		e := m[v]
		delete(m, v)
		term := anPolyZero()
		term.terms[anFormatMonomKey(m)] = new(big.Rat).Set(c)
		if e > 0 {
			term = anPolyMul(term, anPolyPow(repl, e))
		}
		out = anPolyAdd(out, term)
	}
	return out
}

func (p *anPoly) constVal() (*big.Rat, bool) {
	if len(p.terms) == 0 {
		return big.NewRat(0, 1), true
	}
	if len(p.terms) == 1 {
		if c, ok := p.terms[""]; ok {
			return new(big.Rat).Set(c), true
		}
	}
	return nil, false
}

func (p *anPoly) eval(env map[string]*big.Rat) *big.Rat {
	sum := big.NewRat(0, 1)
	for k, c := range p.terms {
		term := new(big.Rat).Set(c)
		for v, e := range anParseMonomKey(k) {
			val := env[v]
			if val == nil {
				val = big.NewRat(0, 1)
			}
			for i := 0; i < e; i++ {
				term.Mul(term, val)
			}
		}
		sum.Add(sum, term)
	}
	return sum
}

func anFormatRatLean(r *big.Rat) string {
	num := r.Num()
	den := r.Denom()
	if den.Cmp(big.NewInt(1)) == 0 {
		if num.Sign() < 0 {
			return fmt.Sprintf("(-(%s : Rat))", new(big.Int).Neg(num).String())
		}
		return fmt.Sprintf("(%s : Rat)", num.String())
	}
	if num.Sign() < 0 {
		return fmt.Sprintf("(-(%s : Rat) / (%s : Rat))", new(big.Int).Neg(num).String(), den.String())
	}
	return fmt.Sprintf("((%s : Rat) / (%s : Rat))", num.String(), den.String())
}

// toLean renders an anPoly as a clean Lean `Rat` expression.
func (p *anPoly) toLean() string {
	if p.isZero() {
		return "(0 : Rat)"
	}
	var keys []string
	for k := range p.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var parts []string
	for _, k := range keys {
		c := p.terms[k]
		if k == "" {
			parts = append(parts, anFormatRatLean(c))
			continue
		}
		m := anParseMonomKey(k)
		var vars []string
		for v := range m {
			vars = append(vars, v)
		}
		sort.Strings(vars)
		var factors []string
		if c.Cmp(big.NewRat(1, 1)) != 0 {
			factors = append(factors, anFormatRatLean(c))
		}
		for _, v := range vars {
			e := m[v]
			if e == 1 {
				factors = append(factors, v)
			} else {
				factors = append(factors, fmt.Sprintf("%s ^ %d", v, e))
			}
		}
		parts = append(parts, strings.Join(factors, " * "))
	}
	return "(" + strings.Join(parts, " + ") + ")"
}

// anExprToPoly converts a division-free arithmetic expression into an anPoly.
func anExprToPoly(e *anExpr) (*anPoly, bool) {
	if e == nil {
		return nil, false
	}
	switch e.kind {
	case anEKNum:
		return anPolyConst(new(big.Rat).SetInt(e.num)), true
	case anEKVar:
		return anPolyVar(e.name), true
	case anEKCast:
		return anExprToPoly(e.lhs)
	case anEKField:
		// e.g. z.re -> var "z.re"
		if e.lhs != nil && e.lhs.kind == anEKVar {
			return anPolyVar(e.lhs.name + "." + e.name), true
		}
		return nil, false
	case anEKUnary:
		if e.name == "-" {
			sub, ok := anExprToPoly(e.lhs)
			if !ok {
				return nil, false
			}
			return anPolyNeg(sub), true
		}
		return nil, false
	case anEKBin:
		l, ok := anExprToPoly(e.lhs)
		if !ok {
			return nil, false
		}
		if e.name == "^" {
			if e.rhs.kind != anEKNum || !e.rhs.num.IsInt64() {
				return nil, false
			}
			exp := int(e.rhs.num.Int64())
			if exp < 0 || exp > 12 {
				return nil, false
			}
			return anPolyPow(l, exp), true
		}
		r, ok := anExprToPoly(e.rhs)
		if !ok {
			return nil, false
		}
		switch e.name {
		case "+":
			return anPolyAdd(l, r), true
		case "-":
			return anPolySub(l, r), true
		case "*":
			return anPolyMul(l, r), true
		case "/":
			if cv, ok := r.constVal(); ok && cv.Sign() != 0 {
				inv := new(big.Rat).Inv(cv)
				return anPolyMul(l, anPolyConst(inv)), true
			}
			return nil, false
		}
	}
	return nil, false
}

// anExprToRatFunc converts a rational expression into num/den (with denominator list).
func anExprToRatFunc(e *anExpr) (num *anPoly, den *anPoly, ok bool) {
	if e == nil {
		return nil, nil, false
	}
	switch e.kind {
	case anEKNum:
		return anPolyConst(new(big.Rat).SetInt(e.num)), anPolyInt(1), true
	case anEKVar:
		return anPolyVar(e.name), anPolyInt(1), true
	case anEKCast:
		return anExprToRatFunc(e.lhs)
	case anEKUnary:
		if e.name == "-" {
			n, d, ok := anExprToRatFunc(e.lhs)
			if !ok {
				return nil, nil, false
			}
			return anPolyNeg(n), d, true
		}
		return nil, nil, false
	case anEKBin:
		ln, ld, ok := anExprToRatFunc(e.lhs)
		if !ok {
			return nil, nil, false
		}
		if e.name == "^" {
			if e.rhs.kind != anEKNum || !e.rhs.num.IsInt64() {
				return nil, nil, false
			}
			exp := int(e.rhs.num.Int64())
			if exp < 0 || exp > 10 {
				return nil, nil, false
			}
			return anPolyPow(ln, exp), anPolyPow(ld, exp), true
		}
		rn, rd, ok := anExprToRatFunc(e.rhs)
		if !ok {
			return nil, nil, false
		}
		switch e.name {
		case "+":
			return anPolyAdd(anPolyMul(ln, rd), anPolyMul(rn, ld)), anPolyMul(ld, rd), true
		case "-":
			return anPolySub(anPolyMul(ln, rd), anPolyMul(rn, ld)), anPolyMul(ld, rd), true
		case "*":
			return anPolyMul(ln, rn), anPolyMul(ld, rd), true
		case "/":
			if rn.isZero() {
				return nil, nil, false
			}
			return anPolyMul(ln, rd), anPolyMul(ld, rn), true
		}
	}
	return nil, nil, false
}

// ============================================================================
// Section 3: Distance / Abs Bound Recognizer (`|expr| < bound` / `|expr| ≤ bound`)
// ============================================================================

type anDistForm int

const (
	anDFBracket  anDistForm = iota // -bound < expr ∧ expr < bound
	anDFBracketR                   // expr < bound ∧ -bound < expr
	anDFIfLt0                      // (if expr < 0 then -expr else expr) < bound
	anDFIfLe0                      // (if expr ≤ 0 then -expr else expr) < bound
	anDFIf0Le                      // (if 0 ≤ expr then expr else -expr) < bound
	anDFAbsFn                      // absFn (expr) < bound
)

type anDistBound struct {
	expr    string
	bound   string
	strict  bool
	form    anDistForm
	absName string
}

type anCmp struct {
	lhs string
	op  string // "<", "≤", ">", "≥", "=", "≠"
	rhs string
}

func anParseCmp(s string) (anCmp, bool) {
	s = anStripOuterParens(s)
	ops := []string{"≤", "≥", "≠", "<=", ">=", "!=", "<", ">", "="}
	depth := 0
	for i := 0; i < len(s); {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if depth == 0 {
			// Skip `<<<`, `>>>`, `->`, `:=`, `=>`
			if strings.HasPrefix(s[i:], "<<<") || strings.HasPrefix(s[i:], ">>>") {
				i += 3
				continue
			}
			if strings.HasPrefix(s[i:], "->") || strings.HasPrefix(s[i:], ":=") || strings.HasPrefix(s[i:], "=>") {
				i += 2
				continue
			}
			for _, op := range ops {
				if strings.HasPrefix(s[i:], op) {
					normOp := op
					switch op {
					case "<=":
						normOp = "≤"
					case ">=":
						normOp = "≥"
					case "!=":
						normOp = "≠"
					}
					lhs := strings.TrimSpace(s[:i])
					rhs := strings.TrimSpace(s[i+len(op):])
					if lhs != "" && rhs != "" {
						return anCmp{lhs: lhs, op: normOp, rhs: rhs}, true
					}
				}
			}
		}
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += sz
	}
	return anCmp{}, false
}

func anNormCmpLtLe(c anCmp) (lhs, rhs string, strict bool, ok bool) {
	switch c.op {
	case "<":
		return c.lhs, c.rhs, true, true
	case "≤":
		return c.lhs, c.rhs, false, true
	case ">":
		return c.rhs, c.lhs, true, true
	case "≥":
		return c.rhs, c.lhs, false, true
	default:
		return "", "", false, false
	}
}

func anIsNegOf(negStr, posStr string) bool {
	a := strings.TrimSpace(negStr)
	b := anStripOuterParens(posStr)
	if !strings.HasPrefix(a, "-") {
		return false
	}
	inner := anStripOuterParens(strings.TrimSpace(a[1:]))
	return inner == b
}

func anExtractDistBound(s string, absFns map[string]bool) (anDistBound, bool) {
	s = anStripOuterParens(s)
	// Case 1: Bracket form `A ∧ B`
	parts := anSplitTopAnd(s)
	if len(parts) == 2 {
		c1, ok1 := anParseCmp(parts[0])
		c2, ok2 := anParseCmp(parts[1])
		if ok1 && ok2 {
			l1, r1, st1, ok1 := anNormCmpLtLe(c1)
			l2, r2, st2, ok2 := anNormCmpLtLe(c2)
			if ok1 && ok2 && st1 == st2 {
				// -bound < expr ∧ expr < bound
				if anStripOuterParens(r1) == anStripOuterParens(l2) && anIsNegOf(l1, r2) {
					return anDistBound{
						expr:   anStripOuterParens(l2),
						bound:  anStripOuterParens(r2),
						strict: st1,
						form:   anDFBracket,
					}, true
				}
				// expr < bound ∧ -bound < expr
				if anStripOuterParens(l1) == anStripOuterParens(r2) && anIsNegOf(l2, r1) {
					return anDistBound{
						expr:   anStripOuterParens(l1),
						bound:  anStripOuterParens(r1),
						strict: st1,
						form:   anDFBracketR,
					}, true
				}
			}
		}
	}

	// Case 2: Single inequality `absExpr < bound` or `absExpr ≤ bound`
	c, ok := anParseCmp(s)
	if !ok {
		return anDistBound{}, false
	}
	lhs, rhs, strict, ok := anNormCmpLtLe(c)
	if !ok {
		return anDistBound{}, false
	}
	lhs = anStripOuterParens(lhs)
	rhs = anStripOuterParens(rhs)

	// 2a: `absFn arg`
	for fn := range absFns {
		if strings.HasPrefix(lhs, fn+" ") || strings.HasPrefix(lhs, fn+"(") {
			arg := anStripOuterParens(strings.TrimSpace(lhs[len(fn):]))
			if arg != "" {
				return anDistBound{
					expr:    arg,
					bound:   rhs,
					strict:  strict,
					form:    anDFAbsFn,
					absName: fn,
				}, true
			}
		}
	}

	// 2b: inline `if expr < 0 then -expr else expr`
	if strings.HasPrefix(lhs, "if ") {
		if inner, form, ok := anParseInlineAbs(lhs); ok {
			return anDistBound{
				expr:   inner,
				bound:  rhs,
				strict: strict,
				form:   form,
			}, true
		}
	}

	return anDistBound{}, false
}

func anParseInlineAbs(s string) (string, anDistForm, bool) {
	s = anStripOuterParens(s)
	if !strings.HasPrefix(s, "if ") {
		return "", 0, false
	}
	thenIdx := strings.Index(s, " then ")
	elseIdx := strings.Index(s, " else ")
	if thenIdx < 0 || elseIdx < thenIdx {
		return "", 0, false
	}
	cond := strings.TrimSpace(s[3:thenIdx])
	tBr := anStripOuterParens(strings.TrimSpace(s[thenIdx+6 : elseIdx]))
	eBr := anStripOuterParens(strings.TrimSpace(s[elseIdx+6:]))
	c, ok := anParseCmp(cond)
	if !ok {
		return "", 0, false
	}
	if (c.op == "<" || c.op == "≤") && strings.TrimSpace(c.rhs) == "0" {
		e := anStripOuterParens(c.lhs)
		if anIsNegOf(tBr, e) && eBr == e {
			if c.op == "<" {
				return e, anDFIfLt0, true
			}
			return e, anDFIfLe0, true
		}
	}
	if (c.op == "≤" || c.op == "<") && strings.TrimSpace(c.lhs) == "0" {
		e := anStripOuterParens(c.rhs)
		if tBr == e && anIsNegOf(eBr, e) {
			return e, anDFIf0Le, true
		}
	}
	return "", 0, false
}

// anIsPosHyp checks if h is `0 < v` or `v > 0`.
func anIsPosHyp(h, v string) bool {
	c, ok := anParseCmp(h)
	if !ok {
		return false
	}
	l, r, strict, ok := anNormCmpLtLe(c)
	return ok && strict && strings.TrimSpace(l) == "0" && anStripOuterParens(r) == v
}

// anIsNonnegHyp checks if h is `0 ≤ v` or `v ≥ 0`.
func anIsNonnegHyp(h, v string) bool {
	c, ok := anParseCmp(h)
	if !ok {
		return false
	}
	l, r, strict, ok := anNormCmpLtLe(c)
	return ok && !strict && strings.TrimSpace(l) == "0" && anStripOuterParens(r) == v
}

func anUnfoldAbsTac(absName string) string {
	if absName == "Rat.abs" {
		return "simp only [Rat.abs]"
	}
	return fmt.Sprintf("dsimp only [%s]", absName)
}

// anEmitDistGoal emits tactics closing a goal of shape `db` given that `hLo` and `hHi`
// prove `-bound < expr` (or `≤`) and `expr < bound` (or `≤`) respectively.
func anEmitDistGoal(db anDistBound, hLo, hHi string) string {
	switch db.form {
	case anDFBracket:
		return fmt.Sprintf("exact ⟨%s, %s⟩", hLo, hHi)
	case anDFBracketR:
		return fmt.Sprintf("exact ⟨%s, %s⟩", hHi, hLo)
	case anDFAbsFn:
		return fmt.Sprintf("%s; split <;> grind", anUnfoldAbsTac(db.absName))
	case anDFIfLt0, anDFIfLe0, anDFIf0Le:
		return "split <;> grind"
	default:
		return "grind"
	}
}

// anEmitUnpackDistHyp emits tactics that turn a hypothesis `hName` of shape `db`
// into two bounds in context (usable directly by `grind`).
func anEmitUnpackDistHyp(used map[string]bool, hName string, db anDistBound) string {
	switch db.form {
	case anDFBracket, anDFBracketR:
		return "" // `grind` directly sees `A ∧ B`
	case anDFAbsFn:
		hLo := anFreshName(used, "h_alo")
		hHi := anFreshName(used, "h_ahi")
		op := "<"
		if !db.strict {
			op = "≤"
		}
		unfold := anUnfoldAbsTac(db.absName)
		return fmt.Sprintf(
			"  have %s : -(%s) %s %s := by %s at %s; split at %s <;> grind\n"+
				"  have %s : %s %s %s := by %s at %s; split at %s <;> grind\n",
			hLo, db.bound, op, db.expr, unfold, hName, hName,
			hHi, db.expr, op, db.bound, unfold, hName, hName,
		)
	case anDFIfLt0, anDFIfLe0, anDFIf0Le:
		hLo := anFreshName(used, "h_alo")
		hHi := anFreshName(used, "h_ahi")
		op := "<"
		if !db.strict {
			op = "≤"
		}
		return fmt.Sprintf(
			"  have %s : -(%s) %s %s := by split at %s <;> grind\n"+
				"  have %s : %s %s %s := by split at %s <;> grind\n",
			hLo, db.bound, op, db.expr, hName,
			hHi, db.expr, op, db.bound, hName,
		)
	}
	return ""
}

// ============================================================================
// Section 4: Reusable Pure-Core Lean 4.37.1 Helper Lemma Emitters
// ============================================================================

// anEmitRatMulDenHelper emits a local `have <name> : ∀ q : Rat, q * (q.den : Rat) = (q.num : Rat)`.
func anEmitRatMulDenHelper(used map[string]bool) (string, string) {
	fn := anFreshName(used, "an_mul_den")
	q := anFreshName(used, "q")
	h0 := anFreshName(used, "h0")
	h1 := anFreshName(used, "h1")
	hc := anFreshName(used, "hc")
	hd := anFreshName(used, "hd")
	h2 := anFreshName(used, "h2")
	x := anFreshName(used, "x")
	code := fmt.Sprintf(`  have %s : ∀ %s : Rat, %s * (%s.den : Rat) = (%s.num : Rat) := fun %s => by
    have %s : %s = (%s.num : Rat) / ((%s.den : Int) : Rat) := by
      have %s := (Rat.num_divInt_den %s).symm
      rw [Rat.divInt_eq_div] at %s
      exact %s
    have %s : ((%s.den : Int) : Rat) = (%s.den : Rat) := by apply Rat.ext <;> simp
    rw [%s] at %s
    have %s : (%s.den : Rat) ≠ 0 := by
      have := %s.den_pos
      intro %s
      have %s := congrArg Rat.num %s
      simp at %s
      omega
    have %s := congrArg (fun %s => %s * (%s.den : Rat)) %s
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ %s, Rat.mul_one] at %s
    exact %s
`, fn, q, q, q, q, q,
		h1, q, q, q,
		h0, q, h0, h0,
		hc, q, q,
		hc, h1,
		hd, q, q, h0, h2, h0, h2,
		h2, x, x, q, h1,
		hd, h2, h2)
	return fn, code
}

// anEmitSqNonnegHelper emits `have <name> : ∀ a : Rat, 0 ≤ a * a`.
func anEmitSqNonnegHelper(used map[string]bool) (string, string) {
	fn := anFreshName(used, "an_sq_nonneg")
	a := anFreshName(used, "a")
	h := anFreshName(used, "h")
	h1 := anFreshName(used, "h1")
	h2 := anFreshName(used, "h2")
	code := fmt.Sprintf(`  have %s : ∀ %s : Rat, 0 ≤ %s * %s := fun %s => by
    by_cases %s : 0 ≤ %s
    · exact Rat.mul_nonneg %s %s
    · have %s : 0 ≤ (-%s) * (-%s) := Rat.mul_nonneg (by grind) (by grind)
      have %s : (-%s) * (-%s) = %s * %s := by grind
      rw [← %s]; exact %s
`, fn, a, a, a, a, h, a, h, h, h1, a, a, h2, a, a, a, a, h2, h1)
	return fn, code
}

// anEmitAbsProdLtHelper emits:
// `have <fn> : ∀ (h δ R M : Rat), 0 < M → -δ < h → h < δ → -M ≤ R → R ≤ M → -(δ * M) < h * R ∧ h * R < δ * M`
func anEmitAbsProdLtHelper(used map[string]bool) (string, string) {
	fn := anFreshName(used, "an_abs_prod")
	h := anFreshName(used, "hv")
	d := anFreshName(used, "dv")
	r := anFreshName(used, "rv")
	m := anFreshName(used, "mv")
	hm := anFreshName(used, "hm")
	hh1 := anFreshName(used, "hh1")
	hh2 := anFreshName(used, "hh2")
	hr1 := anFreshName(used, "hr1")
	hr2 := anFreshName(used, "hr2")
	id1 := anFreshName(used, "id1")
	id2 := anFreshName(used, "id2")
	p1 := anFreshName(used, "p1")
	p2 := anFreshName(used, "p2")
	p3 := anFreshName(used, "p3")
	p4 := anFreshName(used, "p4")
	hrp := anFreshName(used, "hrp")
	hrm := anFreshName(used, "hrm")
	s1 := anFreshName(used, "s1")
	s2 := anFreshName(used, "s2")
	code := fmt.Sprintf(`  have %s : ∀ (%s %s %s %s : Rat), 0 < %s → -%s < %s → %s < %s → -%s ≤ %s → %s ≤ %s → -(%s * %s) < %s * %s ∧ %s * %s < %s * %s := by
    intro %s %s %s %s %s %s %s %s %s
    have %s : 2 * (%s * %s - %s * %s) = (%s - %s) * (%s + %s) + (%s + %s) * (%s - %s) := by grind
    have %s : 2 * (%s * %s + %s * %s) = (%s + %s) * (%s + %s) + (%s - %s) * (%s - %s) := by grind
    have %s : 0 ≤ (%s - %s) * (%s + %s) := Rat.mul_nonneg (by grind) (by grind)
    have %s : 0 ≤ (%s + %s) * (%s - %s) := Rat.mul_nonneg (by grind) (by grind)
    have %s : 0 ≤ (%s + %s) * (%s + %s) := Rat.mul_nonneg (by grind) (by grind)
    have %s : 0 ≤ (%s - %s) * (%s - %s) := Rat.mul_nonneg (by grind) (by grind)
    by_cases %s : 0 < %s + %s
    · have %s : 0 < (%s - %s) * (%s + %s) := Rat.mul_pos (by grind) %s
      have %s : 0 < (%s + %s) * (%s + %s) := Rat.mul_pos (by grind) %s
      grind
    · have %s : 0 < %s - %s := by grind
      have %s : 0 < (%s + %s) * (%s - %s) := Rat.mul_pos (by grind) %s
      have %s : 0 < (%s - %s) * (%s - %s) := Rat.mul_pos (by grind) %s
      grind
`, fn, h, d, r, m, m, d, h, h, d, m, r, r, m, d, m, h, r, h, r, d, m,
		h, d, r, m, hm, hh1, hh2, hr1, hr2,
		id1, d, m, h, r, d, h, m, r, d, h, m, r,
		id2, d, m, h, r, d, h, m, r, d, h, m, r,
		p1, d, h, m, r,
		p2, d, h, m, r,
		p3, d, h, m, r,
		p4, d, h, m, r,
		hrp, m, r,
		s1, d, h, m, r, hrp,
		s2, d, h, m, r, hrp,
		hrm, m, r,
		s1, d, h, m, r, hrm,
		s2, d, h, m, r, hrm)
	return fn, code
}

// anEmitPolyBoundProof emits a proof that `-M ≤ R ∧ R ≤ M` for any polynomial R
// in variables `vars` plus `hVar` (assuming `-1 < hVar ∧ hVar < 1`), returning
// (M_expr, proof_lines, hM_pos_name, hR_bound_name).
func anEmitPolyBoundProof(used map[string]bool, R *anPoly, hVar, hH1, hSqFn string) (string, string, string, string) {
	// For each non-h variable v appearing in R, bound |v| ≤ 1 + v^2.
	varSet := map[string]bool{}
	for k := range R.terms {
		for v := range anParseMonomKey(k) {
			if v != hVar {
				varSet[v] = true
			}
		}
	}
	var vars []string
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)

	var sb strings.Builder
	vBound := map[string]string{}
	vBExpr := map[string]string{}
	for _, v := range vars {
		hb := anFreshName(used, "hb_"+v)
		bExpr := fmt.Sprintf("(1 + %s * %s)", v, v)
		vBExpr[v] = bExpr
		vBound[v] = hb
		fmt.Fprintf(&sb, "  have %s : -%s ≤ %s ∧ %s ≤ %s := by\n"+
			"    have := %s (%s - 1)\n"+
			"    have := %s (%s + 1)\n"+
			"    grind\n", hb, bExpr, v, v, bExpr, hSqFn, v, hSqFn, v)
	}

	// Emit helper for non-strict product bound:
	// |a| ≤ A ∧ |b| ≤ B → |a * b| ≤ A * B (when 0 ≤ A, 0 ≤ B)
	hProdLe := anFreshName(used, "an_prod_le")
	{
		a := anFreshName(used, "pa")
		b := anFreshName(used, "pb")
		A := anFreshName(used, "pA")
		B := anFreshName(used, "pB")
		h1 := anFreshName(used, "hp1")
		h2 := anFreshName(used, "hp2")
		h3 := anFreshName(used, "hp3")
		h4 := anFreshName(used, "hp4")
		fmt.Fprintf(&sb, `  have %s : ∀ (%s %s %s %s : Rat), -%s ≤ %s → %s ≤ %s → -%s ≤ %s → %s ≤ %s → -(%s * %s) ≤ %s * %s ∧ %s * %s ≤ %s * %s := by
    intro %s %s %s %s %s %s %s %s
    have : 2 * (%s * %s - %s * %s) = (%s - %s) * (%s + %s) + (%s + %s) * (%s - %s) := by grind
    have : 2 * (%s * %s + %s * %s) = (%s + %s) * (%s + %s) + (%s - %s) * (%s - %s) := by grind
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s - %s) (by grind : (0 : Rat) ≤ %s + %s)
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s + %s) (by grind : (0 : Rat) ≤ %s - %s)
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s + %s) (by grind : (0 : Rat) ≤ %s + %s)
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ %s - %s) (by grind : (0 : Rat) ≤ %s - %s)
    grind
`, hProdLe, a, b, A, B, A, a, a, A, B, b, b, B, A, B, a, b, a, b, A, B,
			a, b, A, B, h1, h2, h3, h4,
			A, B, a, b, A, a, B, b, A, a, B, b,
			A, B, a, b, A, a, B, b, A, a, B, b,
			A, a, B, b,
			A, a, B, b,
			A, a, B, b,
			A, a, B, b)
	}

	// Bound each term of R.
	var keys []string
	for k := range R.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)

	var mTerms []string
	var termHyps []string
	for _, k := range keys {
		c := R.terms[k]
		absC := new(big.Rat).Abs(c)
		cStr := anFormatRatLean(c)
		absCStr := anFormatRatLean(absC)

		m := anParseMonomKey(k)
		// Build factor-by-factor bound starting from constant c bounded by |c|.
		curExpr := cStr
		curBound := absCStr
		curHyp := anFreshName(used, "ht")
		fmt.Fprintf(&sb, "  have %s : -(%s) ≤ %s ∧ %s ≤ %s := by grind\n", curHyp, curBound, curExpr, curExpr, curBound)

		var mVars []string
		for v := range m {
			mVars = append(mVars, v)
		}
		sort.Strings(mVars)
		for _, v := range mVars {
			exp := m[v]
			var facBound, facHyp string
			if v == hVar {
				facBound = "(1 : Rat)"
				facHyp = hH1
			} else {
				facBound = vBExpr[v]
				facHyp = vBound[v]
			}
			for j := 0; j < exp; j++ {
				nextExpr := fmt.Sprintf("(%s * %s)", curExpr, v)
				nextBound := fmt.Sprintf("(%s * %s)", curBound, facBound)
				nextHyp := anFreshName(used, "ht")
				fmt.Fprintf(&sb, "  have %s : -(%s) ≤ %s ∧ %s ≤ %s := %s %s %s %s %s %s.1 %s.2 (by grind : -(%s) ≤ %s) (by grind : %s ≤ %s)\n",
					nextHyp, nextBound, nextExpr, nextExpr, nextBound,
					hProdLe, curExpr, v, curBound, facBound, curHyp, curHyp, facBound, v, v, facBound)
				_ = facHyp
				curExpr = nextExpr
				curBound = nextBound
				curHyp = nextHyp
			}
		}
		mTerms = append(mTerms, curBound)
		termHyps = append(termHyps, curHyp)
	}

	mExpr := "(1 : Rat)"
	if len(mTerms) > 0 {
		mExpr = "(" + strings.Join(mTerms, " + ") + " + 1)"
	}
	hMPos := anFreshName(used, "hM_pos")
	// Prove 0 < M using non-negativity of each vBExpr (1 + v*v ≥ 1) and |c| ≥ 0
	var posLines strings.Builder
	for _, v := range vars {
		fmt.Fprintf(&posLines, "    have := %s %s\n", hSqFn, v)
	}
	// Each mTerm is a product of nonneg factors: prove each ≥ 0 via Rat.mul_nonneg or simply note -B ≤ T ∧ T ≤ B implies 0 ≤ B!
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n%s    grind\n", hMPos, mExpr, posLines.String())

	hRBound := anFreshName(used, "hR_bound")
	fmt.Fprintf(&sb, "  have %s : -(%s) ≤ %s ∧ %s ≤ %s := by grind\n", hRBound, mExpr, R.toLean(), R.toLean(), mExpr)
	_ = termHyps

	return mExpr, sb.String(), hMPos, hRBound
}

// ============================================================================
// Section 5: Frontier 1 — Constructive ε-N / ε-δ Limits, Continuity & Cauchy
// ============================================================================

type anLimitSpec struct {
	epsVar string
	nVar   string
	idxVar string
	expr   string // the expression inside |expr| < eps, usually `f n - L`
	strict bool
	dist   anDistBound
	hypIdx int // index in hyps (-1 if goal)
}

type anVarDecl struct {
	name string
	typ  string
}

type anFact struct {
	expr    string
	hypName string
}

type anParsedLimHyp struct {
	spec    anLimitSpec
	hypName string
	fnTerm  string
	limExpr string
}

func anParseLimitSpec(s string, absFns map[string]bool) (anLimitSpec, bool) {
	// ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → |expr| < ε
	bs, hyps, conc := anPeelPrefix(s)
	var epsVar string
	for _, b := range bs {
		if len(b.names) == 1 && (b.typ == "Rat" || b.typ == "") {
			epsVar = b.names[0]
		}
	}
	if epsVar == "" || len(hyps) != 1 || !anIsPosHyp(hyps[0], epsVar) {
		return anLimitSpec{}, false
	}
	nVar, nTyp, exBody, ok := anPeelOneExists(conc)
	if !ok || (nTyp != "Nat" && nTyp != "") {
		return anLimitSpec{}, false
	}
	nbs, nhyps, nconc := anPeelPrefix(exBody)
	if len(nbs) != 1 || len(nbs[0].names) != 1 || len(nhyps) != 1 {
		return anLimitSpec{}, false
	}
	idxVar := nbs[0].names[0]
	// Check `N ≤ n` or `n ≥ N`
	c, ok := anParseCmp(nhyps[0])
	if !ok {
		return anLimitSpec{}, false
	}
	l, r, strict, ok := anNormCmpLtLe(c)
	if !ok || strict || anStripOuterParens(l) != nVar || anStripOuterParens(r) != idxVar {
		return anLimitSpec{}, false
	}
	db, ok := anExtractDistBound(nconc, absFns)
	if !ok || anStripOuterParens(db.bound) != epsVar {
		return anLimitSpec{}, false
	}
	return anLimitSpec{
		epsVar: epsVar,
		nVar:   nVar,
		idxVar: idxVar,
		expr:   db.expr,
		strict: db.strict,
		dist:   db,
		hypIdx: -1,
	}, true
}

func anSynthAnalysisRat(stmt string) (string, bool) {
	lets, body := anStripLeadingLets(stmt)
	absFns := map[string]bool{"Rat.abs": true}
	for _, ld := range lets {
		if ld.isAbs {
			absFns[ld.name] = true
		}
	}

	used := anCollectIdents(stmt)
	binders, hyps, items, conc := anPeelPrefixOrdered(body)

	// Flatten binders into ordered list of (name, type).
	var allVars []anVarDecl
	varTypes := map[string]string{}
	for _, b := range binders {
		for _, nm := range b.names {
			allVars = append(allVars, anVarDecl{name: nm, typ: b.typ})
			varTypes[nm] = b.typ
		}
	}

	// Build intro header preserving exact interleaved order of ∀ binders and → hypotheses.
	var introNames []string
	var hypNames []string
	for _, it := range items {
		if it.isHyp {
			hn := anFreshName(used, "h")
			hypNames = append(hypNames, hn)
			introNames = append(introNames, hn)
		} else {
			introNames = append(introNames, it.varName)
		}
	}

	// Also split conjunctive hypotheses into individual facts in our view.
	var facts []anFact
	for i, h := range hyps {
		parts := anSplitTopAnd(h)
		if len(parts) == 1 {
			facts = append(facts, anFact{expr: parts[0], hypName: hypNames[i]})
		} else {
			for idx, p := range parts {
				// Access via .1, .2.1, etc.
				acc := hypNames[i]
				for k := 0; k < idx; k++ {
					acc += ".2"
				}
				if idx < len(parts)-1 {
					acc += ".1"
				}
				facts = append(facts, anFact{expr: p, hypName: acc})
			}
		}
	}

	// Build let-intro prefix if stmt had leading `let`s.
	letIntro := ""
	if len(lets) > 0 {
		var lnames []string
		for _, ld := range lets {
			lnames = append(lnames, ld.name)
		}
		letIntro = "  intro " + strings.Join(lnames, " ") + "\n"
	}
	introPrefix := letIntro
	if len(introNames) > 0 {
		introPrefix += "  intro " + strings.Join(introNames, " ") + "\n"
	}

	// ---- Sub-engine 1A: Explicit Rational Sequence Limits ----
	// Goal is `∃ N : Nat, ∀ n : Nat, N ≤ n → |seq(n) - L| < ε`
	// where `ε : Rat` and `0 < ε` are in binders/hyps!
	if proof, ok := anTryExplicitSeqLimit(used, introPrefix, allVars, varTypes, facts, conc, absFns); ok {
		return proof, true
	}

	// ---- Sub-engine 1B: Abstract Limit Laws (Uniqueness, Linear Combo, Squeeze, Cauchy) ----
	if proof, ok := anTryAbstractLimitLaws(used, introPrefix, varTypes, facts, conc, absFns); ok {
		return proof, true
	}

	// ---- Sub-engine 1C: Lipschitz Continuity, Polynomial Continuity, Banach Contraction ----
	if proof, ok := anTryContinuityAndBanach(used, introPrefix, varTypes, facts, conc, absFns); ok {
		return proof, true
	}

	return "", false
}

// anTryExplicitSeqLimit handles constructive ε-N limits for explicit rational sequences:
// e.g. `1 / (n + 1) → 0`, `c / (a * n + b) → 0`, `(a * n + b) / (c * n + d) → a / c`,
// `1 / (n + 1)^2 → 0`, constant sequences, etc.
func anTryExplicitSeqLimit(
	used map[string]bool,
	introPrefix string,
	allVars []anVarDecl,
	varTypes map[string]string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	// Check if conc is `∃ N : Nat, ∀ n : Nat, N ≤ n → |expr| < ε`
	nVar, nTyp, exBody, ok := anPeelOneExists(conc)
	if !ok || (nTyp != "Nat" && nTyp != "") {
		return "", false
	}
	nbs, nhyps, nconc := anPeelPrefix(exBody)
	if len(nbs) != 1 || len(nbs[0].names) != 1 || len(nhyps) != 1 {
		return "", false
	}
	idxVar := nbs[0].names[0]
	c, ok := anParseCmp(nhyps[0])
	if !ok {
		return "", false
	}
	l, r, strict, ok := anNormCmpLtLe(c)
	if !ok || strict || anStripOuterParens(l) != nVar || anStripOuterParens(r) != idxVar {
		return "", false
	}
	db, ok := anExtractDistBound(nconc, absFns)
	if !ok {
		return "", false
	}
	epsVar := anStripOuterParens(db.bound)
	// Verify `0 < epsVar` is in facts!
	epsPosHyp := ""
	for _, f := range facts {
		if anIsPosHyp(f.expr, epsVar) {
			epsPosHyp = f.hypName
			break
		}
	}
	if epsPosHyp == "" {
		return "", false
	}

	// Parse `db.expr` as an exact rational function of `idxVar` (and parameters).
	parsedExpr, err := anParseExpr(db.expr)
	if err != nil {
		return "", false
	}
	num, den, ok := anExprToRatFunc(parsedExpr)
	if !ok {
		return "", false
	}

	// Case 0: Constant zero difference (seq(n) == L identically, e.g. constant sequence).
	if num.isZero() {
		hn := anFreshName(used, "hn")
		hLo := anFreshName(used, "h_lo")
		hHi := anFreshName(used, "h_hi")
		var sb strings.Builder
		sb.WriteString(introPrefix)
		fmt.Fprintf(&sb, "  refine ⟨1, fun %s %s => ?_⟩\n", idxVar, hn)
		fmt.Fprintf(&sb, "  have %s : -(%s) < %s := by grind\n", hLo, epsVar, db.expr)
		fmt.Fprintf(&sb, "  have %s : %s < %s := by grind\n", hHi, db.expr, epsVar)
		fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(db, hLo, hHi))
		return sb.String(), true
	}

	degNum := num.degIn(idxVar)
	degDen := den.degIn(idxVar)
	// Soundness check: for `num(n) / den(n) → 0`, we MUST have deg_n(num) < deg_n(den)!
	if degNum >= degDen {
		return "", false
	}

	// Extract positive/nonneg parameter hypotheses from facts.
	posVars := map[string]bool{}
	nonnegVars := map[string]bool{}
	for _, f := range facts {
		if fc, ok := anParseCmp(f.expr); ok {
			fl, fr, st, ok := anNormCmpLtLe(fc)
			if ok && strings.TrimSpace(fl) == "0" {
				v := anStripOuterParens(fr)
				if st {
					posVars[v] = true
					nonnegVars[v] = true
				} else {
					nonnegVars[v] = true
				}
			}
		}
	}

	// Support degNum == 0 and degDen >= 1:
	// diff(n) = C / Q(n), where C is independent of n and Q(n) has positive leading coeff.
	if degNum == 0 && degDen >= 1 {
		leadCoeff := den.coeffInVar(idxVar, degDen)
		// Check if leadCoeff is a positive rational constant or a known-positive Rat variable/product!
		leadConst, isLeadConst := leadCoeff.constVal()
		if isLeadConst && leadConst.Sign() <= 0 {
			// Try negating both num and den!
			if leadConst.Sign() < 0 {
				num = anPolyNeg(num)
				den = anPolyNeg(den)
				leadConst = new(big.Rat).Neg(leadConst)
			} else {
				return "", false
			}
		}
		if !isLeadConst {
			// Check if leadCoeff is a single positive variable (e.g. `a` or `c^2`)
			if !anPolyKnownPos(leadCoeff, posVars) {
				return "", false
			}
		}

		// Check all lower-degree terms of den in idxVar:
		// If degDen == 1: den(n) = a * n + b.
		// If degDen >= 2: check if den(n) = (a*n + b)^k or a*n^k + ... with nonneg lower coeffs.
		// For general den(n) = a_d * n^d + a_{d-1} * n^{d-1} + ... + a_0:
		// We prove for large n ≥ N:
		//   (1) den(n) > 0
		//   (2) |num| < ε * den(n)
		// Using our exact Archimedean witness!
		if degDen == 1 {
			aPoly := den.coeffInVar(idxVar, 1)
			bPoly := den.coeffInVar(idxVar, 0)
			return anEmitLinearDenLimitProof(used, introPrefix, epsVar, epsPosHyp, idxVar, db, num, aPoly, bPoly, posVars, nonnegVars)
		}
		if degDen == 2 {
			// E.g. 1 / ((n : Rat) + 1)^2 or c / (a * n + b)^2 or 1 / (n^2 + 1)
			a2 := den.coeffInVar(idxVar, 2)
			a1 := den.coeffInVar(idxVar, 1)
			a0 := den.coeffInVar(idxVar, 0)
			// Verify a2 > 0, a1 ≥ 0, a0 ≥ 0 (so for n ≥ 1, den(n) ≥ a2 * n + a1 + a0 ≥ a2 * n)
			if anPolyKnownPos(a2, posVars) && anPolyKnownNonneg(a1, nonnegVars) && anPolyKnownNonneg(a0, nonnegVars) {
				return anEmitQuadDenLimitProof(used, introPrefix, epsVar, epsPosHyp, idxVar, db, num, a2, a1, a0)
			}
		}
	}

	return "", false
}

func anPolyKnownPos(p *anPoly, posVars map[string]bool) bool {
	if p.isZero() {
		return false
	}
	if c, ok := p.constVal(); ok {
		return c.Sign() > 0
	}
	// Every term has positive coeff and all vars in posVars (or even powers of posVars)
	for k, c := range p.terms {
		if c.Sign() <= 0 {
			return false
		}
		for v := range anParseMonomKey(k) {
			if !posVars[v] {
				return false
			}
		}
	}
	return true
}

func anPolyKnownNonneg(p *anPoly, nonnegVars map[string]bool) bool {
	if p.isZero() {
		return true
	}
	if c, ok := p.constVal(); ok {
		return c.Sign() >= 0
	}
	for k, c := range p.terms {
		if c.Sign() < 0 {
			return false
		}
		for v := range anParseMonomKey(k) {
			if !nonnegVars[v] {
				return false
			}
		}
	}
	return true
}

func anEmitLinearDenLimitProof(
	used map[string]bool,
	introPrefix, epsVar, epsPosHyp, idxVar string,
	db anDistBound,
	numPoly, aPoly, bPoly *anPoly,
	posVars, nonnegVars map[string]bool,
) (string, bool) {
	// We need a > 0!
	if !anPolyKnownPos(aPoly, posVars) {
		return "", false
	}

	mulDenFn, mulDenCode := anEmitRatMulDenHelper(used)
	var sb strings.Builder
	sb.WriteString(introPrefix)
	sb.WriteString(mulDenCode)

	cExpr := numPoly.toLean()
	aExpr := aPoly.toLean()
	bExpr := bPoly.toLean()

	// Define local Rat abbreviations for C, A, B so witnesses work for arbitrary parameters!
	cName := anFreshName(used, "anC")
	aName := anFreshName(used, "anA")
	bName := anFreshName(used, "anB")
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", cName, cExpr)
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", aName, aExpr)
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", bName, bExpr)

	// Prove A > 0
	hAPos := anFreshName(used, "hA_pos")
	if _, ok := aPoly.constVal(); ok {
		fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by dsimp only [%s]; grind\n", hAPos, aName, aName)
	} else {
		// Product/sum of positive vars
		fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n    dsimp only [%s]\n    %s\n", hAPos, aName, aName, anEmitPosPolyTactic(aPoly))
	}

	// Prove ε.num ≥ 1, A.num ≥ 1, |C| ≤ C.num.natAbs, |B| ≤ B.num.natAbs
	hEpsNum := anFreshName(used, "h_enum")
	hANum := anFreshName(used, "h_anum")
	hCBnd := anFreshName(used, "h_cbnd")
	hBBnd := anFreshName(used, "h_bbnd")
	fmt.Fprintf(&sb, `  have %s : (1 : Rat) ≤ (%s.num : Rat) := by
    have hlt := (Rat.lt_iff 0 %s).mp %s; simp at hlt
    rw [Rat.le_iff]; simp; omega
  have %s : (1 : Rat) ≤ (%s.num : Rat) := by
    have hlt := (Rat.lt_iff 0 %s).mp %s; simp at hlt
    rw [Rat.le_iff]; simp; omega
  have %s : -(%s.num.natAbs : Rat) ≤ %s ∧ %s ≤ (%s.num.natAbs : Rat) := by
    have hden1 : (1 : Int) ≤ (%s.den : Int) := by have := %s.den_pos; omega
    constructor
    · rw [Rat.le_iff]; simp; nlinarith_dummy
    · rw [Rat.le_iff]; simp; nlinarith_dummy
`, hEpsNum, epsVar, epsVar, epsPosHyp,
		hANum, aName, aName, hAPos,
		hCBnd, cName, cName, cName, cName, cName, cName)
	// Wait: never emit nlinarith_dummy! Let's prove |q| ≤ q.num.natAbs cleanly using mulDenFn!
	// q * q.den = q.num, and 1 ≤ q.den!
	// Since q.den ≥ 1:
	//   -q.num.natAbs * q.den ≤ -q.num.natAbs ≤ q.num = q * q.den ≤ q.num.natAbs ≤ q.num.natAbs * q.den!
	// Divide by q.den > 0 (or Rat.le_iff directly: (-q.num.natAbs : Int) * q.den ≤ q.num * 1)!
	// Even better: `Int.mul_le_mul_of_nonneg_left` or `by_cases`! Let's rewrite cleanly without any dummy!
	sb.Reset()
	sb.WriteString(introPrefix)
	sb.WriteString(mulDenCode)

	// Emit clean helper `an_abs_le_natAbs : ∀ q : Rat, -(q.num.natAbs : Rat) ≤ q ∧ q ≤ (q.num.natAbs : Rat)`
	absNatFn := anFreshName(used, "an_abs_nat")
	{
		q := anFreshName(used, "q")
		hd := anFreshName(used, "hd")
		hm := anFreshName(used, "hm")
		hdPos := anFreshName(used, "hd_pos")
		h1 := anFreshName(used, "h1")
		h2 := anFreshName(used, "h2")
		fmt.Fprintf(&sb, `  have %s : ∀ %s : Rat, -(%s.num.natAbs : Rat) ≤ %s ∧ %s ≤ (%s.num.natAbs : Rat) := fun %s => by
    have %s : (1 : Rat) ≤ (%s.den : Rat) := by
      have := %s.den_pos; rw [Rat.le_iff]; simp; omega
    have %s : (0 : Rat) < (%s.den : Rat) := by grind
    have %s := %s %s
    have %s : -(%s.num.natAbs : Rat) ≤ (%s.num : Rat) ∧ (%s.num : Rat) ≤ (%s.num.natAbs : Rat) := by
      constructor <;> (rw [Rat.le_iff]; simp; omega)
    have %s : -(%s.num.natAbs : Rat) * (%s.den : Rat) ≤ %s * (%s.den : Rat) ∧ %s * (%s.den : Rat) ≤ (%s.num.natAbs : Rat) * (%s.den : Rat) := by
      have hna : (0 : Rat) ≤ (%s.num.natAbs : Rat) := by rw [Rat.le_iff]; simp
      have hge := Rat.mul_le_mul_of_nonneg_left %s hna
      grind
    have hinv : (0 : Rat) < (%s.den : Rat)⁻¹ := Rat.inv_pos.mpr %s
    have hnz : (%s.den : Rat) ≠ 0 := by grind
    constructor
    · have hl := Rat.mul_le_mul_of_nonneg_right %s.1 (by grind : (0 : Rat) ≤ (%s.den : Rat)⁻¹)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one, Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one] at hl
      exact hl
    · have hr := Rat.mul_le_mul_of_nonneg_right %s.2 (by grind : (0 : Rat) ≤ (%s.den : Rat)⁻¹)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one, Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one] at hr
      exact hr
`, absNatFn, q, q, q, q, q, q,
			hd, q, q,
			hdPos, q,
			hm, mulDenFn, q,
			h1, q, q, q, q,
			h2, q, q, q, q, q, q, q, q,
			q, hd,
			q, hdPos, q,
			h2, q, h2, q)
	}

	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", cName, cExpr)
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", aName, aExpr)
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", bName, bExpr)

	if _, ok := aPoly.constVal(); ok {
		fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by dsimp only [%s]; grind\n", hAPos, aName, aName)
	} else {
		fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n    dsimp only [%s]\n    %s\n", hAPos, aName, aName, anEmitPosPolyTactic(aPoly))
	}

	fmt.Fprintf(&sb, `  have %s : (1 : Rat) ≤ (%s.num : Rat) := by
    have hlt := (Rat.lt_iff 0 %s).mp %s; simp at hlt
    rw [Rat.le_iff]; simp; omega
  have %s : (1 : Rat) ≤ (%s.num : Rat) := by
    have hlt := (Rat.lt_iff 0 %s).mp %s; simp at hlt
    rw [Rat.le_iff]; simp; omega
  have %s := %s %s
  have %s := %s %s
`, hEpsNum, epsVar, epsVar, epsPosHyp,
		hANum, aName, aName, hAPos,
		hCBnd, absNatFn, cName,
		hBBnd, absNatFn, bName)

	// Witness N:
	// Choose N := (anB.num.natAbs + 1 + (anC.num.natAbs + 1) * ε.den) * anA.den + 1
	// Then:
	//   A * N = A * anA.den * (Babs + 1 + (Cabs + 1) * ε.den) + A
	//         = A.num * (Babs + 1 + (Cabs + 1) * ε.den) + A
	//         ≥ 1 * (Babs + 1 + (Cabs + 1) * ε.den) + A
	//   So A * n + B ≥ A * N + B ≥ (Babs + B) + 1 + (Cabs + 1) * ε.den > (Cabs + 1) * ε.den > 0!
	//   And ε * (A * n + B) > ε * ((Cabs + 1) * ε.den) = (Cabs + 1) * (ε * ε.den) = (Cabs + 1) * ε.num ≥ Cabs + 1 > |C|!
	// Dividing by (A * n + B) > 0 gives -ε < C / (A * n + B) < ε!!
	hn := anFreshName(used, "hn")
	kNat := anFreshName(used, "anK")
	nNat := anFreshName(used, "anN")
	hNGe := anFreshName(used, "hN_ge")
	hAnGe := anFreshName(used, "hAn_ge")
	hDenPos := anFreshName(used, "hden_pos")
	hMulLt := anFreshName(used, "hmul_lt")
	hEq := anFreshName(used, "heq")
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")

	fmt.Fprintf(&sb, "  let %s : Nat := %s.num.natAbs + 1 + (%s.num.natAbs + 1) * %s.den\n", kNat, bName, cName, epsVar)
	fmt.Fprintf(&sb, "  let %s : Nat := %s * %s.den + 1\n", nNat, kNat, aName)
	fmt.Fprintf(&sb, "  refine ⟨%s, fun %s %s => ?_⟩\n", nNat, idxVar, hn)
	fmt.Fprintf(&sb, "  have %s : (%s : Rat) ≤ (%s : Rat) := by rw [Rat.le_iff]; simp; omega\n", hNGe, nNat, idxVar)
	fmt.Fprintf(&sb, "  have %s : %s * (%s : Rat) ≤ %s * (%s : Rat) := Rat.mul_le_mul_of_nonneg_left %s (by grind)\n",
		hAnGe, aName, nNat, aName, idxVar, hNGe)
	fmt.Fprintf(&sb, `  have hA_mul : %s * (%s.den : Rat) = (%s.num : Rat) := %s %s
  have hE_mul : %s * (%s.den : Rat) = (%s.num : Rat) := %s %s
  have hK_nonneg : (0 : Rat) ≤ (%s : Rat) := by rw [Rat.le_iff]; simp
  have hAK : (%s : Rat) ≤ (%s.num : Rat) * (%s : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right %s hK_nonneg; grind
  have hAN_ge : (%s : Rat) < %s * (%s : Rat) := by
    have hcast : (%s : Rat) = (%s : Rat) * (%s.den : Rat) + 1 := by
      dsimp only [%s]; apply Rat.ext <;> simp
    rw [hcast]
    have hmul_eq : %s * ((%s : Rat) * (%s.den : Rat) + 1) = (%s.num : Rat) * (%s : Rat) + %s := by
      have : %s * ((%s : Rat) * (%s.den : Rat)) = (%s * (%s.den : Rat)) * (%s : Rat) := by grind
      rw [Rat.mul_add, Rat.mul_one, this, hA_mul]
    grind
  have hcastK : (%s : Rat) = (%s.num.natAbs : Rat) + 1 + ((%s.num.natAbs : Rat) + 1) * (%s.den : Rat) := by
    dsimp only [%s]; apply Rat.ext <;> simp
  have %s : ((%s.num.natAbs : Rat) + 1) * (%s.den : Rat) < %s * (%s : Rat) + %s := by grind
  have hCabs_nn : (0 : Rat) ≤ (%s.num.natAbs : Rat) := by rw [Rat.le_iff]; simp
  have hEden_nn : (0 : Rat) ≤ (%s.den : Rat) := by rw [Rat.le_iff]; simp
  have %s_pos : (0 : Rat) < %s * (%s : Rat) + %s := by
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (%s.num.natAbs : Rat) + 1) hEden_nn
    grind
  have %s : (%s.num.natAbs : Rat) + 1 < %s * (%s * (%s : Rat) + %s) := by
    have h1 := Rat.mul_lt_mul_of_pos_left %s %s
    have h2 : %s * (((%s.num.natAbs : Rat) + 1) * (%s.den : Rat)) = ((%s.num.natAbs : Rat) + 1) * (%s.num : Rat) := by
      have : %s * (((%s.num.natAbs : Rat) + 1) * (%s.den : Rat)) = ((%s.num.natAbs : Rat) + 1) * (%s * (%s.den : Rat)) := by grind
      rw [this, hE_mul]
    have h3 : (%s.num.natAbs : Rat) + 1 ≤ ((%s.num.natAbs : Rat) + 1) * (%s.num : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left %s (by grind : (0 : Rat) ≤ (%s.num.natAbs : Rat) + 1); grind
    grind
  have %s : %s = %s / (%s * (%s : Rat) + %s) := by
    first
    | rfl
    | (
      have hnz_den : %s * (%s : Rat) + %s ≠ 0 := by grind
      have hinv_den : (%s * (%s : Rat) + %s) * (%s * (%s : Rat) + %s)⁻¹ = 1 := Rat.mul_inv_cancel _ hnz_den
      dsimp only [%s, %s, %s] at hnz_den hinv_den ⊢
%s      simp only [Rat.div_def] <;> grind
    )
  have %s : -(%s) < %s := by
    rw [%s, Rat.lt_div_iff %s_pos]
    grind
  have %s : %s < %s := by
    rw [%s, Rat.div_lt_iff %s_pos]
    grind
`,
		aName, aName, aName, mulDenFn, aName,
		epsVar, epsVar, epsVar, mulDenFn, epsVar,
		kNat,
		kNat, aName, kNat, hANum,
		kNat, aName, nNat,
		nNat, kNat, aName, nNat,
		aName, kNat, aName, aName, kNat, aName,
		aName, kNat, aName, aName, aName, kNat,
		kNat, bName, cName, epsVar, kNat,
		hDenPos, cName, epsVar, aName, idxVar, bName,
		cName, epsVar,
		hDenPos, aName, idxVar, bName, cName,
		hMulLt, cName, epsVar, aName, idxVar, bName,
		hDenPos, epsPosHyp,
		epsVar, cName, epsVar, cName, epsVar,
		epsVar, cName, epsVar, cName, epsVar, epsVar,
		cName, cName, epsVar, hEpsNum, cName,
		hEq, db.expr, cName, aName, idxVar, bName,
		aName, idxVar, bName,
		aName, idxVar, bName, aName, idxVar, bName,
		cName, aName, bName,
		anEmitRawDenomInvHints(db.expr, idxVar),
		hLo, epsVar, db.expr, hEq, hDenPos,
		hHi, db.expr, epsVar, hEq, hDenPos)

	proof := sb.String()
	// Also handle non-strict `≤` in db if needed
	if !db.strict {
		hLoLe := anFreshName(used, "h_lole")
		hHiLe := anFreshName(used, "h_hile")
		proof += fmt.Sprintf("  have %s : -(%s) ≤ %s := by grind\n", hLoLe, epsVar, db.expr)
		proof += fmt.Sprintf("  have %s : %s ≤ %s := by grind\n", hHiLe, db.expr, epsVar)
		proof += fmt.Sprintf("  %s\n", anEmitDistGoal(db, hLoLe, hHiLe))
	} else {
		proof += fmt.Sprintf("  %s\n", anEmitDistGoal(db, hLo, hHi))
	}
	return proof, true
}

func anEmitPosPolyTactic(p *anPoly) string {
	// Handles positive products/sums of positive variables.
	if len(p.terms) == 1 {
		for k := range p.terms {
			m := anParseMonomKey(k)
			var vars []string
			for v, e := range m {
				for i := 0; i < e; i++ {
					vars = append(vars, v)
				}
			}
			if len(vars) == 1 {
				return "grind"
			}
			if len(vars) == 2 {
				return fmt.Sprintf("have := Rat.mul_pos (by grind : (0 : Rat) < %s) (by grind : (0 : Rat) < %s); grind", vars[0], vars[1])
			}
		}
	}
	return "grind"
}

func anEmitRawDenomInvHints(exprStr, idxVar string) string {
	e, err := anParseExpr(exprStr)
	if err != nil {
		return ""
	}
	var denoms []string
	seen := map[string]bool{}
	var walk func(n *anExpr)
	walk = func(n *anExpr) {
		if n == nil {
			return
		}
		if n.kind == anEKBin && n.name == "/" {
			dStr := anExprToLeanRat(n.rhs, idxVar)
			if dStr != "" && !seen[dStr] {
				seen[dStr] = true
				denoms = append(denoms, dStr)
			}
		}
		walk(n.lhs)
		walk(n.rhs)
		for _, a := range n.args {
			walk(a)
		}
	}
	walk(e)
	var sb strings.Builder
	for i, d := range denoms {
		fmt.Fprintf(&sb, "      have hdnz_%d : (%s : Rat) ≠ 0 := by intro h0; apply hnz_den; grind\n", i, d)
		fmt.Fprintf(&sb, "      have hdinv_%d : (%s : Rat) * (%s : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hdnz_%d\n", i, d, d, i)
	}
	return sb.String()
}

func anExprToLeanRat(e *anExpr, idxVar string) string {
	if e == nil {
		return ""
	}
	switch e.kind {
	case anEKNum:
		return "(" + e.num.String() + " : Rat)"
	case anEKVar:
		if e.name == idxVar {
			return "(" + e.name + " : Rat)"
		}
		return e.name
	case anEKCast:
		return "(" + anExprToLeanRat(e.lhs, idxVar) + " : Rat)"
	case anEKUnary:
		return "(" + e.name + anExprToLeanRat(e.lhs, idxVar) + ")"
	case anEKBin:
		return "(" + anExprToLeanRat(e.lhs, idxVar) + " " + e.name + " " + anExprToLeanRat(e.rhs, idxVar) + ")"
	}
	return ""
}

func anEmitQuadDenLimitProof(
	used map[string]bool,
	introPrefix, epsVar, epsPosHyp, idxVar string,
	db anDistBound,
	numPoly, a2Poly, a1Poly, a0Poly *anPoly,
) (string, bool) {
	// Since a2 > 0, a1 ≥ 0, a0 ≥ 0, for n ≥ 1:
	// a2*n^2 + a1*n + a0 ≥ a2*n (because n^2 ≥ n and a1*n + a0 ≥ 0).
	// So choosing N := ((Cabs + 1) * ε.den) * a2.den + 1 guarantees:
	//   a2 * n^2 + a1 * n + a0 ≥ a2 * n > (Cabs + 1) * ε.den > 0
	// and therefore |C / (a2*n^2 + a1*n + a0)| < ε!
	mulDenFn, mulDenCode := anEmitRatMulDenHelper(used)
	var sb strings.Builder
	sb.WriteString(introPrefix)
	sb.WriteString(mulDenCode)

	cName := anFreshName(used, "anC")
	a2Name := anFreshName(used, "anA2")
	a1Name := anFreshName(used, "anA1")
	a0Name := anFreshName(used, "anA0")
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", cName, numPoly.toLean())
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", a2Name, a2Poly.toLean())
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", a1Name, a1Poly.toLean())
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", a0Name, a0Poly.toLean())

	hA2Pos := anFreshName(used, "hA2_pos")
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by dsimp only [%s]; %s\n", hA2Pos, a2Name, a2Name, anEmitPosPolyTactic(a2Poly))

	hEpsNum := anFreshName(used, "h_enum")
	hA2Num := anFreshName(used, "h_a2num")
	hCBnd := anFreshName(used, "h_cbnd")
	hn := anFreshName(used, "hn")
	kNat := anFreshName(used, "anK")
	nNat := anFreshName(used, "anN")

	fmt.Fprintf(&sb, `  have %s : (1 : Rat) ≤ (%s.num : Rat) := by
    have hlt := (Rat.lt_iff 0 %s).mp %s; simp at hlt
    rw [Rat.le_iff]; simp; omega
  have %s : (1 : Rat) ≤ (%s.num : Rat) := by
    have hlt := (Rat.lt_iff 0 %s).mp %s; simp at hlt
    rw [Rat.le_iff]; simp; omega
  have %s : -(%s.num.natAbs : Rat) ≤ %s ∧ %s ≤ (%s.num.natAbs : Rat) := by
    have hd : (1 : Rat) ≤ (%s.den : Rat) := by have := %s.den_pos; rw [Rat.le_iff]; simp; omega
    have hdp : (0 : Rat) < (%s.den : Rat) := by grind
    have hm := %s %s
    have h1 : -(%s.num.natAbs : Rat) ≤ (%s.num : Rat) ∧ (%s.num : Rat) ≤ (%s.num.natAbs : Rat) := by
      constructor <;> (rw [Rat.le_iff]; simp; omega)
    have hna : (0 : Rat) ≤ (%s.num.natAbs : Rat) := by rw [Rat.le_iff]; simp
    have hge := Rat.mul_le_mul_of_nonneg_left hd hna
    have h2 : -(%s.num.natAbs : Rat) * (%s.den : Rat) ≤ %s * (%s.den : Rat) ∧ %s * (%s.den : Rat) ≤ (%s.num.natAbs : Rat) * (%s.den : Rat) := by grind
    have hinv : (0 : Rat) < (%s.den : Rat)⁻¹ := Rat.inv_pos.mpr hdp
    have hnz : (%s.den : Rat) ≠ 0 := by grind
    constructor
    · have hl := Rat.mul_le_mul_of_nonneg_right h2.1 (by grind : (0 : Rat) ≤ (%s.den : Rat)⁻¹)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one, Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one] at hl; exact hl
    · have hr := Rat.mul_le_mul_of_nonneg_right h2.2 (by grind : (0 : Rat) ≤ (%s.den : Rat)⁻¹)
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one, Rat.mul_assoc, Rat.mul_inv_cancel _ hnz, Rat.mul_one] at hr; exact hr
  let %s : Nat := (%s.num.natAbs + 1) * %s.den
  let %s : Nat := %s * %s.den + 1
  refine ⟨%s, fun %s %s => ?_⟩
  have hN_le : (%s : Rat) ≤ (%s : Rat) := by rw [Rat.le_iff]; simp; omega
  have h1_le_n : (1 : Rat) ≤ (%s : Rat) := by rw [Rat.le_iff]; simp; omega
  have hn_le_n2 : (%s : Rat) ≤ (%s : Rat) ^ 2 := by
    have := Rat.mul_le_mul_of_nonneg_left h1_le_n (by grind : (0 : Rat) ≤ (%s : Rat)); grind
  have hA2_mul : %s * (%s.den : Rat) = (%s.num : Rat) := %s %s
  have hE_mul : %s * (%s.den : Rat) = (%s.num : Rat) := %s %s
  have hK_nn : (0 : Rat) ≤ (%s : Rat) := by rw [Rat.le_iff]; simp
  have hAK : (%s : Rat) ≤ (%s.num : Rat) * (%s : Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right %s hK_nn; grind
  have hAN_gt : (%s : Rat) < %s * (%s : Rat) := by
    have hcast : (%s : Rat) = (%s : Rat) * (%s.den : Rat) + 1 := by
      dsimp only [%s]; apply Rat.ext <;> simp
    rw [hcast]
    have hmeq : %s * ((%s : Rat) * (%s.den : Rat) + 1) = (%s.num : Rat) * (%s : Rat) + %s := by
      have : %s * ((%s : Rat) * (%s.den : Rat)) = (%s * (%s.den : Rat)) * (%s : Rat) := by grind
      rw [Rat.mul_add, Rat.mul_one, this, hA2_mul]
    grind
  have hA2n_le : %s * (%s : Rat) ≤ %s * (%s : Rat) ^ 2 := Rat.mul_le_mul_of_nonneg_left hn_le_n2 (by grind)
  have hA2N_le : %s * (%s : Rat) ≤ %s * (%s : Rat) := Rat.mul_le_mul_of_nonneg_left hN_le (by grind)
  have ha1n_nn : (0 : Rat) ≤ %s * (%s : Rat) := Rat.mul_nonneg (by dsimp only [%s]; grind) (by grind)
  have ha0_nn : (0 : Rat) ≤ %s := by dsimp only [%s]; grind
  have hcastK : (%s : Rat) = ((%s.num.natAbs : Rat) + 1) * (%s.den : Rat) := by
    dsimp only [%s]; apply Rat.ext <;> simp
  have hden_gt : ((%s.num.natAbs : Rat) + 1) * (%s.den : Rat) < %s * (%s : Rat) ^ 2 + %s * (%s : Rat) + %s := by grind
  have hCabs_nn : (0 : Rat) ≤ (%s.num.natAbs : Rat) := by rw [Rat.le_iff]; simp
  have hEden_nn : (0 : Rat) ≤ (%s.den : Rat) := by rw [Rat.le_iff]; simp
  have hden_pos : (0 : Rat) < %s * (%s : Rat) ^ 2 + %s * (%s : Rat) + %s := by
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (%s.num.natAbs : Rat) + 1) hEden_nn
    grind
  have hmul_lt : (%s.num.natAbs : Rat) + 1 < %s * (%s * (%s : Rat) ^ 2 + %s * (%s : Rat) + %s) := by
    have h1 := Rat.mul_lt_mul_of_pos_left hden_gt %s
    have h2 : %s * (((%s.num.natAbs : Rat) + 1) * (%s.den : Rat)) = ((%s.num.natAbs : Rat) + 1) * (%s.num : Rat) := by
      have : %s * (((%s.num.natAbs : Rat) + 1) * (%s.den : Rat)) = ((%s.num.natAbs : Rat) + 1) * (%s * (%s.den : Rat)) := by grind
      rw [this, hE_mul]
    have h3 : (%s.num.natAbs : Rat) + 1 ≤ ((%s.num.natAbs : Rat) + 1) * (%s.num : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_left %s (by grind : (0 : Rat) ≤ (%s.num.natAbs : Rat) + 1); grind
    grind
  have heq : %s = %s / (%s * (%s : Rat) ^ 2 + %s * (%s : Rat) + %s) := by
    dsimp only [%s, %s, %s, %s]
    simp only [Rat.div_def]
    grind
  have h_lo : -(%s) < %s := by rw [heq, Rat.lt_div_iff hden_pos]; grind
  have h_hi : %s < %s := by rw [heq, Rat.div_lt_iff hden_pos]; grind
`,
		hEpsNum, epsVar, epsVar, epsPosHyp,
		hA2Num, a2Name, a2Name, hA2Pos,
		hCBnd, cName, cName, cName, cName, cName, cName, cName, mulDenFn, cName,
		cName, cName, cName, cName, cName,
		cName, cName, cName, cName, cName, cName, cName, cName,
		cName, cName, cName, cName,
		kNat, cName, epsVar,
		nNat, kNat, a2Name,
		nNat, idxVar, hn,
		nNat, idxVar, idxVar, idxVar, idxVar, idxVar,
		a2Name, a2Name, a2Name, mulDenFn, a2Name,
		epsVar, epsVar, epsVar, mulDenFn, epsVar,
		kNat,
		kNat, a2Name, kNat, hA2Num,
		kNat, a2Name, nNat,
		nNat, kNat, a2Name, nNat,
		a2Name, kNat, a2Name, a2Name, kNat, a2Name,
		a2Name, kNat, a2Name, a2Name, a2Name, kNat,
		a2Name, idxVar, a2Name, idxVar,
		a2Name, nNat, a2Name, idxVar,
		a1Name, idxVar, a1Name,
		a0Name, a0Name,
		kNat, cName, epsVar, kNat,
		cName, epsVar, a2Name, idxVar, a1Name, idxVar, a0Name,
		cName, epsVar,
		a2Name, idxVar, a1Name, idxVar, a0Name, cName,
		cName, epsVar, a2Name, idxVar, a1Name, idxVar, a0Name, epsPosHyp,
		epsVar, cName, epsVar, cName, epsVar,
		epsVar, cName, epsVar, cName, epsVar, epsVar,
		cName, cName, epsVar, hEpsNum, cName,
		db.expr, cName, a2Name, idxVar, a1Name, idxVar, a0Name,
		cName, a2Name, a1Name, a0Name,
		epsVar, db.expr, db.expr, epsVar)

	if !db.strict {
		hLoLe := anFreshName(used, "h_lole")
		hHiLe := anFreshName(used, "h_hile")
		fmt.Fprintf(&sb, "  have %s : -(%s) ≤ %s := by grind\n", hLoLe, epsVar, db.expr)
		fmt.Fprintf(&sb, "  have %s : %s ≤ %s := by grind\n", hHiLe, db.expr, epsVar)
		fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(db, hLoLe, hHiLe))
	} else {
		fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(db, "h_lo", "h_hi"))
	}
	return sb.String(), true
}

// anTryAbstractLimitLaws handles:
//  1. Limit uniqueness (`L1 = L2`)
//  2. Sum / Difference / Scalar-multiple / Linear-combination limit laws
//  3. Squeeze Theorem
//  4. Convergent ⇒ Cauchy
func anTryAbstractLimitLaws(
	used map[string]bool,
	introPrefix string,
	varTypes map[string]string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	// Parse all limit hypotheses from `facts`.
	var limHyps []anParsedLimHyp
	for _, f := range facts {
		if ls, ok := anParseLimitSpec(f.expr, absFns); ok {
			fnT, limT, ok2 := anSplitSeqMinusLim(ls.expr, ls.idxVar)
			if ok2 {
				limHyps = append(limHyps, anParsedLimHyp{
					spec:    ls,
					hypName: f.hypName,
					fnTerm:  fnT,
					limExpr: limT,
				})
			}
		}
	}
	if len(limHyps) == 0 {
		return "", false
	}

	// ---- Case 1: Limit Uniqueness (`L1 = L2`) ----
	if c, ok := anParseCmp(conc); ok && c.op == "=" {
		lhs := anStripOuterParens(c.lhs)
		rhs := anStripOuterParens(c.rhs)
		// Find two limit hyps for the same sequence (up to alpha-renaming idxVar) with limits lhs and rhs.
		for i := 0; i < len(limHyps); i++ {
			for j := i + 1; j < len(limHyps); j++ {
				h1, h2 := limHyps[i], limHyps[j]
				if !anSameSeqTerm(h1.fnTerm, h1.spec.idxVar, h2.fnTerm, h2.spec.idxVar) {
					continue
				}
				if (h1.limExpr == lhs && h2.limExpr == rhs) || (h1.limExpr == rhs && h2.limExpr == lhs) {
					if h1.limExpr == rhs {
						h1, h2 = h2, h1
					}
					if !h1.spec.strict && !h2.spec.strict {
						// Even for ≤, ε = (L2 - L1) / 3 works!
					}
					return anEmitLimitUniquenessProof(used, introPrefix, lhs, rhs, h1.hypName, h1.spec, h2.hypName, h2.spec), true
				}
			}
		}
	}

	// ---- Case 2: Convergent ⇒ Cauchy ----
	// conc is `∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → |f m - f n| < ε`
	// OR eps was already peeled into top-level binders/facts!
	if proof, ok := anTryCauchyProof(used, introPrefix, facts, conc, limHyps[0].hypName, limHyps[0].spec, limHyps[0].fnTerm, absFns); ok {
		return proof, true
	}

	// Check if goal is itself a limit (either with `∀ ε > 0` inside `conc` or already peeled into `facts`).
	goalConc := conc
	goalEpsVar := ""
	goalEpsPosHyp := ""
	goalHasOuterEps := false

	if ls, ok := anParseLimitSpec(conc, absFns); ok {
		goalHasOuterEps = true
		goalEpsVar = ls.epsVar
		_ = goalEpsVar
	} else {
		// Check if `conc` is `∃ N : Nat, ∀ n : Nat, N ≤ n → |expr| < ε` with `0 < ε` in facts.
		if _, _, _, okEx := anPeelOneExists(conc); okEx {
			for _, f := range facts {
				if fc, ok := anParseCmp(f.expr); ok {
					fl, fr, st, ok := anNormCmpLtLe(fc)
					if ok && st && strings.TrimSpace(fl) == "0" {
						cand := anStripOuterParens(fr)
						if varTypes[cand] == "Rat" || varTypes[cand] == "" {
							// Check if conc mentions cand
							if strings.Contains(conc, cand) {
								goalEpsVar = cand
								goalEpsPosHyp = f.hypName
								break
							}
						}
					}
				}
			}
		}
	}

	var goalSpec anLimitSpec
	if goalHasOuterEps {
		var ok bool
		goalSpec, ok = anParseLimitSpec(goalConc, absFns)
		if !ok {
			return "", false
		}
	} else if goalEpsVar != "" {
		// Reconstruct synthetic `∀ eps : Rat, 0 < eps → conc` for parsing
		synth := fmt.Sprintf("∀ %s : Rat, 0 < %s → %s", goalEpsVar, goalEpsVar, conc)
		var ok bool
		goalSpec, ok = anParseLimitSpec(synth, absFns)
		if !ok {
			return "", false
		}
	} else {
		return "", false
	}

	// ---- Case 3: Squeeze Theorem ----
	// Goal is `lim g = L`, we have `lim f = L` and `lim h = L` in `limHyps`,
	// and order facts `f n ≤ g n` and `g n ≤ h n` in `facts`.
	if len(limHyps) >= 2 {
		gTerm, gLim, ok := anSplitSeqMinusLim(goalSpec.expr, goalSpec.idxVar)
		if ok {
			var sameLimHyps []anParsedLimHyp
			for _, lh := range limHyps {
				if lh.limExpr == gLim {
					sameLimHyps = append(sameLimHyps, lh)
				}
			}
			if len(sameLimHyps) >= 2 {
				if proof, ok := anTrySqueezeProof(used, introPrefix, goalHasOuterEps, goalEpsPosHyp, facts, goalSpec, gTerm, sameLimHyps[0].hypName, sameLimHyps[0].spec, sameLimHyps[0].fnTerm, sameLimHyps[1].hypName, sameLimHyps[1].spec, sameLimHyps[1].fnTerm); ok {
					return proof, true
				}
			}
		}
	}

	// ---- Case 4: Linear Combination / Sum / Difference / Scalar Multiple Limit Law ----
	// Express `goalSpec.expr` as `Σ c_i * (limHyps[i].spec.expr)` (exact algebraic check!).
	if proof, ok := anTryLinearComboLimitLaw(used, introPrefix, goalHasOuterEps, goalEpsPosHyp, goalSpec, limHyps); ok {
		return proof, true
	}

	return "", false
}

// anSplitSeqMinusLim splits `f n - L` into (`f n`, `L`), or returns (`expr`, `0`) if no top-level `-`.
func anSplitSeqMinusLim(expr, idxVar string) (string, string, bool) {
	e := anStripOuterParens(expr)
	// Find top-level `-` where RHS does not contain idxVar as a standalone identifier.
	depth := 0
	for i := len(e); i > 0; {
		r, sz := utf8.DecodeLastRuneInString(e[:i])
		i -= sz
		switch r {
		case ')', ']', '}', '⟩':
			depth++
		case '(', '[', '{', '⟨':
			if depth > 0 {
				depth--
			}
		case '-':
			if depth == 0 && i > 0 {
				lhs := strings.TrimSpace(e[:i])
				rhs := strings.TrimSpace(e[i+sz:])
				if lhs != "" && rhs != "" && !anContainsIdent(rhs, idxVar) {
					return anStripOuterParens(lhs), anStripOuterParens(rhs), true
				}
			}
		}
	}
	return e, "0", true
}

func anContainsIdent(s, ident string) bool {
	i := 0
	for i < len(s) {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += sz
			for i < len(s) {
				r2, sz2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += sz2
				} else {
					break
				}
			}
			if s[start:i] == ident {
				return true
			}
		} else {
			i += sz
		}
	}
	return false
}

func anReplaceIdent(s, from, to string) string {
	var b strings.Builder
	i := 0
	for i < len(s) {
		r, sz := utf8.DecodeRuneInString(s[i:])
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += sz
			for i < len(s) {
				r2, sz2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += sz2
				} else {
					break
				}
			}
			word := s[start:i]
			if word == from {
				b.WriteString(to)
			} else {
				b.WriteString(word)
			}
		} else {
			b.WriteString(s[i : i+sz])
			i += sz
		}
	}
	return b.String()
}

func anSameSeqTerm(t1, idx1, t2, idx2 string) bool {
	return strings.Join(strings.Fields(anReplaceIdent(t1, idx1, "_AN_IDX_")), " ") ==
		strings.Join(strings.Fields(anReplaceIdent(t2, idx2, "_AN_IDX_")), " ")
}

func anEmitLimitUniquenessProof(
	used map[string]bool,
	introPrefix, lhs, rhs, h1Name string,
	s1 anLimitSpec,
	h2Name string,
	s2 anLimitSpec,
) string {
	hlt := anFreshName(used, "hlt")
	hgt := anFreshName(used, "hgt")
	n1 := anFreshName(used, "N1")
	n2 := anFreshName(used, "N2")
	hn1 := anFreshName(used, "hN1")
	hn2 := anFreshName(used, "hN2")
	ha := anFreshName(used, "ha")
	hb := anFreshName(used, "hb")

	// Use ε = (rhs - lhs) / 3 so it works for BOTH strict `<` and non-strict `≤`!
	var sb strings.Builder
	sb.WriteString(introPrefix)
	fmt.Fprintf(&sb, "  by_cases %s : %s < %s\n", hlt, lhs, rhs)
	fmt.Fprintf(&sb, "  · obtain ⟨%s, %s⟩ := %s ((%s - %s) / 3) (by grind)\n", n1, hn1, h1Name, rhs, lhs)
	fmt.Fprintf(&sb, "    obtain ⟨%s, %s⟩ := %s ((%s - %s) / 3) (by grind)\n", n2, hn2, h2Name, rhs, lhs)
	fmt.Fprintf(&sb, "    have %s := %s (max %s %s) (Nat.le_max_left %s %s)\n", ha, hn1, n1, n2, n1, n2)
	fmt.Fprintf(&sb, "    have %s := %s (max %s %s) (Nat.le_max_right %s %s)\n", hb, hn2, n1, n2, n1, n2)
	if u1 := anEmitUnpackDistHyp(used, ha, anSubstDistBound(s1.dist, s1.epsVar, fmt.Sprintf("((%s - %s) / 3)", rhs, lhs), s1.idxVar, fmt.Sprintf("(max %s %s)", n1, n2))); u1 != "" {
		sb.WriteString("  " + strings.ReplaceAll(strings.TrimSuffix(u1, "\n"), "\n", "\n  ") + "\n")
	}
	if u2 := anEmitUnpackDistHyp(used, hb, anSubstDistBound(s2.dist, s2.epsVar, fmt.Sprintf("((%s - %s) / 3)", rhs, lhs), s2.idxVar, fmt.Sprintf("(max %s %s)", n1, n2))); u2 != "" {
		sb.WriteString("  " + strings.ReplaceAll(strings.TrimSuffix(u2, "\n"), "\n", "\n  ") + "\n")
	}
	sb.WriteString("    grind\n")
	fmt.Fprintf(&sb, "  · by_cases %s : %s < %s\n", hgt, rhs, lhs)
	fmt.Fprintf(&sb, "    · obtain ⟨%s, %s⟩ := %s ((%s - %s) / 3) (by grind)\n", n1, hn1, h1Name, lhs, rhs)
	fmt.Fprintf(&sb, "      obtain ⟨%s, %s⟩ := %s ((%s - %s) / 3) (by grind)\n", n2, hn2, h2Name, lhs, rhs)
	fmt.Fprintf(&sb, "      have %s := %s (max %s %s) (Nat.le_max_left %s %s)\n", ha, hn1, n1, n2, n1, n2)
	fmt.Fprintf(&sb, "      have %s := %s (max %s %s) (Nat.le_max_right %s %s)\n", hb, hn2, n1, n2, n1, n2)
	if u1 := anEmitUnpackDistHyp(used, ha, anSubstDistBound(s1.dist, s1.epsVar, fmt.Sprintf("((%s - %s) / 3)", lhs, rhs), s1.idxVar, fmt.Sprintf("(max %s %s)", n1, n2))); u1 != "" {
		sb.WriteString("    " + strings.ReplaceAll(strings.TrimSuffix(u1, "\n"), "\n", "\n    ") + "\n")
	}
	if u2 := anEmitUnpackDistHyp(used, hb, anSubstDistBound(s2.dist, s2.epsVar, fmt.Sprintf("((%s - %s) / 3)", lhs, rhs), s2.idxVar, fmt.Sprintf("(max %s %s)", n1, n2))); u2 != "" {
		sb.WriteString("    " + strings.ReplaceAll(strings.TrimSuffix(u2, "\n"), "\n", "\n    ") + "\n")
	}
	sb.WriteString("      grind\n")
	sb.WriteString("    · grind\n")
	return sb.String()
}

func anSubstDistBound(db anDistBound, epsVar, epsVal, idxVar, idxVal string) anDistBound {
	out := db
	out.expr = anReplaceIdent(db.expr, idxVar, idxVal)
	out.bound = anReplaceIdent(db.bound, epsVar, epsVal)
	return out
}

func anTryCauchyProof(
	used map[string]bool,
	introPrefix string,
	facts []anFact,
	conc string,
	limHypName string,
	limSpec anLimitSpec,
	limFnTerm string,
	absFns map[string]bool,
) (string, bool) {
	// Parse conc as `(∀ ε : Rat, 0 < ε →)? ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → |f m - f n| < ε`
	cur := anStripOuterParens(conc)
	hasOuterEps := false
	epsVar := ""
	epsPosHyp := ""

	bs, hyps, rest := anPeelPrefix(cur)
	if len(bs) == 1 && len(bs[0].names) == 1 && len(hyps) == 1 && anIsPosHyp(hyps[0], bs[0].names[0]) {
		hasOuterEps = true
		epsVar = bs[0].names[0]
		cur = rest
	}

	nVar, nTyp, exBody, ok := anPeelOneExists(cur)
	if !ok || (nTyp != "Nat" && nTyp != "") {
		return "", false
	}
	mbs, mhyps, mconc := anPeelPrefix(exBody)
	var idxVars []string
	for _, b := range mbs {
		idxVars = append(idxVars, b.names...)
	}
	if len(idxVars) != 2 {
		return "", false
	}
	mVar, nIdxVar := idxVars[0], idxVars[1]
	// Check hypotheses are `N ≤ m` and `N ≤ n` (either two arrows or a conjunction).
	var flatMHyps []string
	for _, mh := range mhyps {
		flatMHyps = append(flatMHyps, anSplitTopAnd(mh)...)
	}
	if len(flatMHyps) != 2 {
		return "", false
	}
	isConjHyp := len(mhyps) == 1
	db, ok := anExtractDistBound(mconc, absFns)
	if !ok {
		return "", false
	}
	if !hasOuterEps {
		epsVar = anStripOuterParens(db.bound)
		for _, f := range facts {
			if anIsPosHyp(f.expr, epsVar) {
				epsPosHyp = f.hypName
				break
			}
		}
		if epsPosHyp == "" {
			return "", false
		}
	} else if anStripOuterParens(db.bound) != epsVar {
		return "", false
	}

	// Verify `db.expr` is `f m - f n` (or `f n - f m`) matching `limFnTerm`!
	fm := anReplaceIdent(limFnTerm, limSpec.idxVar, mVar)
	fn := anReplaceIdent(limFnTerm, limSpec.idxVar, nIdxVar)
	normExpr := strings.Join(strings.Fields(db.expr), " ")
	want1 := strings.Join(strings.Fields(fm+" - "+fn), " ")
	want2 := strings.Join(strings.Fields(fn+" - "+fm), " ")
	if normExpr != want1 && normExpr != want2 {
		return "", false
	}

	var sb strings.Builder
	sb.WriteString(introPrefix)
	if hasOuterEps {
		he := anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", epsVar, he)
		epsPosHyp = he
	}
	_ = epsPosHyp
	nw := anFreshName(used, "N_w")
	hnw := anFreshName(used, "hN_w")
	hm := anFreshName(used, "hm")
	hn := anFreshName(used, "hn")
	ha := anFreshName(used, "ha")
	hb := anFreshName(used, "hb")
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")

	fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ := %s (%s / 2) (by grind)\n", nw, hnw, limHypName, epsVar)
	if isConjHyp {
		fmt.Fprintf(&sb, "  refine ⟨%s, fun %s %s ⟨%s, %s⟩ => ?_⟩\n", nw, mVar, nIdxVar, hm, hn)
	} else {
		fmt.Fprintf(&sb, "  refine ⟨%s, fun %s %s %s %s => ?_⟩\n", nw, mVar, nIdxVar, hm, hn)
	}
	fmt.Fprintf(&sb, "  have %s := %s %s %s\n", ha, hnw, mVar, hm)
	fmt.Fprintf(&sb, "  have %s := %s %s %s\n", hb, hnw, nIdxVar, hn)
	if u1 := anEmitUnpackDistHyp(used, ha, anSubstDistBound(limSpec.dist, limSpec.epsVar, fmt.Sprintf("(%s / 2)", epsVar), limSpec.idxVar, mVar)); u1 != "" {
		sb.WriteString(u1)
	}
	if u2 := anEmitUnpackDistHyp(used, hb, anSubstDistBound(limSpec.dist, limSpec.epsVar, fmt.Sprintf("(%s / 2)", epsVar), limSpec.idxVar, nIdxVar)); u2 != "" {
		sb.WriteString(u2)
	}
	op := "<"
	if !db.strict {
		op = "≤"
	}
	fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by grind\n", hLo, epsVar, op, db.expr)
	fmt.Fprintf(&sb, "  have %s : %s %s %s := by grind\n", hHi, db.expr, op, epsVar)
	fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(db, hLo, hHi))
	_ = nVar
	return sb.String(), true
}

func anTrySqueezeProof(
	used map[string]bool,
	introPrefix string,
	goalHasOuterEps bool,
	goalEpsPosHyp string,
	facts []anFact,
	goalSpec anLimitSpec,
	gTerm string,
	h1Name string, s1 anLimitSpec, fTerm string,
	h2Name string, s2 anLimitSpec, hTerm string,
) (string, bool) {
	// Find order facts `∀ n, f n ≤ g n` and `∀ n, g n ≤ h n` (or combined `∀ n, f n ≤ g n ∧ g n ≤ h n`).
	var fgHyp, ghHyp string
	var fgConj, ghConj bool
	for _, fct := range facts {
		bs, _, body := anPeelPrefix(fct.expr)
		if len(bs) != 1 || len(bs[0].names) != 1 {
			continue
		}
		v := bs[0].names[0]
		parts := anSplitTopAnd(body)
		for idx, p := range parts {
			c, ok := anParseCmp(p)
			if !ok {
				continue
			}
			l, r, strict, ok := anNormCmpLtLe(c)
			if !ok || strict {
				continue
			}
			if anSameSeqTerm(l, v, fTerm, s1.idxVar) && anSameSeqTerm(r, v, gTerm, goalSpec.idxVar) {
				fgHyp = fct.hypName
				fgConj = len(parts) > 1 && idx == 0
			}
			if anSameSeqTerm(l, v, gTerm, goalSpec.idxVar) && anSameSeqTerm(r, v, hTerm, s2.idxVar) {
				ghHyp = fct.hypName
				ghConj = len(parts) > 1 && idx == 1
			}
			// Also check swapped order (h1 is upper bound, h2 is lower bound)
			if anSameSeqTerm(l, v, hTerm, s2.idxVar) && anSameSeqTerm(r, v, gTerm, goalSpec.idxVar) {
				h1Name, h2Name = h2Name, h1Name
				s1, s2 = s2, s1
				fTerm, hTerm = hTerm, fTerm
				fgHyp = fct.hypName
				fgConj = len(parts) > 1 && idx == 0
			}
			if anSameSeqTerm(l, v, gTerm, goalSpec.idxVar) && anSameSeqTerm(r, v, fTerm, s1.idxVar) {
				ghHyp = fct.hypName
				ghConj = len(parts) > 1 && idx == 1
			}
		}
	}
	if fgHyp == "" || ghHyp == "" {
		return "", false
	}

	var sb strings.Builder
	sb.WriteString(introPrefix)
	epsVar := goalSpec.epsVar
	epsHyp := goalEpsPosHyp
	if goalHasOuterEps {
		epsHyp = anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", epsVar, epsHyp)
	}
	n1 := anFreshName(used, "N1")
	n2 := anFreshName(used, "N2")
	hn1 := anFreshName(used, "hN1")
	hn2 := anFreshName(used, "hN2")
	hn := anFreshName(used, "hn")
	ha := anFreshName(used, "ha")
	hb := anFreshName(used, "hb")
	ho1 := anFreshName(used, "ho1")
	ho2 := anFreshName(used, "ho2")
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")

	fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ := %s %s %s\n", n1, hn1, h1Name, epsVar, epsHyp)
	fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ := %s %s %s\n", n2, hn2, h2Name, epsVar, epsHyp)
	fmt.Fprintf(&sb, "  refine ⟨max %s %s, fun %s %s => ?_⟩\n", n1, n2, goalSpec.idxVar, hn)
	fmt.Fprintf(&sb, "  have %s := %s %s (Nat.le_trans (Nat.le_max_left %s %s) %s)\n", ha, hn1, goalSpec.idxVar, n1, n2, hn)
	fmt.Fprintf(&sb, "  have %s := %s %s (Nat.le_trans (Nat.le_max_right %s %s) %s)\n", hb, hn2, goalSpec.idxVar, n1, n2, hn)
	if u1 := anEmitUnpackDistHyp(used, ha, anSubstDistBound(s1.dist, s1.epsVar, epsVar, s1.idxVar, goalSpec.idxVar)); u1 != "" {
		sb.WriteString(u1)
	}
	if u2 := anEmitUnpackDistHyp(used, hb, anSubstDistBound(s2.dist, s2.epsVar, epsVar, s2.idxVar, goalSpec.idxVar)); u2 != "" {
		sb.WriteString(u2)
	}
	if fgConj {
		fmt.Fprintf(&sb, "  have %s := (%s %s).1\n", ho1, fgHyp, goalSpec.idxVar)
	} else {
		fmt.Fprintf(&sb, "  have %s := %s %s\n", ho1, fgHyp, goalSpec.idxVar)
	}
	if ghConj {
		fmt.Fprintf(&sb, "  have %s := (%s %s).2\n", ho2, ghHyp, goalSpec.idxVar)
	} else {
		fmt.Fprintf(&sb, "  have %s := %s %s\n", ho2, ghHyp, goalSpec.idxVar)
	}
	op := "<"
	if !goalSpec.strict {
		op = "≤"
	}
	fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by grind\n", hLo, epsVar, op, goalSpec.expr)
	fmt.Fprintf(&sb, "  have %s : %s %s %s := by grind\n", hHi, goalSpec.expr, op, epsVar)
	fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(goalSpec.dist, hLo, hHi))
	return sb.String(), true
}

// anTryLinearComboLimitLaw handles arbitrary linear combinations of limit hypotheses:
// e.g. `lim (f + g) = L1 + L2`, `lim (f - g) = L1 - L2`, `lim (c * f) = c * L1`,
// `lim (a * f + b * g) = a * L1 + b * L2`!
func anTryLinearComboLimitLaw(
	used map[string]bool,
	introPrefix string,
	goalHasOuterEps bool,
	goalEpsPosHyp string,
	goalSpec anLimitSpec,
	limHyps []anParsedLimHyp,
) (string, bool) {
	// Replace each `f_i n` in goalSpec.expr with a fresh polynomial variable `_F_i`
	// and check if goalSpec.expr = Σ c_i * (_F_i - L_i) identically!
	gExprStr := goalSpec.expr
	var fVars []string
	var limExprs []string
	for i, lh := range limHyps {
		fv := fmt.Sprintf("__anF%d", i)
		fVars = append(fVars, fv)
		termAtGoal := anReplaceIdent(lh.fnTerm, lh.spec.idxVar, goalSpec.idxVar)
		gExprStr = strings.ReplaceAll(gExprStr, termAtGoal, fv)
		limExprs = append(limExprs, lh.limExpr)
	}
	parsedG, err := anParseExpr(gExprStr)
	if err != nil {
		return "", false
	}
	gPoly, ok := anExprToPoly(parsedG)
	if !ok {
		return "", false
	}

	// Extract coefficient c_i of each __anF_i in gPoly.
	var coeffs []*anPoly
	var usedIdx []int
	rem := gPoly
	for i, fv := range fVars {
		if gPoly.degIn(fv) > 1 {
			return "", false
		}
		ci := gPoly.coeffInVar(fv, 1)
		coeffs = append(coeffs, ci)
		if !ci.isZero() {
			usedIdx = append(usedIdx, i)
			// Subtract ci * (fv - L_i) from rem!
			liExpr, err := anParseExpr(limExprs[i])
			if err != nil {
				return "", false
			}
			liPoly, ok := anExprToPoly(liExpr)
			if !ok {
				return "", false
			}
			diffPoly := anPolySub(anPolyVar(fv), liPoly)
			rem = anPolySub(rem, anPolyMul(ci, diffPoly))
		}
	}
	// Soundness check: `rem` MUST be identically zero!
	if len(usedIdx) == 0 || !rem.isZero() {
		return "", false
	}

	// Emit constructive proof!
	// For each active term i with coefficient c_i:
	//   - If c_i is constant ±1: split ε_i = ε / k (where k = len(usedIdx))
	//   - Otherwise: use smooth bound `M_i = c_i^2 + 1` (since |c_i| ≤ c_i^2 + 1 and 0 < M_i)
	//     and split ε_i = ε / (k * (c_i^2 + 1))!
	k := len(usedIdx)
	var sb strings.Builder
	sb.WriteString(introPrefix)
	epsVar := goalSpec.epsVar
	epsHyp := goalEpsPosHyp
	if goalHasOuterEps {
		epsHyp = anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", epsVar, epsHyp)
	}
	_ = epsHyp

	needsSq := false
	for _, idx := range usedIdx {
		if cv, ok := coeffs[idx].constVal(); !ok || (cv.Cmp(big.NewRat(1, 1)) != 0 && cv.Cmp(big.NewRat(-1, 1)) != 0) {
			needsSq = true
			break
		}
	}
	var sqFn, absProdFn string
	if needsSq {
		var sqCode, apCode string
		sqFn, sqCode = anEmitSqNonnegHelper(used)
		absProdFn, apCode = anEmitAbsProdLtHelper(used)
		sb.WriteString(sqCode)
		sb.WriteString(apCode)
	}

	var nVars []string
	var hNVars []string
	var epsTerms []string
	var mExprs []string
	var isUnit []bool

	for _, idx := range usedIdx {
		ci := coeffs[idx]
		cv, okC := ci.constVal()
		unit := okC && (cv.Cmp(big.NewRat(1, 1)) == 0 || cv.Cmp(big.NewRat(-1, 1)) == 0)
		isUnit = append(isUnit, unit)
		ni := anFreshName(used, "N")
		hni := anFreshName(used, "hN")
		nVars = append(nVars, ni)
		hNVars = append(hNVars, hni)

		var epsI, mExpr string
		if unit {
			if k == 1 {
				epsI = epsVar
			} else {
				epsI = fmt.Sprintf("(%s / %d)", epsVar, k)
			}
			mExpr = "(1 : Rat)"
		} else {
			cStr := ci.toLean()
			mExpr = fmt.Sprintf("(%s * %s + 1)", cStr, cStr)
			if k == 1 {
				epsI = fmt.Sprintf("(%s / %s)", epsVar, mExpr)
			} else {
				epsI = fmt.Sprintf("(%s / (%d * %s))", epsVar, k, mExpr)
			}
			// Prove 0 < epsI
			hPos := anFreshName(used, "h_epos")
			fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n"+
				"    have := %s %s\n"+
				"    rw [Rat.lt_div_iff (by grind)]\n"+
				"    grind\n", hPos, epsI, sqFn, cStr)
			fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ := %s %s %s\n", ni, hni, limHyps[idx].hypName, epsI, hPos)
		}
		if unit {
			fmt.Fprintf(&sb, "  obtain ⟨%s, %s⟩ := %s %s (by grind)\n", ni, hni, limHyps[idx].hypName, epsI)
		}
		epsTerms = append(epsTerms, epsI)
		mExprs = append(mExprs, mExpr)
	}

	// Build max expression over nVars
	maxExpr := nVars[0]
	for i := 1; i < len(nVars); i++ {
		maxExpr = fmt.Sprintf("(max %s %s)", maxExpr, nVars[i])
	}
	hn := anFreshName(used, "hn")
	fmt.Fprintf(&sb, "  refine ⟨%s, fun %s %s => ?_⟩\n", maxExpr, goalSpec.idxVar, hn)

	// Extract each bound at `goalSpec.idxVar`
	for j, idx := range usedIdx {
		hj := anFreshName(used, "hb")
		// Prove nVars[j] ≤ goalSpec.idxVar via omega!
		fmt.Fprintf(&sb, "  have %s := %s %s (by omega)\n", hj, hNVars[j], goalSpec.idxVar)
		if u := anEmitUnpackDistHyp(used, hj, anSubstDistBound(limHyps[idx].spec.dist, limHyps[idx].spec.epsVar, epsTerms[j], limHyps[idx].spec.idxVar, goalSpec.idxVar)); u != "" {
			sb.WriteString(u)
		}
		if !isUnit[j] {
			cStr := coeffs[idx].toLean()
			mExpr := mExprs[j]
			dExpr := anReplaceIdent(limHyps[idx].spec.expr, limHyps[idx].spec.idxVar, goalSpec.idxVar)
			hcb := anFreshName(used, "hcb")
			hpr := anFreshName(used, "hpr")
			hsimp := anFreshName(used, "hsimp")
			fmt.Fprintf(&sb, "  have %s : -(%s) ≤ %s ∧ %s ≤ %s := by\n"+
				"    have := %s (%s - 1)\n"+
				"    have := %s (%s + 1)\n"+
				"    grind\n", hcb, mExpr, cStr, cStr, mExpr, sqFn, cStr, sqFn, cStr)
			fmt.Fprintf(&sb, "  have %s : -(%s * %s) < (%s) * (%s) ∧ (%s) * (%s) < %s * %s := %s (%s) %s (%s) %s (by have := %s %s; grind) (by grind) (by grind) %s.1 %s.2\n",
				hpr, epsTerms[j], mExpr, dExpr, cStr, dExpr, cStr, epsTerms[j], mExpr,
				absProdFn, dExpr, epsTerms[j], cStr, mExpr, sqFn, cStr, hcb, hcb)
			if k == 1 {
				fmt.Fprintf(&sb, "  have %s : %s * %s = %s := by\n"+
					"    have := %s %s\n"+
					"    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]\n",
					hsimp, epsTerms[j], mExpr, epsVar, sqFn, cStr)
			} else {
				fmt.Fprintf(&sb, "  have %s : %s * %s = %s / %d := by\n"+
					"    have := %s %s\n"+
					"    have hinv1 := Rat.mul_inv_cancel (%d * %s) (by grind)\n"+
					"    have hinv2 := Rat.mul_inv_cancel (%d : Rat) (by grind)\n"+
					"    simp only [Rat.div_def]; grind\n",
					hsimp, epsTerms[j], mExpr, epsVar, k, sqFn, cStr, k, mExpr, k)
			}
		}
	}

	op := "<"
	if !goalSpec.strict {
		op = "≤"
	}
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")
	fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by grind\n", hLo, epsVar, op, goalSpec.expr)
	fmt.Fprintf(&sb, "  have %s : %s %s %s := by grind\n", hHi, goalSpec.expr, op, epsVar)
	fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(goalSpec.dist, hLo, hHi))
	return sb.String(), true
}

// anTryContinuityAndBanach handles:
//  1. Banach contraction fixed-point uniqueness (`x = y`)
//  2. Lipschitz ⇒ uniform continuity / pointwise continuity
//  3. Explicit polynomial continuity over `Rat`
func anTryContinuityAndBanach(
	used map[string]bool,
	introPrefix string,
	varTypes map[string]string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	// ---- 1. Banach contraction fixed-point uniqueness: goal is `x = y` ----
	if c, ok := anParseCmp(conc); ok && c.op == "=" {
		xVar := anStripOuterParens(c.lhs)
		yVar := anStripOuterParens(c.rhs)
		if varTypes[xVar] == "Rat" && varTypes[yVar] == "Rat" {
			if proof, ok := anTryBanachUniqueness(used, introPrefix, xVar, yVar, facts, absFns); ok {
				return proof, true
			}
		}
	}

	// ---- 2. Lipschitz ⇒ uniform or pointwise continuity ----
	if proof, ok := anTryLipschitzContinuity(used, introPrefix, varTypes, facts, conc, absFns); ok {
		return proof, true
	}

	// ---- 3. Explicit polynomial ε-δ continuity over Rat ----
	if proof, ok := anTryPolyContinuity(used, introPrefix, varTypes, facts, conc, absFns); ok {
		return proof, true
	}

	return "", false
}

func anTryBanachUniqueness(
	used map[string]bool,
	introPrefix, xVar, yVar string,
	facts []anFact,
	absFns map[string]bool,
) (string, bool) {
	// Look for:
	// (a) Direct contraction bound `|x - y| ≤ q * |x - y|` with `q < 1`, OR
	// (b) Lipschitz hyp `∀ u v : Rat, |f u - f v| ≤ q * |u - v|` + `f x = x` + `f y = y` + `q < 1`.
	var lipHyp, fName, qExpr string
	var lipDist anDistBound
	var fxHyp, fyHyp string
	var directHyp string
	var directDist anDistBound

	for _, fct := range facts {
		// Check `f x = x` or `x = f x`
		if c, ok := anParseCmp(fct.expr); ok && c.op == "=" {
			l, r := anStripOuterParens(c.lhs), anStripOuterParens(c.rhs)
			if r == xVar && strings.HasSuffix(l, " "+xVar) {
				fxHyp = fct.hypName
				fName = strings.TrimSpace(l[:len(l)-len(xVar)-1])
			} else if l == xVar && strings.HasSuffix(r, " "+xVar) {
				fxHyp = fct.hypName
				fName = strings.TrimSpace(r[:len(r)-len(xVar)-1])
			}
			if r == yVar && strings.HasSuffix(l, " "+yVar) {
				fyHyp = fct.hypName
			} else if l == yVar && strings.HasSuffix(r, " "+yVar) {
				fyHyp = fct.hypName
			}
		}
		// Check Lipschitz hyp `∀ u v : Rat, |f u - f v| ≤ q * |u - v|`
		bs, _, body := anPeelPrefix(fct.expr)
		var bnames []string
		for _, b := range bs {
			bnames = append(bnames, b.names...)
		}
		if len(bnames) == 2 {
			if db, ok := anExtractDistBound(body, absFns); ok && !db.strict {
				if q, ok := anExtractMulCoeff(db.bound); ok {
					lipHyp = fct.hypName
					lipDist = db
					qExpr = q
				}
			}
		}
		// Check direct `|x - y| ≤ q * |x - y|`
		if len(bnames) == 0 {
			if db, ok := anExtractDistBound(fct.expr, absFns); ok && !db.strict {
				if q, ok := anExtractMulCoeff(db.bound); ok {
					directHyp = fct.hypName
					directDist = db
					qExpr = q
				}
			}
		}
	}

	if qExpr == "" {
		return "", false
	}
	// Soundness check: MUST have `q < 1` (either literal < 1 or explicit hypothesis `q < 1` / `1 > q`)!
	qLt1 := false
	if pe, err := anParseExpr(qExpr); err == nil {
		if pp, ok := anExprToPoly(pe); ok {
			if cv, ok := pp.constVal(); ok && cv.Cmp(big.NewRat(1, 1)) < 0 {
				qLt1 = true
			}
		}
	}
	if !qLt1 {
		for _, fct := range facts {
			if c, ok := anParseCmp(fct.expr); ok {
				l, r, st, ok := anNormCmpLtLe(c)
				if ok && st && anStripOuterParens(l) == anStripOuterParens(qExpr) && strings.TrimSpace(r) == "1" {
					qLt1 = true
					break
				}
			}
		}
	}
	if !qLt1 {
		return "", false
	}

	var sb strings.Builder
	sb.WriteString(introPrefix)
	if lipHyp != "" && fxHyp != "" && fyHyp != "" && fName != "" {
		hxy := anFreshName(used, "hxy")
		fmt.Fprintf(&sb, "  have %s := %s %s %s\n", hxy, lipHyp, xVar, yVar)
		fmt.Fprintf(&sb, "  rw [%s, %s] at %s\n", fxHyp, fyHyp, hxy)
		if lipDist.form == anDFAbsFn {
			fmt.Fprintf(&sb, "  %s at %s\n", anUnfoldAbsTac(lipDist.absName), hxy)
		}
		fmt.Fprintf(&sb, "  by_cases hlt : %s < %s\n", xVar, yVar)
		fmt.Fprintf(&sb, "  · have := Rat.mul_pos (by grind : (0 : Rat) < 1 - %s) (by grind : (0 : Rat) < %s - %s)\n    split at %s <;> grind\n", qExpr, yVar, xVar, hxy)
		fmt.Fprintf(&sb, "  · by_cases hgt : %s < %s\n    · have := Rat.mul_pos (by grind : (0 : Rat) < 1 - %s) (by grind : (0 : Rat) < %s - %s)\n      split at %s <;> grind\n    · grind\n",
			yVar, xVar, qExpr, xVar, yVar, hxy)
		return sb.String(), true
	}

	if directHyp != "" {
		if directDist.form == anDFAbsFn {
			fmt.Fprintf(&sb, "  %s at %s\n", anUnfoldAbsTac(directDist.absName), directHyp)
		}
		fmt.Fprintf(&sb, "  by_cases hlt : %s < %s\n", xVar, yVar)
		fmt.Fprintf(&sb, "  · have := Rat.mul_pos (by grind : (0 : Rat) < 1 - %s) (by grind : (0 : Rat) < %s - %s)\n    try (split at %s)\n    all_goals grind\n", qExpr, yVar, xVar, directHyp)
		fmt.Fprintf(&sb, "  · by_cases hgt : %s < %s\n    · have := Rat.mul_pos (by grind : (0 : Rat) < 1 - %s) (by grind : (0 : Rat) < %s - %s)\n      try (split at %s)\n      all_goals grind\n    · grind\n",
			yVar, xVar, qExpr, xVar, yVar, directHyp)
		return sb.String(), true
	}
	return "", false
}

func anExtractMulCoeff(s string) (string, bool) {
	s = anStripOuterParens(s)
	idx := anFindTopRune(s, '*')
	if idx < 0 {
		return "", false
	}
	return anStripOuterParens(s[:idx]), true
}

func anTryLipschitzContinuity(
	used map[string]bool,
	introPrefix string,
	varTypes map[string]string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	// Look for Lipschitz hypothesis `∀ u v : Rat, |f u - f v| ≤ K * |u - v|`
	var lipHyp, kExpr string
	var lipDist anDistBound
	for _, fct := range facts {
		bs, _, body := anPeelPrefix(fct.expr)
		var bnames []string
		for _, b := range bs {
			bnames = append(bnames, b.names...)
		}
		if len(bnames) == 2 {
			if db, ok := anExtractDistBound(body, absFns); ok && !db.strict {
				if k, ok := anExtractMulCoeff(db.bound); ok {
					lipHyp = fct.hypName
					lipDist = db
					kExpr = k
					break
				}
			}
		}
	}
	if lipHyp == "" {
		return "", false
	}
	// Soundness check: K ≥ 0 (or K > 0) must hold!
	kNonneg := false
	if pe, err := anParseExpr(kExpr); err == nil {
		if pp, ok := anExprToPoly(pe); ok {
			if cv, ok := pp.constVal(); ok && cv.Sign() >= 0 {
				kNonneg = true
			}
		}
	}
	if !kNonneg {
		for _, fct := range facts {
			if anIsNonnegHyp(fct.expr, kExpr) || anIsPosHyp(fct.expr, kExpr) {
				kNonneg = true
				break
			}
		}
	}
	if !kNonneg {
		return "", false
	}

	// Parse goal: `(∀ ε : Rat, 0 < ε →)? ∃ δ : Rat, 0 < δ ∧ ∀ (x y : Rat | x : Rat), |x - y| < δ → |f x - f y| < ε`
	cur := anStripOuterParens(conc)
	hasOuterEps := false
	epsVar := ""
	epsPosHyp := ""
	bs, hyps, rest := anPeelPrefix(cur)
	if len(bs) == 1 && len(bs[0].names) == 1 && len(hyps) == 1 && anIsPosHyp(hyps[0], bs[0].names[0]) {
		hasOuterEps = true
		epsVar = bs[0].names[0]
		cur = rest
	}

	dVar, dTyp, exBody, ok := anPeelOneExists(cur)
	if !ok || (dTyp != "Rat" && dTyp != "") {
		return "", false
	}
	exParts := anSplitTopAnd(exBody)
	if len(exParts) != 2 || !anIsPosHyp(exParts[0], dVar) {
		return "", false
	}
	qbs, qhyps, qconc := anPeelPrefix(exParts[1])
	var qVars []string
	for _, b := range qbs {
		qVars = append(qVars, b.names...)
	}
	if (len(qVars) != 1 && len(qVars) != 2) || len(qhyps) != 1 {
		return "", false
	}
	inDist, ok1 := anExtractDistBound(qhyps[0], absFns)
	outDist, ok2 := anExtractDistBound(qconc, absFns)
	if !ok1 || !ok2 || anStripOuterParens(inDist.bound) != dVar {
		return "", false
	}
	if !hasOuterEps {
		epsVar = anStripOuterParens(outDist.bound)
		for _, f := range facts {
			if anIsPosHyp(f.expr, epsVar) {
				epsPosHyp = f.hypName
				break
			}
		}
		if epsPosHyp == "" {
			return "", false
		}
	} else if anStripOuterParens(outDist.bound) != epsVar {
		return "", false
	}

	// Extract the two arguments x, y from `inDist.expr` (`x - y`)
	xArg, yArg, ok := anSplitSimpleDiff(inDist.expr)
	if !ok {
		return "", false
	}
	_ = varTypes
	_ = epsPosHyp

	var sb strings.Builder
	sb.WriteString(introPrefix)
	if hasOuterEps {
		he := anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", epsVar, he)
	}
	deltaExpr := fmt.Sprintf("(%s / (%s + 1))", epsVar, kExpr)
	hdPos := anFreshName(used, "hd_pos")
	hIn := anFreshName(used, "hin")
	hLip := anFreshName(used, "hlip")
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by rw [Rat.lt_div_iff (by grind)]; grind\n", hdPos, deltaExpr)
	fmt.Fprintf(&sb, "  refine ⟨%s, %s, fun %s %s => ?_⟩\n", deltaExpr, hdPos, strings.Join(qVars, " "), hIn)
	fmt.Fprintf(&sb, "  have %s := %s %s %s\n", hLip, lipHyp, xArg, yArg)
	// Unpack absFns in hIn and goal!
	if inDist.form == anDFAbsFn {
		fmt.Fprintf(&sb, "  %s at %s\n", anUnfoldAbsTac(inDist.absName), hIn)
	}
	if outDist.form == anDFAbsFn {
		fmt.Fprintf(&sb, "  %s\n", anUnfoldAbsTac(outDist.absName))
	}
	// Prove K * |x - y| < ε from |x - y| < ε / (K + 1) and K ≥ 0!
	hKMul := anFreshName(used, "hkmul")
	fmt.Fprintf(&sb, `  have %s : %s * %s < %s := by
    have h1 : %s * %s ≤ (%s + 1) * %s := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
    have h2 : (%s + 1) * %s = %s := by
      rw [Rat.div_def, Rat.mul_comm (%s + 1), Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
    have hlt : %s * %s < (%s + 1) * %s := by
      have : (0 : Rat) < %s := %s
      grind
    grind
`, hKMul, kExpr, deltaExpr, epsVar,
		kExpr, deltaExpr, kExpr, deltaExpr,
		kExpr, deltaExpr, epsVar, kExpr,
		kExpr, deltaExpr, kExpr, deltaExpr, deltaExpr, hdPos)
	// Prove K * |x - y| ≤ K * δ matching the exact abs representation in hLip!
	hDiffAbs := anFreshName(used, "hdiff_abs")
	rhsAbsExpr := fmt.Sprintf("(if %s < 0 then -(%s) else %s)", inDist.expr, inDist.expr, inDist.expr)
	unfoldInDiff := ""
	if lipDist.form == anDFAbsFn {
		rhsAbsExpr = fmt.Sprintf("%s (%s)", lipDist.absName, inDist.expr)
		unfoldInDiff = fmt.Sprintf("    %s\n", anUnfoldAbsTac(lipDist.absName))
	}
	splitStep := fmt.Sprintf("    split at %s <;> split <;> grind\n", hIn)
	if inDist.form == anDFBracket || inDist.form == anDFBracketR {
		splitStep = "    split <;> grind\n"
	}
	fmt.Fprintf(&sb, "  have %s : %s * %s ≤ %s * %s := by\n"+
		"    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)\n"+
		"%s%s",
		hDiffAbs, kExpr, rhsAbsExpr, kExpr, deltaExpr, unfoldInDiff, splitStep)
	if lipDist.form == anDFAbsFn {
		fmt.Fprintf(&sb, "  %s at %s %s\n", anUnfoldAbsTac(lipDist.absName), hLip, hDiffAbs)
	}
	if outDist.form == anDFBracket || outDist.form == anDFBracketR {
		fmt.Fprintf(&sb, "  split at %s <;> (constructor <;> grind)\n", hLip)
	} else {
		sb.WriteString("  grind\n")
	}
	return sb.String(), true
}

func anSplitSimpleDiff(s string) (string, string, bool) {
	s = anStripOuterParens(s)
	idx := anFindTopRune(s, '-')
	if idx <= 0 {
		return "", "", false
	}
	return anStripOuterParens(s[:idx]), anStripOuterParens(s[idx+1:]), true
}

func anTryPolyContinuity(
	used map[string]bool,
	introPrefix string,
	varTypes map[string]string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	// Goal: `(∀ ε : Rat, 0 < ε →)? ∃ δ : Rat, 0 < δ ∧ ∀ x : Rat, |x - x0| < δ → |p(x) - p(x0)| < ε`
	cur := anStripOuterParens(conc)
	hasOuterEps := false
	epsVar := ""
	epsPosHyp := ""
	bs, hyps, rest := anPeelPrefix(cur)
	if len(bs) == 1 && len(bs[0].names) == 1 && len(hyps) == 1 && anIsPosHyp(hyps[0], bs[0].names[0]) {
		hasOuterEps = true
		epsVar = bs[0].names[0]
		cur = rest
	}

	dVar, dTyp, exBody, ok := anPeelOneExists(cur)
	if !ok || (dTyp != "Rat" && dTyp != "") {
		return "", false
	}
	exParts := anSplitTopAnd(exBody)
	if len(exParts) != 2 || !anIsPosHyp(exParts[0], dVar) {
		return "", false
	}
	qbs, qhyps, qconc := anPeelPrefix(exParts[1])
	if len(qbs) != 1 || len(qbs[0].names) != 1 || len(qhyps) != 1 {
		return "", false
	}
	xVar := qbs[0].names[0]
	inDist, ok1 := anExtractDistBound(qhyps[0], absFns)
	outDist, ok2 := anExtractDistBound(qconc, absFns)
	if !ok1 || !ok2 || anStripOuterParens(inDist.bound) != dVar {
		return "", false
	}
	if !hasOuterEps {
		epsVar = anStripOuterParens(outDist.bound)
		for _, f := range facts {
			if anIsPosHyp(f.expr, epsVar) {
				epsPosHyp = f.hypName
				break
			}
		}
		if epsPosHyp == "" {
			return "", false
		}
	} else if anStripOuterParens(outDist.bound) != epsVar {
		return "", false
	}

	// Parse inDist.expr = `x - x0` (or `x0 - x`)
	inExpr, err := anParseExpr(inDist.expr)
	if err != nil {
		return "", false
	}
	inPoly, ok := anExprToPoly(inExpr)
	if !ok {
		return "", false
	}
	// Check linear in xVar with coeff ±1
	cx := inPoly.coeffInVar(xVar, 1)
	cv, okC := cx.constVal()
	if !okC || (cv.Cmp(big.NewRat(1, 1)) != 0 && cv.Cmp(big.NewRat(-1, 1)) != 0) {
		return "", false
	}
	// x0Poly = x - inPoly (if cv == 1) or x + inPoly (if cv == -1)
	var x0Poly *anPoly
	if cv.Sign() > 0 {
		x0Poly = anPolySub(anPolyVar(xVar), inPoly)
	} else {
		x0Poly = anPolyAdd(anPolyVar(xVar), inPoly)
	}

	// Parse outDist.expr as polynomial; substitute x = x0 + hVar!
	outExpr, err := anParseExpr(outDist.expr)
	if err != nil {
		return "", false
	}
	outPoly, ok := anExprToPoly(outExpr)
	if !ok {
		return "", false
	}
	hVar := anFreshName(used, "anH")
	shifted := outPoly.substVar(xVar, anPolyAdd(x0Poly, anPolyVar(hVar)))
	// Soundness check: shifted must be divisible by hVar (i.e. vanishes when x = x0)!
	remQ, ok := shifted.divByVarPow(hVar, 1)
	if !ok {
		return "", false
	}

	_ = varTypes
	_ = epsPosHyp
	var sb strings.Builder
	sb.WriteString(introPrefix)
	if hasOuterEps {
		he := anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", epsVar, he)
	}

	// Special case: remQ == 0 (constant function)
	if remQ.isZero() {
		hIn := anFreshName(used, "hin")
		hLo := anFreshName(used, "h_lo")
		hHi := anFreshName(used, "h_hi")
		fmt.Fprintf(&sb, "  refine ⟨1, by grind, fun %s %s => ?_⟩\n", xVar, hIn)
		fmt.Fprintf(&sb, "  have %s : -(%s) < %s := by grind\n", hLo, epsVar, outDist.expr)
		fmt.Fprintf(&sb, "  have %s : %s < %s := by grind\n", hHi, outDist.expr, epsVar)
		fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(outDist, hLo, hHi))
		return sb.String(), true
	}

	sqFn, sqCode := anEmitSqNonnegHelper(used)
	apFn, apCode := anEmitAbsProdLtHelper(used)
	sb.WriteString(sqCode)
	sb.WriteString(apCode)

	hIn := anFreshName(used, "hin")
	hH1 := anFreshName(used, "hh1")

	// Pre-compute M(x0, params) expression by running bound generator inside the fun body?
	// No: M depends ONLY on x0 and params (NOT on x or hVar!), so we compute M BEFORE `refine ⟨δ, ...⟩`!
	// Let's emit the `anEmitPolyBoundProof` lines AFTER `refine`, and extract M first by computing M cleanly.
	mExpr := anComputePolyBoundExpr(remQ, hVar)

	deltaName := anFreshName(used, "anDelta")
	hdPos := anFreshName(used, "hd_pos")
	hdLe1 := anFreshName(used, "hd_le1")
	hdLeDiv := anFreshName(used, "hd_lediv")
	hMPosOuter := anFreshName(used, "hM_pos0")

	// Prove 0 < M outside `refine`
	var mVars []string
	mVarSet := map[string]bool{}
	for k := range remQ.terms {
		for v := range anParseMonomKey(k) {
			if v != hVar {
				mVarSet[v] = true
			}
		}
	}
	for v := range mVarSet {
		mVars = append(mVars, v)
	}
	sort.Strings(mVars)
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n", hMPosOuter, mExpr)
	for _, v := range mVars {
		fmt.Fprintf(&sb, "    have := %s %s\n", sqFn, v)
	}
	sb.WriteString(anEmitMExprPosHints(used, remQ, hVar, sqFn))
	sb.WriteString("    grind\n")

	fmt.Fprintf(&sb, "  let %s : Rat := if 1 < %s / (%s + 1) then 1 else %s / (%s + 1)\n", deltaName, epsVar, mExpr, epsVar, mExpr)
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n"+
		"    have hdiv : (0 : Rat) < %s / (%s + 1) := by rw [Rat.lt_div_iff (by grind)]; grind\n"+
		"    dsimp only [%s]; split <;> grind\n", hdPos, deltaName, epsVar, mExpr, deltaName)
	fmt.Fprintf(&sb, "  have %s : %s ≤ 1 := by dsimp only [%s]; split <;> grind\n", hdLe1, deltaName, deltaName)
	fmt.Fprintf(&sb, "  have %s : %s ≤ %s / (%s + 1) := by dsimp only [%s]; split <;> grind\n", hdLeDiv, deltaName, epsVar, mExpr, deltaName)

	fmt.Fprintf(&sb, "  refine ⟨%s, %s, fun %s %s => ?_⟩\n", deltaName, hdPos, xVar, hIn)
	if u := anEmitUnpackDistHyp(used, hIn, anDistBound{expr: inDist.expr, bound: deltaName, strict: inDist.strict, form: inDist.form, absName: inDist.absName}); u != "" {
		sb.WriteString(u)
	}
	fmt.Fprintf(&sb, "  let %s : Rat := %s - %s\n", hVar, xVar, x0Poly.toLean())
	fmt.Fprintf(&sb, "  have %s : -(1 : Rat) < %s ∧ %s < (1 : Rat) := by dsimp only [%s]; grind\n", hH1, hVar, hVar, hVar)

	_, boundCode, hMPos, hRBound := anEmitPolyBoundProof(used, remQ, hVar, hH1, sqFn)
	sb.WriteString(boundCode)

	hMulLt := anFreshName(used, "hmul_lt")
	hProd := anFreshName(used, "hprod")
	hFact := anFreshName(used, "hfact")
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")

	fmt.Fprintf(&sb, "  have %s : %s * %s < %s := by\n"+
		"    have h1 := Rat.mul_le_mul_of_nonneg_right %s (by grind : (0 : Rat) ≤ %s + 1)\n"+
		"    have h2 : (%s / (%s + 1)) * (%s + 1) = %s := by\n"+
		"      have hinv := Rat.inv_mul_cancel (%s + 1) (by grind)\n"+
		"      rw [Rat.div_def]; grind\n"+
		"    grind\n", hMulLt, deltaName, mExpr, epsVar, hdLeDiv, mExpr, epsVar, mExpr, mExpr, epsVar, mExpr)
	fmt.Fprintf(&sb, "  have %s := %s %s %s (%s) %s %s (by dsimp only [%s]; grind) (by dsimp only [%s]; grind) %s.1 %s.2\n",
		hProd, apFn, hVar, deltaName, remQ.toLean(), mExpr, hMPos, hVar, hVar, hRBound, hRBound)
	fmt.Fprintf(&sb, "  have %s : %s = %s * (%s) := by dsimp only [%s]; grind\n", hFact, outDist.expr, hVar, remQ.toLean(), hVar)
	op := "<"
	if !outDist.strict {
		op = "≤"
	}
	fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by rw [%s]; grind\n", hLo, epsVar, op, outDist.expr, hFact)
	fmt.Fprintf(&sb, "  have %s : %s %s %s := by rw [%s]; grind\n", hHi, outDist.expr, op, epsVar, hFact)
	fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(outDist, hLo, hHi))
	return sb.String(), true
}

func anComputePolyBoundExpr(R *anPoly, hVar string) string {
	var keys []string
	for k := range R.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var mTerms []string
	for _, k := range keys {
		c := R.terms[k]
		absCStr := anFormatRatLean(new(big.Rat).Abs(c))
		m := anParseMonomKey(k)
		var mVars []string
		for v := range m {
			mVars = append(mVars, v)
		}
		sort.Strings(mVars)
		curBound := absCStr
		for _, v := range mVars {
			exp := m[v]
			facBound := "(1 : Rat)"
			if v != hVar {
				facBound = fmt.Sprintf("(1 + %s * %s)", v, v)
			}
			for j := 0; j < exp; j++ {
				curBound = fmt.Sprintf("(%s * %s)", curBound, facBound)
			}
		}
		mTerms = append(mTerms, curBound)
	}
	if len(mTerms) == 0 {
		return "(1 : Rat)"
	}
	return "(" + strings.Join(mTerms, " + ") + " + 1)"
}

func anEmitMExprPosHints(used map[string]bool, R *anPoly, hVar, sqFn string) string {
	var keys []string
	for k := range R.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	var sb strings.Builder
	for _, k := range keys {
		c := R.terms[k]
		curBound := anFormatRatLean(new(big.Rat).Abs(c))
		curHyp := anFreshName(used, "hmnn")
		fmt.Fprintf(&sb, "    have %s : (0 : Rat) ≤ %s := by grind\n", curHyp, curBound)
		m := anParseMonomKey(k)
		var mVars []string
		for v := range m {
			mVars = append(mVars, v)
		}
		sort.Strings(mVars)
		for _, v := range mVars {
			exp := m[v]
			facBound := "(1 : Rat)"
			if v != hVar {
				facBound = fmt.Sprintf("(1 + %s * %s)", v, v)
			}
			for j := 0; j < exp; j++ {
				nextBound := fmt.Sprintf("(%s * %s)", curBound, facBound)
				nextHyp := anFreshName(used, "hmnn")
				if v != hVar {
					fmt.Fprintf(&sb, "    have %s : (0 : Rat) ≤ %s := Rat.mul_nonneg %s (by have := %s %s; grind)\n",
						nextHyp, nextBound, curHyp, sqFn, v)
				} else {
					fmt.Fprintf(&sb, "    have %s : (0 : Rat) ≤ %s := Rat.mul_nonneg %s (by grind)\n",
						nextHyp, nextBound, curHyp)
				}
				curBound = nextBound
				curHyp = nextHyp
			}
		}
	}
	return sb.String()
}

// ============================================================================
// Section 6: Frontier 2 — Exact ε-δ Derivatives & Convexity over Rat
// ============================================================================

func anSynthDerivOrConvexRat(stmt string) (string, bool) {
	lets, body := anStripLeadingLets(stmt)
	absFns := map[string]bool{"Rat.abs": true}
	for _, ld := range lets {
		if ld.isAbs {
			absFns[ld.name] = true
		}
	}

	used := anCollectIdents(stmt)
	binders, hyps, items, conc := anPeelPrefixOrdered(body)

	varTypes := map[string]string{}
	for _, b := range binders {
		for _, nm := range b.names {
			varTypes[nm] = b.typ
		}
	}
	var introNames []string
	var hypNames []string
	for _, it := range items {
		if it.isHyp {
			hn := anFreshName(used, "h")
			hypNames = append(hypNames, hn)
			introNames = append(introNames, hn)
		} else {
			introNames = append(introNames, it.varName)
		}
	}
	var facts []anFact
	for i, h := range hyps {
		parts := anSplitTopAnd(h)
		if len(parts) == 1 {
			facts = append(facts, anFact{expr: parts[0], hypName: hypNames[i]})
		} else {
			for idx, p := range parts {
				acc := hypNames[i]
				for k := 0; k < idx; k++ {
					acc += ".2"
				}
				if idx < len(parts)-1 {
					acc += ".1"
				}
				facts = append(facts, anFact{expr: p, hypName: acc})
			}
		}
	}

	letIntro := ""
	if len(lets) > 0 {
		var lnames []string
		for _, ld := range lets {
			lnames = append(lnames, ld.name)
		}
		letIntro = "  intro " + strings.Join(lnames, " ") + "\n"
	}
	introPrefix := letIntro
	if len(introNames) > 0 {
		introPrefix += "  intro " + strings.Join(introNames, " ") + "\n"
	}

	// ---- Sub-engine 2A: Polynomial ε-δ difference-quotient derivative ----
	if proof, ok := anTryPolyDerivative(used, introPrefix, facts, conc, absFns); ok {
		return proof, true
	}

	// ---- Sub-engine 2B: Abstract linearity of ε-δ derivative ----
	if proof, ok := anTryAbstractDerivLinearity(used, introPrefix, facts, conc, absFns); ok {
		return proof, true
	}

	// ---- Sub-engine 2C: Strict & non-strict convexity over Rat ----
	if proof, ok := anTryRatConvexity(used, introPrefix, varTypes, facts, conc); ok {
		return proof, true
	}

	return "", false
}

type anDerivSpec struct {
	epsVar   string
	dVar     string
	hVar     string
	hNeConj  bool // true if `h ≠ 0 ∧ |h| < δ` is a conjunction instead of two arrows
	inDist   anDistBound
	outDist  anDistBound
	rawExpr  string // e.g. `(f (x + h) - f x) / h - L`
	hasOuter bool
}

func anParseDerivGoal(conc string, facts []anFact, absFns map[string]bool) (anDerivSpec, string, bool) {
	cur := anStripOuterParens(conc)
	hasOuter := false
	epsVar := ""
	epsPosHyp := ""

	bs, hyps, rest := anPeelPrefix(cur)
	if len(bs) == 1 && len(bs[0].names) == 1 && len(hyps) == 1 && anIsPosHyp(hyps[0], bs[0].names[0]) {
		hasOuter = true
		epsVar = bs[0].names[0]
		cur = rest
	}

	dVar, dTyp, exBody, ok := anPeelOneExists(cur)
	if !ok || (dTyp != "Rat" && dTyp != "") {
		return anDerivSpec{}, "", false
	}
	exParts := anSplitTopAnd(exBody)
	if len(exParts) != 2 || !anIsPosHyp(exParts[0], dVar) {
		return anDerivSpec{}, "", false
	}
	qbs, qhyps, qconc := anPeelPrefix(exParts[1])
	if len(qbs) != 1 || len(qbs[0].names) != 1 {
		return anDerivSpec{}, "", false
	}
	hVar := qbs[0].names[0]

	// Check hypotheses: either `h ≠ 0 → |h| < δ → ...` (2 arrows) OR `(h ≠ 0 ∧ |h| < δ) → ...` (1 arrow)
	var hNeStr, hDistStr string
	hNeConj := false
	if len(qhyps) == 2 {
		hNeStr = qhyps[0]
		hDistStr = qhyps[1]
	} else if len(qhyps) == 1 {
		// Split `h ≠ 0 ∧ (-δ < h ∧ h < δ)`
		p := anStripOuterParens(qhyps[0])
		parts := anSplitTopAnd(p)
		if len(parts) == 2 {
			hNeStr = parts[0]
			hDistStr = parts[1]
			hNeConj = true
		} else if len(parts) == 3 {
			hNeStr = parts[0]
			hDistStr = parts[1] + " ∧ " + parts[2]
			hNeConj = true
		} else {
			return anDerivSpec{}, "", false
		}
	} else {
		return anDerivSpec{}, "", false
	}

	// Verify hNeStr is `h ≠ 0` (or `0 ≠ h`)
	cNe, ok := anParseCmp(hNeStr)
	if !ok || cNe.op != "≠" {
		return anDerivSpec{}, "", false
	}
	if !((anStripOuterParens(cNe.lhs) == hVar && strings.TrimSpace(cNe.rhs) == "0") ||
		(strings.TrimSpace(cNe.lhs) == "0" && anStripOuterParens(cNe.rhs) == hVar)) {
		return anDerivSpec{}, "", false
	}

	inDist, ok1 := anExtractDistBound(hDistStr, absFns)
	outDist, ok2 := anExtractDistBound(qconc, absFns)
	if !ok1 || !ok2 || anStripOuterParens(inDist.expr) != hVar || anStripOuterParens(inDist.bound) != dVar {
		return anDerivSpec{}, "", false
	}
	if !hasOuter {
		epsVar = anStripOuterParens(outDist.bound)
		for _, f := range facts {
			if anIsPosHyp(f.expr, epsVar) {
				epsPosHyp = f.hypName
				break
			}
		}
		if epsPosHyp == "" {
			return anDerivSpec{}, "", false
		}
	} else if anStripOuterParens(outDist.bound) != epsVar {
		return anDerivSpec{}, "", false
	}

	return anDerivSpec{
		epsVar:   epsVar,
		dVar:     dVar,
		hVar:     hVar,
		hNeConj:  hNeConj,
		inDist:   inDist,
		outDist:  outDist,
		rawExpr:  outDist.expr,
		hasOuter: hasOuter,
	}, epsPosHyp, true
}

func anTryPolyDerivative(
	used map[string]bool,
	introPrefix string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	ds, _, ok := anParseDerivGoal(conc, facts, absFns)
	if !ok {
		return "", false
	}

	// Parse `ds.rawExpr` as a rational function of `hVar`.
	// For a polynomial difference quotient `(p(x+h) - p(x)) / h - D(x)`:
	// `num / den` simplifies to `h * R(x, h)` (i.e. `num` is divisible by `h * den` when `den` is a multiple of `h`)!
	parsed, err := anParseExpr(ds.rawExpr)
	if err != nil {
		return "", false
	}
	num, den, ok := anExprToRatFunc(parsed)
	if !ok {
		return "", false
	}

	// Check that `den` is a non-zero constant multiple of `hVar^1`!
	if den.degIn(ds.hVar) != 1 {
		return "", false
	}
	denC := den.coeffInVar(ds.hVar, 1)
	denConst, okDC := denC.constVal()
	if !okDC || denConst.Sign() == 0 || !den.coeffInVar(ds.hVar, 0).isZero() {
		return "", false
	}

	// Scale num by 1/denConst so `rawExpr = num / hVar`.
	num = anPolyMul(num, anPolyConst(new(big.Rat).Inv(denConst)))

	// Soundness check: `num` MUST be divisible by `hVar^2`!
	// (Constant term = 0 means p(x+0)-p(x)=0; h^1 term = 0 means D(x) = p'(x)!)
	remR, ok := num.divByVarPow(ds.hVar, 2)
	if !ok {
		return "", false
	}

	var sb strings.Builder
	sb.WriteString(introPrefix)
	if ds.hasOuter {
		he := anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", ds.epsVar, he)
	}

	// Case 1: R == 0 (affine/linear polynomial: difference quotient equals D(x) identically for h ≠ 0!)
	if remR.isZero() {
		hhNe := anFreshName(used, "hh_ne")
		hhIn := anFreshName(used, "hh_in")
		hDiff := anFreshName(used, "hdiff")
		hLo := anFreshName(used, "h_lo")
		hHi := anFreshName(used, "h_hi")
		if ds.hNeConj {
			fmt.Fprintf(&sb, "  refine ⟨1, by grind, fun %s ⟨%s, %s⟩ => ?_⟩\n", ds.hVar, hhNe, hhIn)
		} else {
			fmt.Fprintf(&sb, "  refine ⟨1, by grind, fun %s %s %s => ?_⟩\n", ds.hVar, hhNe, hhIn)
		}
		fmt.Fprintf(&sb, "  have %s : %s = 0 := by\n"+
			"    simp only [Rat.div_def]\n"+
			"    have hinv : %s * %s⁻¹ = 1 := Rat.mul_inv_cancel _ %s\n"+
			"    grind\n", hDiff, ds.rawExpr, ds.hVar, ds.hVar, hhNe)
		op := "<"
		if !ds.outDist.strict {
			op = "≤"
		}
		fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by rw [%s]; grind\n", hLo, ds.epsVar, op, ds.rawExpr, hDiff)
		fmt.Fprintf(&sb, "  have %s : %s %s %s := by rw [%s]; grind\n", hHi, ds.rawExpr, op, ds.epsVar, hDiff)
		fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(ds.outDist, hLo, hHi))
		return sb.String(), true
	}

	// Case 2: General degree >= 2 polynomial: `rawExpr = h * remR(x, params, h)`!
	sqFn, sqCode := anEmitSqNonnegHelper(used)
	apFn, apCode := anEmitAbsProdLtHelper(used)
	sb.WriteString(sqCode)
	sb.WriteString(apCode)

	mExpr := anComputePolyBoundExpr(remR, ds.hVar)
	deltaName := anFreshName(used, "anDelta")
	hdPos := anFreshName(used, "hd_pos")
	hdLe1 := anFreshName(used, "hd_le1")
	hdLeDiv := anFreshName(used, "hd_lediv")
	hMPosOuter := anFreshName(used, "hM_pos0")

	mVarSet := map[string]bool{}
	for k := range remR.terms {
		for v := range anParseMonomKey(k) {
			if v != ds.hVar {
				mVarSet[v] = true
			}
		}
	}
	var mVars []string
	for v := range mVarSet {
		mVars = append(mVars, v)
	}
	sort.Strings(mVars)

	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n", hMPosOuter, mExpr)
	for _, v := range mVars {
		fmt.Fprintf(&sb, "    have := %s %s\n", sqFn, v)
	}
	sb.WriteString(anEmitMExprPosHints(used, remR, ds.hVar, sqFn))
	sb.WriteString("    grind\n")

	fmt.Fprintf(&sb, "  let %s : Rat := if 1 < %s / (%s + 1) then 1 else %s / (%s + 1)\n", deltaName, ds.epsVar, mExpr, ds.epsVar, mExpr)
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n"+
		"    have hdiv : (0 : Rat) < %s / (%s + 1) := by rw [Rat.lt_div_iff (by grind)]; grind\n"+
		"    dsimp only [%s]; split <;> grind\n", hdPos, deltaName, ds.epsVar, mExpr, deltaName)
	fmt.Fprintf(&sb, "  have %s : %s ≤ 1 := by dsimp only [%s]; split <;> grind\n", hdLe1, deltaName, deltaName)
	fmt.Fprintf(&sb, "  have %s : %s ≤ %s / (%s + 1) := by dsimp only [%s]; split <;> grind\n", hdLeDiv, deltaName, ds.epsVar, mExpr, deltaName)

	hhNe := anFreshName(used, "hh_ne")
	hhIn := anFreshName(used, "hh_in")
	if ds.hNeConj {
		fmt.Fprintf(&sb, "  refine ⟨%s, %s, fun %s ⟨%s, %s⟩ => ?_⟩\n", deltaName, hdPos, ds.hVar, hhNe, hhIn)
	} else {
		fmt.Fprintf(&sb, "  refine ⟨%s, %s, fun %s %s %s => ?_⟩\n", deltaName, hdPos, ds.hVar, hhNe, hhIn)
	}
	if u := anEmitUnpackDistHyp(used, hhIn, anDistBound{expr: ds.hVar, bound: deltaName, strict: ds.inDist.strict, form: ds.inDist.form, absName: ds.inDist.absName}); u != "" {
		sb.WriteString(u)
	}

	hH1 := anFreshName(used, "hh1")
	fmt.Fprintf(&sb, "  have %s : -(1 : Rat) < %s ∧ %s < (1 : Rat) := by grind\n", hH1, ds.hVar, ds.hVar)
	_, boundCode, hMPos, hRBound := anEmitPolyBoundProof(used, remR, ds.hVar, hH1, sqFn)
	sb.WriteString(boundCode)

	hDiff := anFreshName(used, "hdiff")
	hMulLt := anFreshName(used, "hmul_lt")
	hProd := anFreshName(used, "hprod")
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")

	fmt.Fprintf(&sb, "  have %s : %s = %s * (%s) := by\n"+
		"    simp only [Rat.div_def]\n"+
		"    have hinv : %s * %s⁻¹ = 1 := Rat.mul_inv_cancel _ %s\n"+
		"    grind\n", hDiff, ds.rawExpr, ds.hVar, remR.toLean(), ds.hVar, ds.hVar, hhNe)
	fmt.Fprintf(&sb, "  have %s : %s * %s < %s := by\n"+
		"    have h1 := Rat.mul_le_mul_of_nonneg_right %s (by grind : (0 : Rat) ≤ %s + 1)\n"+
		"    have h2 : (%s / (%s + 1)) * (%s + 1) = %s := by\n"+
		"      have hinv := Rat.inv_mul_cancel (%s + 1) (by grind)\n"+
		"      rw [Rat.div_def]; grind\n"+
		"    grind\n", hMulLt, deltaName, mExpr, ds.epsVar, hdLeDiv, mExpr, ds.epsVar, mExpr, mExpr, ds.epsVar, mExpr)
	fmt.Fprintf(&sb, "  have %s := %s %s %s (%s) %s %s (by grind) (by grind) %s.1 %s.2\n",
		hProd, apFn, ds.hVar, deltaName, remR.toLean(), mExpr, hMPos, hRBound, hRBound)
	op := "<"
	if !ds.outDist.strict {
		op = "≤"
	}
	fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by rw [%s]; grind\n", hLo, ds.epsVar, op, ds.rawExpr, hDiff)
	fmt.Fprintf(&sb, "  have %s : %s %s %s := by rw [%s]; grind\n", hHi, ds.rawExpr, op, ds.epsVar, hDiff)
	fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(ds.outDist, hLo, hHi))
	return sb.String(), true
}

// anTryAbstractDerivLinearity handles abstract linearity of ε-δ derivatives:
// `(c * f + g)' = c * L1 + L2`, `(f + g)' = L1 + L2`, `(c * f)' = c * L1`, etc.
func anTryAbstractDerivLinearity(
	used map[string]bool,
	introPrefix string,
	facts []anFact,
	conc string,
	absFns map[string]bool,
) (string, bool) {
	goalDS, goalEpsPosHyp, ok := anParseDerivGoal(conc, facts, absFns)
	if !ok {
		return "", false
	}
	// Parse all derivative hypotheses from facts.
	type anDerivHyp struct {
		spec    anDerivSpec
		hypName string
	}
	var dHyps []anDerivHyp
	for _, fct := range facts {
		if ds, _, ok := anParseDerivGoal(fct.expr, nil, absFns); ok && ds.hasOuter {
			dHyps = append(dHyps, anDerivHyp{spec: ds, hypName: fct.hypName})
		}
	}
	if len(dHyps) == 0 {
		return "", false
	}

	// Replace each `(f_i (x + h) - f_i x) / h - L_i` or `f_i (x + h)` / `f_i x`?
	// Even cleaner: substitute each hypothesis's difference quotient `Q_i(h)` (i.e. `spec.rawExpr` with `hVar -> goalDS.hVar`)!
	// Specifically, each hyp has `rawExpr = (f_i (x + h) - f_i x) / h - L_i`.
	// Extract `f_i (x + h)` and `f_i x` as atomic tokens `__anFXH_i` and `__anFX_i`,
	// verify `goalDS.rawExpr = Σ c_i * rawExpr_i` identically as rational functions in `h`!
	gStr := goalDS.rawExpr
	var hypAtoms []struct {
		fxh, fx, lim  string
		tokFXH, tokFX string
	}
	for i, dh := range dHyps {
		r := anReplaceIdent(dh.spec.rawExpr, dh.spec.hVar, goalDS.hVar)
		// Parse `(fxh - fx) / h - lim`
		fxh, fx, lim, ok := anExtractDiffQuotParts(r, goalDS.hVar)
		if !ok {
			return "", false
		}
		tFXH := fmt.Sprintf("__anFXH%d", i)
		tFX := fmt.Sprintf("__anFX%d", i)
		hypAtoms = append(hypAtoms, struct {
			fxh, fx, lim  string
			tokFXH, tokFX string
		}{fxh, fx, lim, tFXH, tFX})
		gStr = strings.ReplaceAll(gStr, fxh, tFXH)
		gStr = strings.ReplaceAll(gStr, fx, tFX)
	}
	parsedG, err := anParseExpr(gStr)
	if err != nil {
		return "", false
	}
	gNum, gDen, ok := anExprToRatFunc(parsedG)
	if !ok {
		return "", false
	}
	// Check `gNum / gDen = Σ c_i * ((tokFXH_i - tokFX_i) / h - lim_i)`!
	// Multiply both sides by `h * gDen`: `h * gNum = gDen * Σ c_i * (tokFXH_i - tokFX_i - h * lim_i)`.
	// Read off c_i from the coefficient of `tokFXH_i` in `gNum / gDen * h`!
	// Specifically, if `gDen` is a constant multiple of `h`:
	if gDen.degIn(goalDS.hVar) != 1 {
		return "", false
	}
	gDenC := gDen.coeffInVar(goalDS.hVar, 1)
	gDC, okDC := gDenC.constVal()
	if !okDC || gDC.Sign() == 0 || !gDen.coeffInVar(goalDS.hVar, 0).isZero() {
		return "", false
	}
	// Scaled numerator: `rawExpr * h = gScaled`
	gScaled := anPolyMul(gNum, anPolyConst(new(big.Rat).Inv(gDC)))

	var coeffs []*anPoly
	var usedIdx []int
	rem := gScaled
	for i, ha := range hypAtoms {
		if gScaled.degIn(ha.tokFXH) > 1 {
			return "", false
		}
		ci := gScaled.coeffInVar(ha.tokFXH, 1)
		coeffs = append(coeffs, ci)
		if !ci.isZero() {
			usedIdx = append(usedIdx, i)
			limE, err := anParseExpr(ha.lim)
			if err != nil {
				return "", false
			}
			limP, ok := anExprToPoly(limE)
			if !ok {
				return "", false
			}
			// term_i * h = tokFXH - tokFX - h * lim
			termH := anPolySub(anPolySub(anPolyVar(ha.tokFXH), anPolyVar(ha.tokFX)), anPolyMul(anPolyVar(goalDS.hVar), limP))
			rem = anPolySub(rem, anPolyMul(ci, termH))
		}
	}
	if len(usedIdx) == 0 || !rem.isZero() {
		return "", false
	}

	// Emit constructive ε-δ proof!
	k := len(usedIdx)
	var sb strings.Builder
	sb.WriteString(introPrefix)
	if goalDS.hasOuter {
		he := anFreshName(used, "h_eps")
		fmt.Fprintf(&sb, "  intro %s %s\n", goalDS.epsVar, he)
		goalEpsPosHyp = he
	}
	_ = goalEpsPosHyp

	needsSq := false
	for _, idx := range usedIdx {
		if cv, ok := coeffs[idx].constVal(); !ok || (cv.Cmp(big.NewRat(1, 1)) != 0 && cv.Cmp(big.NewRat(-1, 1)) != 0) {
			needsSq = true
			break
		}
	}
	var sqFn, apFn string
	if needsSq {
		var sqCode, apCode string
		sqFn, sqCode = anEmitSqNonnegHelper(used)
		apFn, apCode = anEmitAbsProdLtHelper(used)
		sb.WriteString(sqCode)
		sb.WriteString(apCode)
	}

	var dVars, hdPosVars, hdForallVars, epsTerms, mExprs []string
	var isUnit []bool
	for _, idx := range usedIdx {
		ci := coeffs[idx]
		cv, okC := ci.constVal()
		unit := okC && (cv.Cmp(big.NewRat(1, 1)) == 0 || cv.Cmp(big.NewRat(-1, 1)) == 0)
		isUnit = append(isUnit, unit)
		dv := anFreshName(used, "d")
		hdp := anFreshName(used, "hd_pos")
		hdf := anFreshName(used, "hd_f")
		dVars = append(dVars, dv)
		hdPosVars = append(hdPosVars, hdp)
		hdForallVars = append(hdForallVars, hdf)

		var epsI, mExpr string
		if unit {
			if k == 1 {
				epsI = goalDS.epsVar
			} else {
				epsI = fmt.Sprintf("(%s / %d)", goalDS.epsVar, k)
			}
			mExpr = "(1 : Rat)"
			fmt.Fprintf(&sb, "  obtain ⟨%s, %s, %s⟩ := %s %s (by grind)\n", dv, hdp, hdf, dHyps[idx].hypName, epsI)
		} else {
			cStr := ci.toLean()
			mExpr = fmt.Sprintf("(%s * %s + 1)", cStr, cStr)
			if k == 1 {
				epsI = fmt.Sprintf("(%s / %s)", goalDS.epsVar, mExpr)
			} else {
				epsI = fmt.Sprintf("(%s / (%d * %s))", goalDS.epsVar, k, mExpr)
			}
			hPos := anFreshName(used, "h_epos")
			fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by\n"+
				"    have := %s %s\n"+
				"    rw [Rat.lt_div_iff (by grind)]\n"+
				"    grind\n", hPos, epsI, sqFn, cStr)
			fmt.Fprintf(&sb, "  obtain ⟨%s, %s, %s⟩ := %s %s %s\n", dv, hdp, hdf, dHyps[idx].hypName, epsI, hPos)
		}
		epsTerms = append(epsTerms, epsI)
		mExprs = append(mExprs, mExpr)
	}

	// Build min expression over dVars
	minExpr := dVars[0]
	for i := 1; i < len(dVars); i++ {
		minExpr = fmt.Sprintf("(if %s < %s then %s else %s)", minExpr, dVars[i], minExpr, dVars[i])
	}
	deltaName := anFreshName(used, "anDelta")
	hdMinPos := anFreshName(used, "hd_mpos")
	splitTac := "grind"
	if len(dVars) > 1 {
		splits := make([]string, len(dVars)-1)
		for i := range splits {
			splits[i] = "split"
		}
		splitTac = strings.Join(splits, " <;> ") + " <;> grind"
	}
	fmt.Fprintf(&sb, "  let %s : Rat := %s\n", deltaName, minExpr)
	fmt.Fprintf(&sb, "  have %s : (0 : Rat) < %s := by dsimp only [%s]; %s\n", hdMinPos, deltaName, deltaName, splitTac)
	var hdLeVars []string
	for _, dv := range dVars {
		hlv := anFreshName(used, "hd_le")
		hdLeVars = append(hdLeVars, hlv)
		fmt.Fprintf(&sb, "  have %s : %s ≤ %s := by dsimp only [%s]; %s\n", hlv, deltaName, dv, deltaName, splitTac)
	}

	hhNe := anFreshName(used, "hh_ne")
	hhIn := anFreshName(used, "hh_in")
	if goalDS.hNeConj {
		fmt.Fprintf(&sb, "  refine ⟨%s, %s, fun %s ⟨%s, %s⟩ => ?_⟩\n", deltaName, hdMinPos, goalDS.hVar, hhNe, hhIn)
	} else {
		fmt.Fprintf(&sb, "  refine ⟨%s, %s, fun %s %s %s => ?_⟩\n", deltaName, hdMinPos, goalDS.hVar, hhNe, hhIn)
	}
	if u := anEmitUnpackDistHyp(used, hhIn, anDistBound{expr: goalDS.hVar, bound: deltaName, strict: goalDS.inDist.strict, form: goalDS.inDist.form, absName: goalDS.inDist.absName}); u != "" {
		sb.WriteString(u)
	}

	for j, idx := range usedIdx {
		hj := anFreshName(used, "hq")
		inJ := dHyps[idx].spec.inDist
		inArg := fmt.Sprintf("(by grind)")
		if inJ.form == anDFBracket || inJ.form == anDFBracketR {
			inArg = "⟨by grind, by grind⟩"
		} else if inJ.form == anDFAbsFn {
			inArg = fmt.Sprintf("(by dsimp only [%s]; split <;> grind)", inJ.absName)
		} else {
			inArg = "(by split <;> grind)"
		}
		if dHyps[idx].spec.hNeConj {
			fmt.Fprintf(&sb, "  have %s := %s %s ⟨%s, %s⟩\n", hj, hdForallVars[j], goalDS.hVar, hhNe, inArg)
		} else {
			fmt.Fprintf(&sb, "  have %s := %s %s %s %s\n", hj, hdForallVars[j], goalDS.hVar, hhNe, inArg)
		}
		if u := anEmitUnpackDistHyp(used, hj, anSubstDistBound(dHyps[idx].spec.outDist, dHyps[idx].spec.epsVar, epsTerms[j], dHyps[idx].spec.hVar, goalDS.hVar)); u != "" {
			sb.WriteString(u)
		}
		if !isUnit[j] {
			cStr := coeffs[idx].toLean()
			mExpr := mExprs[j]
			dExpr := anReplaceIdent(dHyps[idx].spec.rawExpr, dHyps[idx].spec.hVar, goalDS.hVar)
			hcb := anFreshName(used, "hcb")
			hpr := anFreshName(used, "hpr")
			hsimp := anFreshName(used, "hsimp")
			fmt.Fprintf(&sb, "  have %s : -(%s) ≤ %s ∧ %s ≤ %s := by\n"+
				"    have := %s (%s - 1)\n"+
				"    have := %s (%s + 1)\n"+
				"    grind\n", hcb, mExpr, cStr, cStr, mExpr, sqFn, cStr, sqFn, cStr)
			fmt.Fprintf(&sb, "  have %s : -(%s * %s) < (%s) * (%s) ∧ (%s) * (%s) < %s * %s := %s (%s) %s (%s) %s (by have := %s %s; grind) (by grind) (by grind) %s.1 %s.2\n",
				hpr, epsTerms[j], mExpr, dExpr, cStr, dExpr, cStr, epsTerms[j], mExpr,
				apFn, dExpr, epsTerms[j], cStr, mExpr, sqFn, cStr, hcb, hcb)
			if k == 1 {
				fmt.Fprintf(&sb, "  have %s : %s * %s = %s := by\n"+
					"    have := %s %s\n"+
					"    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]\n",
					hsimp, epsTerms[j], mExpr, goalDS.epsVar, sqFn, cStr)
			} else {
				fmt.Fprintf(&sb, "  have %s : %s * %s = %s / %d := by\n"+
					"    have := %s %s\n"+
					"    have hinv1 := Rat.mul_inv_cancel (%d * %s) (by grind)\n"+
					"    have hinv2 := Rat.mul_inv_cancel (%d : Rat) (by grind)\n"+
					"    simp only [Rat.div_def]; grind\n",
					hsimp, epsTerms[j], mExpr, goalDS.epsVar, k, sqFn, cStr, k, mExpr, k)
			}
		}
	}

	// Prove algebraic identity `goalDS.rawExpr = Σ c_i * rawExpr_i` via `simp only [Rat.div_def]; grind`
	var linTerms []string
	for _, idx := range usedIdx {
		cStr := coeffs[idx].toLean()
		dExpr := anReplaceIdent(dHyps[idx].spec.rawExpr, dHyps[idx].spec.hVar, goalDS.hVar)
		linTerms = append(linTerms, fmt.Sprintf("(%s) * (%s)", cStr, dExpr))
	}
	hLin := anFreshName(used, "hlin")
	hLo := anFreshName(used, "h_lo")
	hHi := anFreshName(used, "h_hi")
	fmt.Fprintf(&sb, "  have %s : %s = %s := by simp only [Rat.div_def]; grind\n", hLin, goalDS.rawExpr, strings.Join(linTerms, " + "))
	op := "<"
	if !goalDS.outDist.strict {
		op = "≤"
	}
	fmt.Fprintf(&sb, "  have %s : -(%s) %s %s := by rw [%s]; grind\n", hLo, goalDS.epsVar, op, goalDS.rawExpr, hLin)
	fmt.Fprintf(&sb, "  have %s : %s %s %s := by rw [%s]; grind\n", hHi, goalDS.rawExpr, op, goalDS.epsVar, hLin)
	fmt.Fprintf(&sb, "  %s\n", anEmitDistGoal(goalDS.outDist, hLo, hHi))
	return sb.String(), true
}

func anExtractDiffQuotParts(raw, hVar string) (fxh, fx, lim string, ok bool) {
	// Parse `(fxh - fx) / h - lim`
	lhs, rhs, ok := anSplitSimpleDiff(raw)
	if !ok {
		return "", "", "", false
	}
	// lhs should be `(fxh - fx) / h`
	slashIdx := anFindTopRune(lhs, '/')
	if slashIdx <= 0 {
		return "", "", "", false
	}
	numStr := anStripOuterParens(lhs[:slashIdx])
	denStr := anStripOuterParens(lhs[slashIdx+1:])
	if denStr != hVar {
		return "", "", "", false
	}
	a, b, ok := anSplitSimpleDiff(numStr)
	if !ok {
		return "", "", "", false
	}
	return a, b, rhs, true
}

// anTryRatConvexity handles strict and non-strict midpoint convexity and t-convexity
// for convex Rat polynomials (quadratic, quartic, etc.) via exact (x - y)^2 factoring
// and rational square-completion SOS!
func anTryRatConvexity(
	used map[string]bool,
	introPrefix string,
	varTypes map[string]string,
	facts []anFact,
	conc string,
) (string, bool) {
	c, ok := anParseCmp(conc)
	if !ok {
		return "", false
	}
	lhsStr, rhsStr, strict, ok := anNormCmpLtLe(c)
	if !ok {
		return "", false
	}
	lhsE, err1 := anParseExpr(lhsStr)
	rhsE, err2 := anParseExpr(rhsStr)
	if err1 != nil || err2 != nil {
		return "", false
	}
	lhsP, ok1 := anExprToPoly(lhsE)
	rhsP, ok2 := anExprToPoly(rhsE)
	if !ok1 || !ok2 {
		return "", false
	}
	diff := anPolySub(rhsP, lhsP)
	if diff.isZero() {
		if strict {
			return "", false
		}
		return introPrefix + "  grind\n", true
	}

	// Collect all Rat variables in diff
	varSet := map[string]bool{}
	for k := range diff.terms {
		for v := range anParseMonomKey(k) {
			varSet[v] = true
		}
	}
	var vars []string
	for v := range varSet {
		vars = append(vars, v)
	}
	sort.Strings(vars)

	// Check for strict `x ≠ y` hypothesis in facts
	nePair := [2]string{}
	neHyp := ""
	for _, f := range facts {
		if fc, ok := anParseCmp(f.expr); ok && fc.op == "≠" {
			l, r := anStripOuterParens(fc.lhs), anStripOuterParens(fc.rhs)
			if varSet[l] && varSet[r] {
				nePair = [2]string{l, r}
				neHyp = f.hypName
				break
			}
		}
	}

	// Try to factor out `(x - y)^2` for a pair (x, y) of variables in diff!
	// Substitute `x = y + d` (so `d = x - y`), check divisibility by `d^2`!
	var pairs [][2]string
	if nePair[0] != "" {
		pairs = append(pairs, nePair)
	}
	for i := 0; i < len(vars); i++ {
		for j := i + 1; j < len(vars); j++ {
			if vars[i] == nePair[0] && vars[j] == nePair[1] {
				continue
			}
			pairs = append(pairs, [2]string{vars[i], vars[j]})
		}
	}

	for _, pr := range pairs {
		x, y := pr[0], pr[1]
		dVar := "__anD"
		shifted := diff.substVar(x, anPolyAdd(anPolyVar(y), anPolyVar(dVar)))
		quot, ok := shifted.divByVarPow(dVar, 2)
		if !ok {
			continue
		}
		// Substitute dVar back to `x - y` to get Q(x, y, ...):
		Q := quot.substVar(dVar, anPolySub(anPolyVar(x), anPolyVar(y)))

		// Check if Q is a positive constant (e.g. quadratic midpoint convexity: Q = 1/4 or a/4)
		if cv, ok := Q.constVal(); ok {
			if cv.Sign() <= 0 {
				return "", false
			}
			if strict && (neHyp == "" || !(x == nePair[0] && y == nePair[1])) {
				return "", false
			}
			sqFn, sqCode := anEmitSqNonnegHelper(used)
			var sb strings.Builder
			sb.WriteString(introPrefix)
			sb.WriteString(sqCode)
			if strict {
				fmt.Fprintf(&sb, "  have hsq_pos : (0 : Rat) < (%s - %s) * (%s - %s) := by\n"+
					"    by_cases h0 : 0 < %s - %s\n"+
					"    · exact Rat.mul_pos h0 h0\n"+
					"    · have h1 : 0 < -(%s - %s) := by grind\n"+
					"      have := Rat.mul_pos h1 h1; grind\n",
					x, y, x, y, x, y, x, y)
				fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = %s * ((%s - %s) * (%s - %s)) := by simp only [Rat.div_def]; grind\n",
					rhsStr, lhsStr, anFormatRatLean(cv), x, y, x, y)
				sb.WriteString("  grind\n")
			} else {
				fmt.Fprintf(&sb, "  have hsq := %s (%s - %s)\n", sqFn, x, y)
				fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = %s * ((%s - %s) * (%s - %s)) := by simp only [Rat.div_def]; grind\n",
					rhsStr, lhsStr, anFormatRatLean(cv), x, y, x, y)
				sb.WriteString("  grind\n")
			}
			return sb.String(), true
		}

		// Check if Q is a positive-definite or PSD quadratic in (x, y):
		// Q = c20 * x^2 + c11 * x * y + c02 * y^2 + c00 (e.g. quartic midpoint convexity: (7*x^2 + 10*x*y + 7*y^2)/16)!
		if sosTerms, strictPD, ok := anCompleteSquare2D(Q, x, y); ok {
			if strict && (!strictPD || neHyp == "" || !(x == nePair[0] && y == nePair[1])) {
				return "", false
			}
			sqFn, sqCode := anEmitSqNonnegHelper(used)
			var sb strings.Builder
			sb.WriteString(introPrefix)
			sb.WriteString(sqCode)
			var sumParts []string
			for idx, st := range sosTerms {
				hs := anFreshName(used, fmt.Sprintf("hsos_%d", idx))
				fmt.Fprintf(&sb, "  have %s : (0 : Rat) ≤ (%s) * (%s) := %s (%s)\n", hs, st.expr, st.expr, sqFn, st.expr)
				sumParts = append(sumParts, fmt.Sprintf("%s * ((%s) * (%s))", anFormatRatLean(st.coeff), st.expr, st.expr))
			}
			if strict {
				// For strict PD: (x - y)^2 > 0 AND at least one of x, y is nonzero (since x ≠ y)!
				// In fact, `sosTerms` is `a*(x + r*y)^2 + b*y^2` with `a > 0, b > 0`:
				// If `y = 0`, then `x ≠ 0` so `(x + r*y)^2 = x^2 > 0`; if `y ≠ 0`, then `y^2 > 0`!
				fmt.Fprintf(&sb, "  have hd_pos : (0 : Rat) < (%s - %s) * (%s - %s) := by\n"+
					"    by_cases h0 : 0 < %s - %s\n"+
					"    · exact Rat.mul_pos h0 h0\n"+
					"    · have h1 : 0 < -(%s - %s) := by grind\n"+
					"      have := Rat.mul_pos h1 h1; grind\n",
					x, y, x, y, x, y, x, y)
				fmt.Fprintf(&sb, "  have hQ_pos : (0 : Rat) < %s := by\n"+
					"    by_cases hy : %s = 0\n"+
					"    · have hx : %s ≠ 0 := by grind\n"+
					"      have hx2 : (0 : Rat) < %s * %s := by\n"+
					"        by_cases h0 : 0 < %s\n"+
					"        · exact Rat.mul_pos h0 h0\n"+
					"        · have h1 : 0 < -%s := by grind\n"+
					"          have := Rat.mul_pos h1 h1; grind\n"+
					"      subst hy; grind\n"+
					"    · have hy2 : (0 : Rat) < %s * %s := by\n"+
					"        by_cases h0 : 0 < %s\n"+
					"        · exact Rat.mul_pos h0 h0\n"+
					"        · have h1 : 0 < -%s := by grind\n"+
					"          have := Rat.mul_pos h1 h1; grind\n"+
					"      grind\n",
					strings.Join(sumParts, " + "), y, x, x, x, x, x, y, y, y, y)
				fmt.Fprintf(&sb, "  have hprod_pos := Rat.mul_pos hd_pos hQ_pos\n")
				fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = ((%s - %s) * (%s - %s)) * (%s) := by simp only [Rat.div_def]; grind\n",
					rhsStr, lhsStr, x, y, x, y, strings.Join(sumParts, " + "))
				sb.WriteString("  grind\n")
			} else {
				fmt.Fprintf(&sb, "  have hd_nn := %s (%s - %s)\n", sqFn, x, y)
				fmt.Fprintf(&sb, "  have hprod_nn := Rat.mul_nonneg hd_nn (by grind : (0 : Rat) ≤ %s)\n", strings.Join(sumParts, " + "))
				fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = ((%s - %s) * (%s - %s)) * (%s) := by simp only [Rat.div_def]; grind\n",
					rhsStr, lhsStr, x, y, x, y, strings.Join(sumParts, " + "))
				sb.WriteString("  grind\n")
			}
			return sb.String(), true
		}

		// Check if Q = t * (1 - t) * c (t-convexity for quadratic with 0 ≤ t ≤ 1)!
		if !strict {
			for _, tv := range vars {
				if tv == x || tv == y {
					continue
				}
				// Check 0 ≤ tv and tv ≤ 1 in facts
				has0Le, hasLe1 := false, false
				for _, f := range facts {
					if fc, ok := anParseCmp(f.expr); ok {
						fl, fr, st, ok := anNormCmpLtLe(fc)
						if ok && !st && strings.TrimSpace(fl) == "0" && anStripOuterParens(fr) == tv {
							has0Le = true
						}
						if ok && !st && anStripOuterParens(fl) == tv && strings.TrimSpace(fr) == "1" {
							hasLe1 = true
						}
					}
				}
				if !has0Le || !hasLe1 {
					continue
				}
				// Check if Q = c * tv * (1 - tv)
				q1, ok := Q.divByVarPow(tv, 1)
				if !ok {
					continue
				}
				// q1 should be c * (1 - tv) = c - c * tv
				c0, ok0 := q1.coeffInVar(tv, 0).constVal()
				c1, ok1 := q1.coeffInVar(tv, 1).constVal()
				if ok0 && ok1 && q1.degIn(tv) == 1 && c0.Sign() > 0 && new(big.Rat).Add(c0, c1).Sign() == 0 {
					sqFn, sqCode := anEmitSqNonnegHelper(used)
					var sb strings.Builder
					sb.WriteString(introPrefix)
					sb.WriteString(sqCode)
					fmt.Fprintf(&sb, "  have ht_nn : (0 : Rat) ≤ %s * (1 - %s) := Rat.mul_nonneg (by grind) (by grind)\n", tv, tv)
					fmt.Fprintf(&sb, "  have hd_nn := %s (%s - %s)\n", sqFn, x, y)
					fmt.Fprintf(&sb, "  have hprod := Rat.mul_nonneg ht_nn hd_nn\n")
					fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = %s * ((%s * (1 - %s)) * ((%s - %s) * (%s - %s))) := by (try simp only [Rat.div_def]); grind\n",
						rhsStr, lhsStr, anFormatRatLean(c0), tv, tv, x, y, x, y)
					sb.WriteString("  grind\n")
					return sb.String(), true
				}
			}
		}
	}

	_ = varTypes
	return "", false
}

type anSOSTerm struct {
	coeff *big.Rat
	expr  string
}

// anCompleteSquare2D completes the square on a homogeneous quadratic `a*x^2 + b*x*y + c*y^2`.
func anCompleteSquare2D(Q *anPoly, x, y string) ([]anSOSTerm, bool, bool) {
	// Ensure Q only involves x and y and is homogeneous of degree 2
	a := big.NewRat(0, 1)
	b := big.NewRat(0, 1)
	c := big.NewRat(0, 1)
	for k, coeff := range Q.terms {
		m := anParseMonomKey(k)
		if len(m) == 0 {
			return nil, false, false
		}
		tot := 0
		for v, e := range m {
			if v != x && v != y {
				return nil, false, false
			}
			tot += e
		}
		if tot != 2 {
			return nil, false, false
		}
		switch {
		case m[x] == 2:
			a.Add(a, coeff)
		case m[x] == 1 && m[y] == 1:
			b.Add(b, coeff)
		case m[y] == 2:
			c.Add(c, coeff)
		}
	}
	if a.Sign() <= 0 {
		return nil, false, false
	}
	// a*(x + (b/(2a))*y)^2 + (c - b^2/(4a))*y^2
	twoA := new(big.Rat).Mul(big.NewRat(2, 1), a)
	r := new(big.Rat).Quo(b, twoA)
	fourA := new(big.Rat).Mul(big.NewRat(4, 1), a)
	b2 := new(big.Rat).Mul(b, b)
	remC := new(big.Rat).Sub(c, new(big.Rat).Quo(b2, fourA))
	if remC.Sign() < 0 {
		return nil, false, false
	}
	var terms []anSOSTerm
	if r.Sign() == 0 {
		terms = append(terms, anSOSTerm{coeff: a, expr: x})
	} else {
		terms = append(terms, anSOSTerm{coeff: a, expr: fmt.Sprintf("%s + %s * %s", x, anFormatRatLean(r), y)})
	}
	strictPD := false
	if remC.Sign() > 0 {
		terms = append(terms, anSOSTerm{coeff: remC, expr: y})
		strictPD = true
	}
	return terms, strictPD, true
}

// ============================================================================
// Section 7: Frontier 3 — Exact Complex Q(i) & Gaussian Z[i] Algebra
// ============================================================================

// anSynthHoistedComplex handles statements with leading `structure`/`def` declarations
// (via SplitStatementLeadingDecls), such as `ComplexQ` or `GaussInt`.
func anSynthHoistedComplex(decls []string, body string) (string, bool) {
	// Parse structure names and def names from decls.
	structNames := map[string]bool{}
	var defNames []string
	for _, d := range decls {
		dt := strings.TrimSpace(d)
		if strings.HasPrefix(dt, "structure ") {
			fields := strings.Fields(dt)
			if len(fields) >= 2 && (strings.Contains(dt, "Rat") || strings.Contains(dt, "Int")) {
				structNames[fields[1]] = true
			}
		} else if strings.HasPrefix(dt, "def ") {
			fields := strings.Fields(dt)
			if len(fields) >= 2 {
				defNames = append(defNames, fields[1])
			}
		}
	}
	if len(structNames) == 0 {
		return "", false
	}

	lets, restBody := anStripLeadingLets(body)
	var letNames []string
	for _, ld := range lets {
		letNames = append(letNames, ld.name)
	}

	used := anCollectIdents(restBody)
	binders, hyps, conc := anPeelPrefix(restBody)
	c, ok := anParseCmp(conc)
	if !ok || c.op != "=" {
		return "", false
	}

	var introNames []string
	var structVars []string
	for _, b := range binders {
		for _, nm := range b.names {
			introNames = append(introNames, nm)
			if structNames[b.typ] {
				structVars = append(structVars, nm)
			}
		}
	}
	for range hyps {
		introNames = append(introNames, anFreshName(used, "h"))
	}
	if len(structVars) == 0 {
		return "", false
	}

	var sb strings.Builder
	if len(letNames) > 0 {
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(letNames, " "))
	}
	if len(introNames) > 0 {
		fmt.Fprintf(&sb, "  intro %s\n", strings.Join(introNames, " "))
	}
	for _, sv := range structVars {
		fmt.Fprintf(&sb, "  cases %s\n", sv)
	}
	if len(letNames) > 0 {
		fmt.Fprintf(&sb, "  dsimp only [%s]\n", strings.Join(letNames, ", "))
	}
	if len(defNames) > 0 {
		fmt.Fprintf(&sb, "  simp only [%s]\n", strings.Join(defNames, ", "))
	}
	sb.WriteString("  first | grind | (congr 1 <;> grind)\n")
	return sb.String(), true
}

// anSynthScalarComplex handles scalar-component and tuple-encoded Complex Q(i) and
// Gaussian Z[i] identities, complex reciprocals, and SOS inequalities (Cauchy-Schwarz).
func anSynthScalarComplex(stmt string) (string, bool) {
	used := anCollectIdents(stmt)
	binders, hyps, conc := anPeelPrefix(stmt)
	if len(binders) == 0 {
		return "", false
	}

	var introNames []string
	varTypes := map[string]string{}
	allIntOrRat := true
	hasRat := false
	for _, b := range binders {
		if b.typ != "Rat" && b.typ != "Int" {
			allIntOrRat = false
		}
		if b.typ == "Rat" {
			hasRat = true
		}
		for _, nm := range b.names {
			introNames = append(introNames, nm)
			varTypes[nm] = b.typ
		}
	}
	if !allIntOrRat {
		return "", false
	}

	var hypNames []string
	for range hyps {
		hn := anFreshName(used, "h")
		hypNames = append(hypNames, hn)
		introNames = append(introNames, hn)
	}

	introPrefix := fmt.Sprintf("  intro %s\n", strings.Join(introNames, " "))

	// Split conjunctive conclusion `P1 ∧ P2 ...`
	conjParts := anSplitTopAnd(conc)

	// ---- Case 1: Complex Reciprocal / Rational Identities with `a ≠ 0 ∨ b ≠ 0` or `a^2 + b^2 ≠ 0` ----
	if hasRat && strings.Contains(conc, "/") {
		if proof, ok := anTryComplexReciprocal(used, introPrefix, hyps, hypNames, conjParts); ok {
			return proof, true
		}
	}

	// ---- Case 2: Tuple equality `(e1, e2) = (f1, f2)` ----
	if len(conjParts) == 1 {
		if c, ok := anParseCmp(conjParts[0]); ok && c.op == "=" {
			lPair, okL := anSplitTuple2(c.lhs)
			rPair, okR := anSplitTuple2(c.rhs)
			if okL && okR {
				if anVerifyPolyEq(lPair[0], rPair[0]) && anVerifyPolyEq(lPair[1], rPair[1]) {
					return introPrefix + "  apply Prod.ext <;> grind\n", true
				}
				return "", false
			}
		}
	}

	// ---- Case 3: Pure Polynomial Identities (single or conjunctive) over Int / Rat ----
	allEq := true
	for _, cp := range conjParts {
		c, ok := anParseCmp(cp)
		if !ok || c.op != "=" {
			allEq = false
			break
		}
		if !anVerifyPolyEq(c.lhs, c.rhs) {
			allEq = false
			break
		}
	}
	if allEq && len(conjParts) > 0 {
		if len(conjParts) == 1 {
			return introPrefix + "  grind\n", true
		}
		var sb strings.Builder
		sb.WriteString(introPrefix)
		for i := 0; i < len(conjParts)-1; i++ {
			sb.WriteString("  constructor\n  · grind\n")
		}
		sb.WriteString("  grind\n")
		return sb.String(), true
	}

	// ---- Case 4: Complex / Gaussian Inequalities (Cauchy-Schwarz, norm non-negativity) ----
	if len(conjParts) == 1 {
		if c, ok := anParseCmp(conjParts[0]); ok {
			lhsStr, rhsStr, strict, ok := anNormCmpLtLe(c)
			if ok && !strict {
				lhsE, err1 := anParseExpr(lhsStr)
				rhsE, err2 := anParseExpr(rhsStr)
				if err1 == nil && err2 == nil {
					lhsP, ok1 := anExprToPoly(lhsE)
					rhsP, ok2 := anExprToPoly(rhsE)
					if ok1 && ok2 {
						diff := anPolySub(rhsP, lhsP)
						if diff.isZero() {
							return introPrefix + "  grind\n", true
						}
						// Try recognizing `diff` as a sum of squares of linear/bilinear expressions!
						if sqExprs, ok := anDecomposeSimpleSOS(diff); ok {
							var sb strings.Builder
							sb.WriteString(introPrefix)
							if hasRat {
								sqFn, sqCode := anEmitSqNonnegHelper(used)
								sb.WriteString(sqCode)
								var sumTerms []string
								for i, se := range sqExprs {
									hn := anFreshName(used, fmt.Sprintf("hsq_%d", i))
									fmt.Fprintf(&sb, "  have %s : (0 : Rat) ≤ (%s) * (%s) := %s (%s)\n", hn, se.expr, se.expr, sqFn, se.expr)
									sumTerms = append(sumTerms, fmt.Sprintf("%s * ((%s) * (%s))", anFormatRatLean(se.coeff), se.expr, se.expr))
								}
								fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = %s := by grind\n", rhsStr, lhsStr, strings.Join(sumTerms, " + "))
								sb.WriteString("  grind\n")
							} else {
								// Int SOS
								var sumTerms []string
								for i, se := range sqExprs {
									if se.coeff.Denom().Cmp(big.NewInt(1)) != 0 {
										return "", false
									}
									hn := anFreshName(used, fmt.Sprintf("hsq_%d", i))
									fmt.Fprintf(&sb, "  have %s : (0 : Int) ≤ (%s) * (%s) := Int.mul_self_nonneg (%s)\n", hn, se.expr, se.expr, se.expr)
									sumTerms = append(sumTerms, fmt.Sprintf("(%s : Int) * ((%s) * (%s))", se.coeff.Num().String(), se.expr, se.expr))
								}
								fmt.Fprintf(&sb, "  have hdiff : (%s) - (%s) = %s := by grind\n", rhsStr, lhsStr, strings.Join(sumTerms, " + "))
								sb.WriteString("  grind\n")
							}
							return sb.String(), true
						}
					}
				}
			}
		}
	}

	return "", false
}

func anSplitTuple2(s string) ([2]string, bool) {
	s = strings.TrimSpace(s)
	if len(s) < 3 || s[0] != '(' || s[len(s)-1] != ')' {
		return [2]string{}, false
	}
	inner := s[1 : len(s)-1]
	commaIdx := anFindTopRune(inner, ',')
	if commaIdx < 0 {
		return [2]string{}, false
	}
	a := strings.TrimSpace(inner[:commaIdx])
	b := strings.TrimSpace(inner[commaIdx+1:])
	if a == "" || b == "" || anFindTopRune(b, ',') >= 0 {
		return [2]string{}, false
	}
	return [2]string{a, b}, true
}

func anVerifyPolyEq(lhsStr, rhsStr string) bool {
	lE, err1 := anParseExpr(lhsStr)
	rE, err2 := anParseExpr(rhsStr)
	if err1 != nil || err2 != nil {
		return false
	}
	lP, ok1 := anExprToPoly(lE)
	rP, ok2 := anExprToPoly(rE)
	if !ok1 || !ok2 {
		return false
	}
	return anPolySub(lP, rP).isZero()
}

// anDecomposeSimpleSOS recognizes polynomials that are:
//  1. A single square `c * P^2` (e.g. Cauchy-Schwarz `(a*d - b*c)^2`), OR
//  2. A sum of pure squares `Σ c_i * v_i^2` (e.g. `a^2 + b^2`, `a^2 + b^2 + c^2`).
func anDecomposeSimpleSOS(p *anPoly) ([]anSOSTerm, bool) {
	// Check 1: sum of pure even-power monomials with positive coefficients
	allPureSq := true
	var pureTerms []anSOSTerm
	var keys []string
	for k := range p.terms {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		c := p.terms[k]
		if c.Sign() <= 0 {
			allPureSq = false
			break
		}
		m := anParseMonomKey(k)
		var halfFactors []string
		var mVars []string
		for v := range m {
			mVars = append(mVars, v)
		}
		sort.Strings(mVars)
		for _, v := range mVars {
			if m[v]%2 != 0 {
				allPureSq = false
				break
			}
			half := m[v] / 2
			if half == 1 {
				halfFactors = append(halfFactors, v)
			} else {
				halfFactors = append(halfFactors, fmt.Sprintf("%s ^ %d", v, half))
			}
		}
		if !allPureSq {
			break
		}
		expr := "1"
		if len(halfFactors) > 0 {
			expr = strings.Join(halfFactors, " * ")
		}
		pureTerms = append(pureTerms, anSOSTerm{coeff: c, expr: expr})
	}
	if allPureSq && len(pureTerms) > 0 {
		return pureTerms, true
	}

	// Check 2: exact perfect square `c * (t1 + t2)^2` (covers Cauchy-Schwarz `(a*d - b*c)^2`, `(a - b)^2`, etc.)
	// Find monomials that are pure squares (all exponents even) and positive!
	if len(p.terms) == 3 {
		var sqKeys []string
		var crossKey string
		for _, k := range keys {
			m := anParseMonomKey(k)
			even := true
			for _, e := range m {
				if e%2 != 0 {
					even = false
					break
				}
			}
			if even && p.terms[k].Sign() > 0 {
				sqKeys = append(sqKeys, k)
			} else {
				crossKey = k
			}
		}
		if len(sqKeys) == 2 && crossKey != "" {
			c1 := p.terms[sqKeys[0]]
			c2 := p.terms[sqKeys[1]]
			cc := p.terms[crossKey]
			// Check if `c1` and `c2` have rational square roots (or `c2/c1` is a rational square)
			// Try factoring out `c1`: `c1 * (m1 ± r * m2)^2` where `r^2 = c2 / c1` and `±2*c1*r = cc`!
			ratio := new(big.Rat).Quo(c2, c1)
			if r, ok := anRatSqrt(ratio); ok {
				// Check cross term!
				m1 := anHalfMonom(sqKeys[0])
				m2 := anHalfMonom(sqKeys[1])
				if anMulMonomKey(m1, m2) == crossKey {
					twoC1R := new(big.Rat).Mul(big.NewRat(2, 1), new(big.Rat).Mul(c1, r))
					if cc.Cmp(twoC1R) == 0 {
						p1 := &anPoly{terms: map[string]*big.Rat{m1: big.NewRat(1, 1)}}
						p2 := &anPoly{terms: map[string]*big.Rat{m2: r}}
						return []anSOSTerm{{coeff: c1, expr: anPolyAdd(p1, p2).toLean()}}, true
					}
					if cc.Cmp(new(big.Rat).Neg(twoC1R)) == 0 {
						p1 := &anPoly{terms: map[string]*big.Rat{m1: big.NewRat(1, 1)}}
						p2 := &anPoly{terms: map[string]*big.Rat{m2: new(big.Rat).Neg(r)}}
						return []anSOSTerm{{coeff: c1, expr: anPolyAdd(p1, p2).toLean()}}, true
					}
				}
			}
		}
	}

	return nil, false
}

func anHalfMonom(key string) string {
	m := anParseMonomKey(key)
	for v := range m {
		m[v] /= 2
	}
	return anFormatMonomKey(m)
}

func anRatSqrt(r *big.Rat) (*big.Rat, bool) {
	if r.Sign() < 0 {
		return nil, false
	}
	sn := new(big.Int).Sqrt(r.Num())
	sd := new(big.Int).Sqrt(r.Denom())
	if new(big.Int).Mul(sn, sn).Cmp(r.Num()) != 0 || new(big.Int).Mul(sd, sd).Cmp(r.Denom()) != 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(sn, sd), true
}

func anTryComplexReciprocal(
	used map[string]bool,
	introPrefix string,
	hyps []string,
	hypNames []string,
	conjParts []string,
) (string, bool) {
	// Verify every conjunct is a rational identity `LHS = RHS` (via exact cleared-denominator polynomial equality)
	// AND collect all denominators; verify each denominator is guaranteed non-zero from hyps!
	var denoms []*anPoly
	for _, cp := range conjParts {
		c, ok := anParseCmp(cp)
		if !ok || c.op != "=" {
			return "", false
		}
		lE, err1 := anParseExpr(c.lhs)
		rE, err2 := anParseExpr(c.rhs)
		if err1 != nil || err2 != nil {
			return "", false
		}
		ln, ld, ok1 := anExprToRatFunc(lE)
		rn, rd, ok2 := anExprToRatFunc(rE)
		if !ok1 || !ok2 {
			return "", false
		}
		// Exact rational identity check: ln * rd - rn * ld == 0
		if !anPolySub(anPolyMul(ln, rd), anPolyMul(rn, ld)).isZero() {
			return "", false
		}
		if _, isC := ld.constVal(); !isC {
			denoms = append(denoms, ld)
		}
		if _, isC := rd.constVal(); !isC {
			denoms = append(denoms, rd)
		}
	}
	if len(denoms) == 0 {
		return "", false
	}

	// Find a hypothesis of form `a ≠ 0 ∨ b ≠ 0` or `a^2 + b^2 ≠ 0` or `0 < a^2 + b^2`.
	var orVars [2]string
	var orHypName string
	var directNzExpr string
	for i, h := range hyps {
		orParts := anSplitTopOr(h)
		if len(orParts) == 2 {
			c1, ok1 := anParseCmp(orParts[0])
			c2, ok2 := anParseCmp(orParts[1])
			if ok1 && ok2 && c1.op == "≠" && c2.op == "≠" {
				v1 := anExtractVarNeZero(c1)
				v2 := anExtractVarNeZero(c2)
				if v1 != "" && v2 != "" {
					orVars = [2]string{v1, v2}
					orHypName = hypNames[i]
					break
				}
			}
		}
		if c, ok := anParseCmp(h); ok && (c.op == "≠" || c.op == "<" || c.op == ">") {
			if c.op == "≠" && strings.TrimSpace(c.rhs) == "0" {
				directNzExpr = anStripOuterParens(c.lhs)
			} else if c.op == "<" && strings.TrimSpace(c.lhs) == "0" {
				directNzExpr = anStripOuterParens(c.rhs)
			} else if c.op == ">" && strings.TrimSpace(c.rhs) == "0" {
				directNzExpr = anStripOuterParens(c.lhs)
			}
		}
	}

	// Soundness check: verify every denominator divides a power of `a^2 + b^2` (or `directNzExpr`)!
	var normPoly *anPoly
	var normExpr string
	if orHypName != "" {
		a, b := orVars[0], orVars[1]
		normPoly = anPolyAdd(anPolyPow(anPolyVar(a), 2), anPolyPow(anPolyVar(b), 2))
		normExpr = fmt.Sprintf("(%s ^ 2 + %s ^ 2)", a, b)
	} else if directNzExpr != "" {
		de, err := anParseExpr(directNzExpr)
		if err != nil {
			return "", false
		}
		dp, ok := anExprToPoly(de)
		if !ok {
			return "", false
		}
		normPoly = dp
		normExpr = "(" + directNzExpr + ")"
	} else {
		return "", false
	}

	// Check each denominator equals c * normPoly^k for some nonzero constant c and k ∈ {1, 2}!
	normPoly2 := anPolyMul(normPoly, normPoly)
	for _, d := range denoms {
		if !anIsConstMultiple(d, normPoly) && !anIsConstMultiple(d, normPoly2) {
			return "", false
		}
	}

	var sb strings.Builder
	sb.WriteString(introPrefix)
	hDenNz := anFreshName(used, "hden_nz")
	if orHypName != "" {
		a, b := orVars[0], orVars[1]
		sqFn, sqCode := anEmitSqNonnegHelper(used)
		sb.WriteString(sqCode)
		fmt.Fprintf(&sb, `  have %s : %s ≠ 0 := by
    have ha2 : (0 : Rat) ≤ %s ^ 2 := by have := %s %s; grind
    have hb2 : (0 : Rat) ≤ %s ^ 2 := by have := %s %s; grind
    rcases %s with ha | hb
    · have : (0 : Rat) < %s ^ 2 := by
        by_cases h0 : 0 < %s
        · have := Rat.mul_pos h0 h0; grind
        · have h1 : 0 < -%s := by grind
          have := Rat.mul_pos h1 h1; grind
      grind
    · have : (0 : Rat) < %s ^ 2 := by
        by_cases h0 : 0 < %s
        · have := Rat.mul_pos h0 h0; grind
        · have h1 : 0 < -%s := by grind
          have := Rat.mul_pos h1 h1; grind
      grind
`, hDenNz, normExpr, a, sqFn, a, b, sqFn, b, orHypName, a, a, a, b, b, b)
	} else {
		fmt.Fprintf(&sb, "  have %s : %s ≠ 0 := by grind\n", hDenNz, normExpr)
	}
	hInv := anFreshName(used, "hinv")
	fmt.Fprintf(&sb, "  have %s : %s * %s⁻¹ = 1 := Rat.mul_inv_cancel _ %s\n", hInv, normExpr, normExpr, hDenNz)

	if len(conjParts) == 1 {
		sb.WriteString("  simp only [Rat.div_def]\n  grind\n")
	} else {
		for i := 0; i < len(conjParts)-1; i++ {
			sb.WriteString("  constructor\n  · simp only [Rat.div_def]; grind\n")
		}
		sb.WriteString("  simp only [Rat.div_def]; grind\n")
	}
	return sb.String(), true
}

func anExtractVarNeZero(c anCmp) string {
	if c.op != "≠" {
		return ""
	}
	if strings.TrimSpace(c.rhs) == "0" {
		return anStripOuterParens(c.lhs)
	}
	if strings.TrimSpace(c.lhs) == "0" {
		return anStripOuterParens(c.rhs)
	}
	return ""
}

func anIsConstMultiple(a, b *anPoly) bool {
	if len(a.terms) != len(b.terms) || len(a.terms) == 0 {
		return false
	}
	var ratio *big.Rat
	for k, ca := range a.terms {
		cb, ok := b.terms[k]
		if !ok || cb.Sign() == 0 {
			return false
		}
		r := new(big.Rat).Quo(ca, cb)
		if ratio == nil {
			ratio = r
		} else if ratio.Cmp(r) != 0 {
			return false
		}
	}
	return ratio != nil && ratio.Sign() != 0
}

// ============================================================================
// Section 8: Frontier 4 — Exact `BitVec w` Hardware & Modular Bitwise Algebra
// ============================================================================

type anBvStmt struct {
	binders  []anBinder
	hyps     []string
	lets     []anLetDef
	conc     string
	bvVars   []string
	natVars  []string
	polyWVar string // non-empty if `(w : Nat)` is a polymorphic width binder
	fixedW   int    // > 0 if concrete `BitVec 8/16/32/64/...`
}

func anSynthBitVec(stmt string) (string, bool) {
	used := anCollectIdents(stmt)
	binders, hyps, concRaw := anPeelPrefix(stmt)
	if len(binders) == 0 {
		return "", false
	}

	// Strip optional leading `let ...` inside the conclusion (e.g., XOR-swap!)
	concLets, conc := anStripLeadingLets(anStripOuterParens(concRaw))

	st := anBvStmt{
		binders: binders,
		hyps:    hyps,
		lets:    concLets,
		conc:    conc,
	}

	var introNames []string
	for _, b := range binders {
		t := strings.TrimSpace(b.typ)
		for _, nm := range b.names {
			introNames = append(introNames, nm)
			if t == "Nat" {
				st.natVars = append(st.natVars, nm)
			} else if strings.HasPrefix(t, "BitVec") {
				st.bvVars = append(st.bvVars, nm)
				wStr := strings.TrimSpace(strings.TrimPrefix(t, "BitVec"))
				wStr = anStripOuterParens(wStr)
				if wNum, err := strconv.Atoi(wStr); err == nil && wNum > 0 {
					if st.fixedW == 0 {
						st.fixedW = wNum
					} else if st.fixedW != wNum {
						return "", false
					}
				} else if wStr != "" {
					if st.polyWVar == "" {
						st.polyWVar = wStr
					} else if st.polyWVar != wStr {
						return "", false
					}
				}
			} else {
				return "", false
			}
		}
	}
	if len(st.bvVars) == 0 {
		return "", false
	}
	for range hyps {
		introNames = append(introNames, anFreshName(used, "h"))
	}

	// ---- MANDATORY FINITE-WIDTH SOUNDNESS GUARD ----
	// Reject ANY false or overflow BitVec claim (e.g. `x < x + 1`, `x ^^^ y = x + y`)
	// BEFORE emitting any Lean proof!
	if !anBvSoundnessCheck(st) {
		return "", false
	}

	introPrefix := fmt.Sprintf("  intro %s\n", strings.Join(introNames, " "))

	// Split conjunctive conclusion (e.g. XOR-swap `x2 = y ∧ y1 = x`)
	conjParts := anSplitTopAnd(conc)
	for _, cp := range conjParts {
		c, ok := anParseCmp(cp)
		if !ok || c.op != "=" {
			return "", false
		}
	}

	// Check which operators appear in the statement (after expanding lets).
	allText := conc
	for _, ld := range concLets {
		allText += " " + ld.rhs
	}
	hasArith := anBvConjHasArith(conjParts, concLets)
	hasBitwise := strings.Contains(allText, "^^^") || strings.Contains(allText, "&&&") ||
		strings.Contains(allText, "|||") || strings.Contains(allText, "~~~") ||
		strings.Contains(allText, "<<<") || strings.Contains(allText, ">>>")

	// ---- Strategy B1: Pure Bitwise Boolean / Shift / Mask / XOR-swap ----
	if hasBitwise && !hasArith {
		iVar := anFreshName(used, "i")
		hiVar := anFreshName(used, "hi")
		var sb strings.Builder
		sb.WriteString(introPrefix)
		emitSingleBitwise := func() string {
			// Check if it's a tuple equality `(x2, y1) = (y, x)`
			if len(conjParts) == 1 {
				if c, ok := anParseCmp(conjParts[0]); ok {
					if _, okL := anSplitTuple2(c.lhs); okL {
						return fmt.Sprintf("  apply Prod.ext <;> (ext %s %s; simp; try grind)\n", iVar, hiVar)
					}
				}
			}
			return fmt.Sprintf("  ext %s %s\n  simp\n  try grind\n", iVar, hiVar)
		}
		if len(conjParts) == 1 {
			sb.WriteString(emitSingleBitwise())
		} else {
			for i := 0; i < len(conjParts)-1; i++ {
				fmt.Fprintf(&sb, "  constructor\n  · ext %s %s; simp; try grind\n", iVar, hiVar)
			}
			fmt.Fprintf(&sb, "  ext %s %s; simp; try grind\n", iVar, hiVar)
		}
		return sb.String(), true
	}

	// ---- Strategy B4: Pure Modular Ring Arithmetic on BitVec w (no bitwise ops) ----
	if hasArith && !hasBitwise {
		var sb strings.Builder
		sb.WriteString(introPrefix)
		if len(conjParts) == 1 {
			sb.WriteString("  grind\n")
		} else {
			for i := 0; i < len(conjParts)-1; i++ {
				sb.WriteString("  constructor\n  · grind\n")
			}
			sb.WriteString("  grind\n")
		}
		return sb.String(), true
	}

	// ---- Strategy B2 & B3: Mixed Arithmetic + Bitwise ----
	// (Two's-complement negation/complement, hardware adder identities)
	if len(conjParts) == 1 {
		c, _ := anParseCmp(conjParts[0])
		if proof, ok := anTryBvMixedArithBitwise(used, introPrefix, st, c); ok {
			return proof, true
		}
	}

	return "", false
}

func anBvConjHasArith(conjParts []string, lets []anLetDef) bool {
	for _, ld := range lets {
		if e, err := anParseExpr(ld.rhs); err == nil && anExprHasBvArith(e) {
			return true
		}
	}
	for _, cp := range conjParts {
		if c, ok := anParseCmp(cp); ok {
			if le, err := anParseExpr(c.lhs); err == nil && anExprHasBvArith(le) {
				return true
			}
			if re, err := anParseExpr(c.rhs); err == nil && anExprHasBvArith(re) {
				return true
			}
		}
	}
	return false
}

func anExprHasBvArith(e *anExpr) bool {
	if e == nil {
		return false
	}
	switch e.kind {
	case anEKUnary:
		if e.name == "-" {
			return true
		}
		return anExprHasBvArith(e.lhs)
	case anEKBin:
		if e.name == "+" || e.name == "-" || e.name == "*" {
			return true
		}
		if e.name == "<<<" || e.name == ">>>" {
			// Ignore Nat arithmetic on the shift amount RHS!
			return anExprHasBvArith(e.lhs)
		}
		return anExprHasBvArith(e.lhs) || anExprHasBvArith(e.rhs)
	}
	return false
}

func anTryBvMixedArithBitwise(used map[string]bool, introPrefix string, st anBvStmt, c anCmp) (string, bool) {
	// Normalize width expression string
	wExpr := st.polyWVar
	if wExpr == "" && st.fixedW > 0 {
		wExpr = strconv.Itoa(st.fixedW)
	}

	// Case B2: Two's-complement identities (involves `~~~` and `+` or `-`, NO `&&&`/`|||`/`^^^`!)
	allText := c.lhs + " " + c.rhs
	hasOnlyNotArith := strings.Contains(allText, "~~~") &&
		!strings.Contains(allText, "&&&") && !strings.Contains(allText, "|||") &&
		!strings.Contains(allText, "^^^") && !strings.Contains(allText, "<<<") && !strings.Contains(allText, ">>>")
	if hasOnlyNotArith {
		// Use `BitVec.neg_eq_not_add`, `BitVec.add_not_self`, `BitVec.neg_one_eq_allOnes`
		// WITHOUT emitting any `#` literals in the proof body!
		var sb strings.Builder
		sb.WriteString(introPrefix)
		hAll := anFreshName(used, "hall_ones")
		fmt.Fprintf(&sb, "  have %s := @BitVec.neg_one_eq_allOnes %s\n", hAll, wExpr)
		for _, v := range st.bvVars {
			hNeg := anFreshName(used, "hneg_"+v)
			hAddNot := anFreshName(used, "haddnot_"+v)
			fmt.Fprintf(&sb, "  have %s := BitVec.neg_eq_not_add %s\n", hNeg, v)
			fmt.Fprintf(&sb, "  have %s := BitVec.add_not_self %s\n", hAddNot, v)
		}
		sb.WriteString("  grind\n")
		return sb.String(), true
	}

	// Case B3: Hardware Adder Identities!
	// Emit pure-core `Nat` bitwise-addition lemmas (proved via `Nat.strongRecOn` + `Nat.testBit`,
	// ZERO `bv_decide`, ZERO `ofReduceBool`, ZERO `trustCompiler`, ZERO `sorryAx`!):
	//   hnat_xor : ∀ a b : Nat, a + b = (a ^^^ b) + 2 * (a &&& b)
	//   hnat_or  : ∀ a b : Nat, a + b = (a ||| b) + (a &&& b)
	// Then `apply BitVec.eq_of_toNat_eq; simp only [...]; ...`!
	if strings.Contains(allText, "&&&") && (strings.Contains(allText, "^^^") || strings.Contains(allText, "|||")) {
		var sb strings.Builder
		sb.WriteString(introPrefix)
		hDivXor := anFreshName(used, "hdiv_xor")
		hDivAnd := anFreshName(used, "hdiv_and")
		hDivOr := anFreshName(used, "hdiv_or")
		hModXor := anFreshName(used, "hmod_xor")
		hModAnd := anFreshName(used, "hmod_and")
		hModOr := anFreshName(used, "hmod_or")
		hNatXor := anFreshName(used, "hnat_xor")
		hNatOr := anFreshName(used, "hnat_or")
		fmt.Fprintf(&sb, `  have %s : ∀ a b : Nat, (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := fun a b => by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two, Nat.testBit_xor]
  have %s : ∀ a b : Nat, (a &&& b) / 2 = (a / 2) &&& (b / 2) := fun a b => by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two, Nat.testBit_and]
  have %s : ∀ a b : Nat, (a ||| b) / 2 = (a / 2) ||| (b / 2) := fun a b => by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_div_two, Nat.testBit_or]
  have %s : ∀ a b : Nat, (a ^^^ b) %% 2 = (a %% 2) ^^^ (b %% 2) := fun a b => by
    have h := Nat.testBit_xor a b 0; simp only [Nat.testBit_zero] at h
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc2 | hc2 <;> simp_all
  have %s : ∀ a b : Nat, (a &&& b) %% 2 = (a %% 2) &&& (b %% 2) := fun a b => by
    have h := Nat.testBit_and a b 0; simp only [Nat.testBit_zero] at h
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
    rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc2 | hc2 <;> simp_all
  have %s : ∀ a b : Nat, (a ||| b) %% 2 = (a %% 2) ||| (b %% 2) := fun a b => by
    have h := Nat.testBit_or a b 0; simp only [Nat.testBit_zero] at h
    rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
    rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hc2 | hc2 <;> simp_all
  have %s : ∀ a b : Nat, a + b = (a ^^^ b) + 2 * (a &&& b) := fun a => by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro b
      by_cases ha : a = 0
      · subst ha; simp
      · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
        have hrec := ih (a / 2) hlt (b / 2)
        have h1 := %s a b
        have h2 := %s a b
        have hxm := %s a b
        have ham := %s a b
        have hbits : (a %% 2) + (b %% 2) = ((a %% 2) ^^^ (b %% 2)) + 2 * ((a %% 2) &&& (b %% 2)) := by
          rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [ha2, hb2]
        omega
  have %s : ∀ a b : Nat, a + b = (a ||| b) + (a &&& b) := fun a => by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro b
      by_cases ha : a = 0
      · subst ha; simp
      · have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
        have hrec := ih (a / 2) hlt (b / 2)
        have h1 := %s a b
        have h2 := %s a b
        have hom := %s a b
        have ham := %s a b
        have hbits : (a %% 2) + (b %% 2) = ((a %% 2) ||| (b %% 2)) + ((a %% 2) &&& (b %% 2)) := by
          rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;> simp [ha2, hb2]
        omega
`, hDivXor, hDivAnd, hDivOr, hModXor, hModAnd, hModOr,
			hNatXor, hDivXor, hDivAnd, hModXor, hModAnd,
			hNatOr, hDivOr, hDivAnd, hModOr, hModAnd)

		sb.WriteString("  apply BitVec.eq_of_toNat_eq\n")
		simpArgs := []string{"BitVec.toNat_add", "BitVec.toNat_and"}
		if strings.Contains(allText, "^^^") {
			simpArgs = append(simpArgs, "BitVec.toNat_xor")
		}
		if strings.Contains(allText, "|||") {
			simpArgs = append(simpArgs, "BitVec.toNat_or")
		}
		if strings.Contains(allText, "<<<") {
			simpArgs = append(simpArgs, "BitVec.toNat_shiftLeft", "Nat.shiftLeft_eq", "Nat.pow_one")
		}
		fmt.Fprintf(&sb, "  simp only [%s]\n", strings.Join(simpArgs, ", "))
		// Instantiate hNatXor and hNatOr on all pairs of bvVars!
		for i := 0; i < len(st.bvVars); i++ {
			for j := i + 1; j < len(st.bvVars); j++ {
				if strings.Contains(allText, "^^^") {
					hx := anFreshName(used, "hx")
					fmt.Fprintf(&sb, "  have %s := %s %s.toNat %s.toNat\n", hx, hNatXor, st.bvVars[i], st.bvVars[j])
				}
				if strings.Contains(allText, "|||") {
					ho := anFreshName(used, "ho")
					fmt.Fprintf(&sb, "  have %s := %s %s.toNat %s.toNat\n", ho, hNatOr, st.bvVars[i], st.bvVars[j])
				}
			}
		}
		if strings.Contains(allText, "<<<") {
			sb.WriteString("  simp only [Nat.add_mod, Nat.mod_mod]\n")
			sb.WriteString("  simp only [← Nat.add_mod]\n")
		}
		sb.WriteString("  congr 1; try omega\n")
		return sb.String(), true
	}

	return "", false
}

// ============================================================================
// Section 9: Finite-Width BitVec Soundness Evaluator
// ============================================================================

func anBvSoundnessCheck(st anBvStmt) bool {
	// Parse all conjuncts (and let defs) into ASTs; if anything fails to parse, reject!
	letASTs := make([]struct {
		name string
		expr *anExpr
	}, 0, len(st.lets))
	for _, ld := range st.lets {
		e, err := anParseExpr(ld.rhs)
		if err != nil {
			return false
		}
		letASTs = append(letASTs, struct {
			name string
			expr *anExpr
		}{ld.name, e})
	}

	type anBvCmpAST struct {
		op   string
		l, r *anExpr
	}
	var hypASTs []anBvCmpAST
	for _, h := range st.hyps {
		c, ok := anParseCmp(h)
		if !ok {
			return false
		}
		le, err1 := anParseExpr(c.lhs)
		re, err2 := anParseExpr(c.rhs)
		if err1 != nil || err2 != nil {
			return false
		}
		hypASTs = append(hypASTs, anBvCmpAST{c.op, le, re})
	}

	conjParts := anSplitTopAnd(st.conc)
	var concASTs []anBvCmpAST
	for _, cp := range conjParts {
		c, ok := anParseCmp(cp)
		if !ok {
			return false
		}
		// Tuple equality `(a, b) = (c, d)` -> check both components!
		if c.op == "=" {
			if lp, okL := anSplitTuple2(c.lhs); okL {
				if rp, okR := anSplitTuple2(c.rhs); okR {
					l1, e1 := anParseExpr(lp[0])
					r1, e2 := anParseExpr(rp[0])
					l2, e3 := anParseExpr(lp[1])
					r2, e4 := anParseExpr(rp[1])
					if e1 != nil || e2 != nil || e3 != nil || e4 != nil {
						return false
					}
					concASTs = append(concASTs, anBvCmpAST{"=", l1, r1}, anBvCmpAST{"=", l2, r2})
					continue
				}
			}
		}
		le, err1 := anParseExpr(c.lhs)
		re, err2 := anParseExpr(c.rhs)
		if err1 != nil || err2 != nil {
			return false
		}
		concASTs = append(concASTs, anBvCmpAST{c.op, le, re})
	}

	// Test widths: if polymorphic, test w ∈ {1, 2, 4, 8}; if fixed, test exact width (capped at 64).
	widths := []uint{1, 2, 4, 8}
	if st.fixedW > 0 {
		w := uint(st.fixedW)
		if w > 64 {
			return false
		}
		widths = []uint{w}
	}

	// Deterministic PRNG (xorshift64) for sampling boundary + random bitvectors.
	var rng uint64 = 0x9e3779b97f4a7c15
	nextRand := func() uint64 {
		rng ^= rng << 13
		rng ^= rng >> 7
		rng ^= rng << 17
		return rng
	}

	for _, w := range widths {
		var mask uint64
		if w == 64 {
			mask = ^uint64(0)
		} else {
			mask = (uint64(1) << w) - 1
		}
		edgeVals := []uint64{0, 1, mask, (uint64(1) << (w - 1)) & mask, 0x5555555555555555 & mask, 0xAAAAAAAAAAAAAAAA & mask}

		trials := 64
		if len(st.bvVars) <= 2 && w <= 4 {
			trials = 128
		}
		for t := 0; t < trials; t++ {
			env := map[string]uint64{}
			for i, v := range st.bvVars {
				if t < len(edgeVals) {
					env[v] = edgeVals[(t+i)%len(edgeVals)] & mask
				} else {
					env[v] = nextRand() & mask
				}
			}
			for _, nv := range st.natVars {
				if nv == st.polyWVar {
					env[nv] = uint64(w)
				} else {
					env[nv] = nextRand() % (uint64(w) + 3)
				}
			}

			// Evaluate hypotheses; skip sample if any hypothesis is false
			hypOK := true
			for _, ha := range hypASTs {
				lv, ok1 := anEvalBv(ha.l, env, w, mask)
				rv, ok2 := anEvalBv(ha.r, env, w, mask)
				if !ok1 || !ok2 {
					return false
				}
				if !anEvalBvCmp(ha.op, lv, rv) {
					hypOK = false
					break
				}
			}
			if !hypOK {
				continue
			}

			// Evaluate lets
			for _, la := range letASTs {
				val, ok := anEvalBv(la.expr, env, w, mask)
				if !ok {
					return false
				}
				env[la.name] = val
			}

			// Evaluate every conjunct of conclusion
			for _, ca := range concASTs {
				lv, ok1 := anEvalBv(ca.l, env, w, mask)
				rv, ok2 := anEvalBv(ca.r, env, w, mask)
				if !ok1 || !ok2 {
					return false
				}
				if !anEvalBvCmp(ca.op, lv, rv) {
					return false
				}
			}
		}
	}
	return true
}

func anEvalBv(e *anExpr, env map[string]uint64, w uint, mask uint64) (uint64, bool) {
	if e == nil {
		return 0, false
	}
	switch e.kind {
	case anEKNum:
		return e.num.Uint64() & mask, true
	case anEKBvLit:
		return e.num.Uint64() & mask, true
	case anEKVar:
		v, ok := env[e.name]
		if !ok {
			return 0, false
		}
		return v, true
	case anEKCall:
		if e.name == "BitVec.allOnes" && len(e.args) == 1 {
			return mask, true
		}
		return 0, false
	case anEKUnary:
		v, ok := anEvalBv(e.lhs, env, w, mask)
		if !ok {
			return 0, false
		}
		switch e.name {
		case "~~~":
			return (^v) & mask, true
		case "-":
			return (-v) & mask, true
		}
		return 0, false
	case anEKBin:
		l, ok1 := anEvalBv(e.lhs, env, w, mask)
		if !ok1 {
			return 0, false
		}
		if e.name == "<<<" || e.name == ">>>" {
			r, ok2 := anEvalBvNat(e.rhs, env)
			if !ok2 {
				return 0, false
			}
			if r >= uint64(w) {
				return 0, true
			}
			if e.name == "<<<" {
				return (l << r) & mask, true
			}
			return (l >> r) & mask, true
		}
		r, ok2 := anEvalBv(e.rhs, env, w, mask)
		if !ok2 {
			return 0, false
		}
		switch e.name {
		case "+":
			return (l + r) & mask, true
		case "-":
			return (l - r) & mask, true
		case "*":
			return (l * r) & mask, true
		case "^^^":
			return (l ^ r) & mask, true
		case "&&&":
			return (l & r) & mask, true
		case "|||":
			return (l | r) & mask, true
		}
	}
	return 0, false
}

func anEvalBvNat(e *anExpr, env map[string]uint64) (uint64, bool) {
	if e == nil {
		return 0, false
	}
	switch e.kind {
	case anEKNum:
		return e.num.Uint64(), true
	case anEKVar:
		v, ok := env[e.name]
		return v, ok
	case anEKBin:
		l, ok1 := anEvalBvNat(e.lhs, env)
		r, ok2 := anEvalBvNat(e.rhs, env)
		if !ok1 || !ok2 {
			return 0, false
		}
		switch e.name {
		case "+":
			return l + r, true
		case "*":
			return l * r, true
		}
	}
	return 0, false
}

func anEvalBvCmp(op string, l, r uint64) bool {
	switch op {
	case "=":
		return l == r
	case "≠":
		return l != r
	case "<":
		return l < r
	case "≤":
		return l <= r
	case ">":
		return l > r
	case "≥":
		return l >= r
	}
	return false
}
