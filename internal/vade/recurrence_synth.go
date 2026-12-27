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

// SynthesizeRecurrenceProof synthesizes a zero-AI, zero-Mathlib, pure core
// Lean 4.37.1 tactic proof body (no leading `by`) for inline `let rec`
// definitions (single or dual, single-line `;`-folded OR multi-line `\n`)
// and axiomatic recurrences (`∀ (F : Nat → Nat/Int), F 0 = ... → ...`):
//
//   - Engine R1: 1st-order telescoping accumulator induction (including dual
//     `let rec` sums over recurrences, exact `Nat` division elimination `E / d`,
//     `Nat` subtraction splitting, `Int.ofNat`, and alternating signs).
//   - Engine R2: Order-2 / order-3 constant-coefficient linear recurrence tuple
//     induction (closed forms & characteristic roots, order reduction,
//     stride-s parity-split closed forms, exponential & lower bounds,
//     consecutive GCD coprimality, and finite-state periodic modular invariants
//     with non-underflow guards for saturating `Nat` subtraction).
//   - Engine R3: 2x2 companion-matrix quadratic invariants (Cassini / Pell /
//     paired-sequence Cayley-Hamilton shift-matrix invariants) and general
//     bilinear addition / index-doubling laws.
//
// Every candidate is first evaluated numerically over `n = 0..12` (or a 2D
// grid for binary claims) using exact `big.Int` Lean 4 semantics so false
// recurrence claims are immediately rejected (`"", false`).
func SynthesizeRecurrenceProof(stmt string) (string, bool) {
	// Fast gate: require either inline `let rec` or a `Nat -> Nat/Int` function binder.
	hasLetRec := strings.Contains(stmt, "let rec")
	hasFnType := strings.Contains(stmt, "Nat → Nat") ||
		strings.Contains(stmt, "Nat → Int") ||
		strings.Contains(stmt, "Nat -> Nat") ||
		strings.Contains(stmt, "Nat -> Int")
	if !hasLetRec && !hasFnType {
		return "", false
	}
	// Decline constructs owned by other specialized engines.
	if strings.Contains(stmt, "NoetherPrime") ||
		strings.Contains(stmt, "noetherSum") ||
		strings.Contains(stmt, "noetherFib") ||
		strings.Contains(stmt, "noetherChoose") ||
		strings.Contains(stmt, "noetherDeg") ||
		strings.Contains(stmt, "Bool") ||
		strings.Contains(stmt, "∃") ||
		strings.Contains(stmt, "exists ") {
		return "", false
	}

	// Standalone general synthesizers for multi-arg parametric `let rec`,
	// coupled m-D linear systems, and recurrence + mod-obstruction composition.
	if hasLetRec {
		if body, ok := rcSynthParametricPairInvariant(stmt); ok {
			return body, true
		}
		if body, ok := rcSynthModObstructionGap(stmt); ok {
			return body, true
		}
		if body, ok := rcSynthCombinatorialLetRec(stmt); ok {
			return body, true
		}
	}
	if hasFnType {
		if body, ok := rcSynthCoupledQuadraticScaling(stmt); ok {
			return body, true
		}
		if body, ok := rcSynthCoupledUnimodularGCD(stmt); ok {
			return body, true
		}
	}

	prob, ok := rcParseStatement(stmt)
	if !ok {
		return "", false
	}

	// Mandatory exact big.Int numerical soundness guard before emitting any tactic.
	if !rcEvaluateAndCheckSoundness(prob) {
		// Doubly-exponential nonlinear order-1 recurrences (e.g. Sylvester) exceed
		// rcEvalMaxBits before index 36; only enter this path when evaluation actually
		// overflowed (not when the goal evaluated to false) and only dispatch R2-F.
		if prob.IsLetRec && len(prob.Defs) == 1 && prob.Defs[0].Order == 1 && !prob.Defs[0].IsLinear && prob.Defs[0].RetType == rcTypeNat && len(prob.GoalVars) == 1 {
			d := prob.Defs[0]
			if _, okPoly := rcStepExprToUniPoly(d.StepExpr, d.Name, d.StepVar, 1); okPoly {
				vals := make([]*big.Int, 0, 7)
				overflowed := false
				if len(d.BaseExprs) == 1 {
					if v0, ok0 := rcEvalExpr(d.BaseExprs[0], nil, map[string][]*big.Int{}, prob.DefByName, rcTypeNat); ok0 && v0.Sign() >= 0 {
						vals = append(vals, v0)
						recMap := map[string][]*big.Int{d.Name: vals}
						env := map[string]*big.Int{}
						for k := 0; k < rcEvalMaxIndex; k++ {
							env[d.StepVar] = big.NewInt(int64(k))
							recMap[d.Name] = append(vals, nil)
							vk, okK := rcEvalExpr(d.StepExpr, env, recMap, prob.DefByName, rcTypeNat)
							if !okK {
								overflowed = true
								break
							}
							if vk.Sign() < 0 {
								overflowed = false
								break
							}
							vals = append(vals, vk)
						}
						if overflowed && len(vals) >= 4 {
							d.Base = []*big.Int{new(big.Int).Set(vals[0])}
							prob.RecVals = map[string][]*big.Int{d.Name: vals}
							if coreProof, okC := rcSynthNonlinearOnly(prob); okC {
								return rcWrapLetRecProof(prob, coreProof), true
							}
						}
					}
				}
			}
		}
		return "", false
	}

	// Synthesize the axiomatic core proof (operating on introduced F, base hyps, step hyps).
	coreProof, ok := rcSynthAxiomaticCore(prob)
	if !ok {
		return "", false
	}

	if !prob.IsLetRec {
		return coreProof, true
	}

	// Wrap inline `let rec` proofs via an anonymous parametric `have _rc_main`
	// followed by `apply _rc_main` + `rfl` / `intro _; rfl` so proof bodies
	// never depend on the outer theorem or abbrev name.
	return rcWrapLetRecProof(prob, coreProof), true
}

// ============================================================================
// Lexer (rc-prefixed for package isolation)
// ============================================================================

type rcTokKind int

const (
	rcTokEOF rcTokKind = iota
	rcTokIdent
	rcTokInt
	rcTokLParen
	rcTokRParen
	rcTokColon
	rcTokComma
	rcTokSemi
	rcTokBar // ASCII '|' for let rec arms
	rcTokDot // '.' for postfix `.toNat`
	rcTokLet
	rcTokRec
	rcTokForall
	rcTokFatArrow // => or ↦
	rcTokArrow    // → or ->
	rcTokAnd      // ∧ or /\
	rcTokOr       // ∨ or \/
	rcTokNot      // ¬ or !
	rcTokEq
	rcTokNeq
	rcTokLt
	rcTokLe
	rcTokGt
	rcTokGe
	rcTokDvd // Unicode '∣'
	rcTokPlus
	rcTokMinus
	rcTokStar
	rcTokSlash
	rcTokPercent
	rcTokCaret
	rcTokUpArrow // '↑' Nat->Int coercion
)

type rcTok struct {
	kind rcTokKind
	text string
}

func rcLex(src string) ([]rcTok, bool) {
	var toks []rcTok
	for i := 0; i < len(src); {
		r, w := utf8.DecodeRuneInString(src[i:])
		if unicode.IsSpace(r) {
			i += w
			continue
		}
		switch r {
		case '∀':
			toks = append(toks, rcTok{rcTokForall, "∀"})
			i += w
			continue
		case '→':
			toks = append(toks, rcTok{rcTokArrow, "→"})
			i += w
			continue
		case '↦':
			toks = append(toks, rcTok{rcTokFatArrow, "↦"})
			i += w
			continue
		case '∧':
			toks = append(toks, rcTok{rcTokAnd, "∧"})
			i += w
			continue
		case '∨':
			toks = append(toks, rcTok{rcTokOr, "∨"})
			i += w
			continue
		case '¬':
			toks = append(toks, rcTok{rcTokNot, "¬"})
			i += w
			continue
		case '≠':
			toks = append(toks, rcTok{rcTokNeq, "≠"})
			i += w
			continue
		case '≤':
			toks = append(toks, rcTok{rcTokLe, "≤"})
			i += w
			continue
		case '≥':
			toks = append(toks, rcTok{rcTokGe, "≥"})
			i += w
			continue
		case '∣':
			toks = append(toks, rcTok{rcTokDvd, "∣"})
			i += w
			continue
		case '↑':
			toks = append(toks, rcTok{rcTokUpArrow, "↑"})
			i += w
			continue
		}

		rest := src[i:]
		switch {
		case strings.HasPrefix(rest, "=>"):
			toks = append(toks, rcTok{rcTokFatArrow, "=>"})
			i += 2
			continue
		case strings.HasPrefix(rest, "->"):
			toks = append(toks, rcTok{rcTokArrow, "->"})
			i += 2
			continue
		case strings.HasPrefix(rest, `/\`):
			toks = append(toks, rcTok{rcTokAnd, `/\`})
			i += 2
			continue
		case strings.HasPrefix(rest, `\/`):
			toks = append(toks, rcTok{rcTokOr, `\/`})
			i += 2
			continue
		case strings.HasPrefix(rest, "!="):
			toks = append(toks, rcTok{rcTokNeq, "!="})
			i += 2
			continue
		case strings.HasPrefix(rest, "<="):
			toks = append(toks, rcTok{rcTokLe, "<="})
			i += 2
			continue
		case strings.HasPrefix(rest, ">="):
			toks = append(toks, rcTok{rcTokGe, ">="})
			i += 2
			continue
		}

		switch r {
		case '(':
			toks = append(toks, rcTok{rcTokLParen, "("})
			i++
			continue
		case ')':
			toks = append(toks, rcTok{rcTokRParen, ")"})
			i++
			continue
		case ':':
			toks = append(toks, rcTok{rcTokColon, ":"})
			i++
			continue
		case ',':
			toks = append(toks, rcTok{rcTokComma, ","})
			i++
			continue
		case ';':
			toks = append(toks, rcTok{rcTokSemi, ";"})
			i++
			continue
		case '|':
			toks = append(toks, rcTok{rcTokBar, "|"})
			i++
			continue
		case '.':
			toks = append(toks, rcTok{rcTokDot, "."})
			i++
			continue
		case '!':
			toks = append(toks, rcTok{rcTokNot, "!"})
			i++
			continue
		case '=':
			toks = append(toks, rcTok{rcTokEq, "="})
			i++
			continue
		case '<':
			toks = append(toks, rcTok{rcTokLt, "<"})
			i++
			continue
		case '>':
			toks = append(toks, rcTok{rcTokGt, ">"})
			i++
			continue
		case '+':
			toks = append(toks, rcTok{rcTokPlus, "+"})
			i++
			continue
		case '-':
			toks = append(toks, rcTok{rcTokMinus, "-"})
			i++
			continue
		case '*':
			toks = append(toks, rcTok{rcTokStar, "*"})
			i++
			continue
		case '/':
			toks = append(toks, rcTok{rcTokSlash, "/"})
			i++
			continue
		case '%':
			toks = append(toks, rcTok{rcTokPercent, "%"})
			i++
			continue
		case '^':
			toks = append(toks, rcTok{rcTokCaret, "^"})
			i++
			continue
		}

		if r >= '0' && r <= '9' {
			start := i
			for i < len(src) && src[i] >= '0' && src[i] <= '9' {
				i++
			}
			toks = append(toks, rcTok{rcTokInt, src[start:i]})
			continue
		}

		if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' {
			start := i
			for i < len(src) {
				c := src[i]
				if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '\'' {
					i++
				} else {
					break
				}
			}
			word := src[start:i]
			// Merge qualified core Lean names `Nat.<ident>` / `Int.<ident>`.
			if (word == "Nat" || word == "Int") && i+1 < len(src) && src[i] == '.' {
				nxt := src[i+1]
				if (nxt >= 'A' && nxt <= 'Z') || (nxt >= 'a' && nxt <= 'z') || nxt == '_' {
					j := i + 1
					for j < len(src) {
						c := src[j]
						if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '\'' {
							j++
						} else {
							break
						}
					}
					word = src[start:j]
					i = j
				}
			}
			switch word {
			case "let":
				toks = append(toks, rcTok{rcTokLet, word})
			case "rec":
				toks = append(toks, rcTok{rcTokRec, word})
			case "forall":
				toks = append(toks, rcTok{rcTokForall, word})
			default:
				toks = append(toks, rcTok{rcTokIdent, word})
			}
			continue
		}

		return nil, false
	}
	toks = append(toks, rcTok{rcTokEOF, ""})
	return toks, true
}

// ============================================================================
// AST & Structural Representations
// ============================================================================

type rcValType int

const (
	rcTypeNat rcValType = iota
	rcTypeInt
)

func (t rcValType) String() string {
	if t == rcTypeInt {
		return "Int"
	}
	return "Nat"
}

type rcBinderKind int

const (
	rcBindNat rcBinderKind = iota
	rcBindInt
	rcBindNatToNat
	rcBindNatToInt
)

func (k rcBinderKind) String() string {
	switch k {
	case rcBindInt:
		return "Int"
	case rcBindNatToNat:
		return "Nat → Nat"
	case rcBindNatToInt:
		return "Nat → Int"
	default:
		return "Nat"
	}
}

type rcBinder struct {
	Name string
	Kind rcBinderKind
}

type rcProp interface {
	rcPropMarker()
}

type rcForallProp struct {
	Binders []rcBinder
	Body    rcProp
}

type rcImpProp struct {
	Prem  rcProp
	Concl rcProp
}

type rcAndProp struct {
	Left  rcProp
	Right rcProp
}

type rcOrProp struct {
	Left  rcProp
	Right rcProp
}

type rcNotProp struct {
	Sub rcProp
}

type rcCmpProp struct {
	Op    string // "=", "≠", "≤", "≥", "<", ">", "∣"
	Left  rcExpr
	Right rcExpr
}

func (rcForallProp) rcPropMarker() {}
func (rcImpProp) rcPropMarker()    {}
func (rcAndProp) rcPropMarker()    {}
func (rcOrProp) rcPropMarker()     {}
func (rcNotProp) rcPropMarker()    {}
func (rcCmpProp) rcPropMarker()    {}

type rcExpr interface {
	rcExprMarker()
}

type rcIntLit struct {
	Val *big.Int
}

type rcVar struct {
	Name string
}

type rcNeg struct {
	Sub rcExpr
}

type rcOfNat struct {
	Sub rcExpr
}

type rcToNat struct {
	Sub rcExpr
}

type rcAscribe struct {
	Sub rcExpr
	Typ rcValType
}

type rcBin struct {
	Op    string // "+", "-", "*", "/", "%", "^"
	Left  rcExpr
	Right rcExpr
}

type rcCall struct {
	Fn   string
	Args []rcExpr
}

func (rcIntLit) rcExprMarker()  {}
func (rcVar) rcExprMarker()     {}
func (rcNeg) rcExprMarker()     {}
func (rcOfNat) rcExprMarker()   {}
func (rcToNat) rcExprMarker()   {}
func (rcAscribe) rcExprMarker() {}
func (rcBin) rcExprMarker()     {}
func (rcCall) rcExprMarker()    {}

// rcRecDef represents one recurrence definition (from `let rec` or axiomatic hyps).
type rcRecDef struct {
	Name        string
	RetType     rcValType
	Order       int        // 1, 2, or 3
	Base        []*big.Int // len == Order
	BaseExprs   []rcExpr   // exact base RHS expressions
	BaseHyps    []string   // Lean hyp names for `f 0 = ...`, etc.
	BaseFlipped []bool     // true if axiomatic hyp was `val = f i`
	StepVar     string
	StepExpr    rcExpr
	StepHyp     string // Lean hyp name for `∀ k, f (k + d) = ...`
	StepFlipped bool   // true if axiomatic hyp was `step = f (k + d)`
	IsLetRec    bool

	// Classification fields populated after parsing.
	IsLinear  bool       // f(k + d) = ∑_{j=0}^{d-1} LinCoeffs[j]*f(k+j) + LinConst
	LinCoeffs []*big.Int // len == Order (signed; negative means Nat subtraction if HasNatSub)
	LinConst  *big.Int
	HasNatSub bool
	IsAccum   bool // Order == 1 and linear in f k with arbitrary step term
}

type rcIntroItem struct {
	IsBinder bool
	Name     string
	Kind     rcBinderKind
	Prop     rcProp
}

type rcSideHyp struct {
	HypName string
	Prop    rcProp
}

type rcProblem struct {
	Defs        []*rcRecDef
	DefByName   map[string]*rcRecDef
	IsLetRec    bool
	RawBodyProp rcProp // exact proposition after `let rec` block(s)
	Intros      []rcIntroItem
	GoalVars    []string
	SideHyps    []rcSideHyp
	Goal        rcProp
	Used        map[string]bool
	RecVals     map[string][]*big.Int
}

// ============================================================================
// Recursive-Descent Parser
// ============================================================================

type rcParser struct {
	toks    []rcTok
	pos     int
	used    map[string]bool
	fnNames map[string]rcValType // known recurrence functions
	fnArity map[string]int       // optional arity (>1 for parametric recurrences)
}

func (p *rcParser) peek() rcTok {
	if p.pos >= len(p.toks) {
		return rcTok{rcTokEOF, ""}
	}
	return p.toks[p.pos]
}

func (p *rcParser) peekAt(off int) rcTok {
	idx := p.pos + off
	if idx < 0 || idx >= len(p.toks) {
		return rcTok{rcTokEOF, ""}
	}
	return p.toks[idx]
}

func (p *rcParser) next() rcTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func rcFreshName(used map[string]bool, base string) string {
	if !used[base] {
		used[base] = true
		return base
	}
	for i := 1; ; i++ {
		cand := fmt.Sprintf("%s_%d", base, i)
		if !used[cand] {
			used[cand] = true
			return cand
		}
	}
}

func rcParseStatement(stmt string) (*rcProblem, bool) {
	toks, ok := rcLex(stmt)
	if !ok {
		return nil, false
	}
	p := &rcParser{
		toks:    toks,
		used:    make(map[string]bool),
		fnNames: make(map[string]rcValType),
	}
	for _, t := range toks {
		if t.kind == rcTokIdent {
			p.used[t.text] = true
		}
	}

	var defs []*rcRecDef
	for p.peek().kind == rcTokLet && p.peekAt(1).kind == rcTokRec {
		def, ok := p.parseLetRecDef()
		if !ok {
			return nil, false
		}
		defs = append(defs, def)
		if len(defs) > 2 {
			return nil, false
		}
		if p.peek().kind == rcTokSemi {
			p.next()
		}
	}

	rootProp, ok := p.parseProp()
	if !ok || p.peek().kind != rcTokEOF {
		return nil, false
	}

	prob := &rcProblem{
		DefByName: make(map[string]*rcRecDef),
		Used:      p.used,
	}

	if len(defs) > 0 {
		prob.IsLetRec = true
		prob.Defs = defs
		for _, d := range defs {
			prob.DefByName[d.Name] = d
		}
		prob.RawBodyProp = rootProp
		if !rcUnpackLetRecGoal(prob, rootProp) {
			return nil, false
		}
	} else {
		prob.IsLetRec = false
		if !rcUnpackAxiomaticProblem(prob, rootProp) {
			return nil, false
		}
	}

	if len(prob.Defs) == 0 || len(prob.GoalVars) == 0 || len(prob.GoalVars) > 2 {
		return nil, false
	}
	for _, d := range prob.Defs {
		rcClassifyRecDef(d)
	}
	return prob, true
}

func (p *rcParser) parseLetRecDef() (*rcRecDef, bool) {
	if p.next().kind != rcTokLet || p.next().kind != rcTokRec {
		return nil, false
	}
	if p.peek().kind != rcTokIdent {
		return nil, false
	}
	name := p.next().text
	if p.peek().kind != rcTokColon {
		return nil, false
	}
	p.next()
	kind, ok := p.parseType()
	if !ok || (kind != rcBindNatToNat && kind != rcBindNatToInt) {
		return nil, false
	}
	retType := rcTypeNat
	if kind == rcBindNatToInt {
		retType = rcTypeInt
	}

	// Register name before parsing arms so recursive self-calls parse cleanly.
	p.fnNames[name] = retType

	baseMap := make(map[int]rcExpr)
	var stepVar string
	var stepOrder int
	var stepExpr rcExpr
	hasStep := false

	for p.peek().kind == rcTokBar {
		p.next() // consume '|'
		isStep, idx, svar, ok := p.parseLetRecPattern()
		if !ok {
			return nil, false
		}
		if p.peek().kind != rcTokFatArrow {
			return nil, false
		}
		p.next()
		rhs, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if isStep {
			if hasStep {
				return nil, false
			}
			hasStep = true
			stepOrder = idx
			stepVar = svar
			stepExpr = rhs
		} else {
			if _, dup := baseMap[idx]; dup {
				return nil, false
			}
			baseMap[idx] = rhs
		}
	}

	if !hasStep || stepOrder < 1 || stepOrder > 3 {
		return nil, false
	}
	if len(baseMap) != stepOrder {
		return nil, false
	}
	baseExprs := make([]rcExpr, stepOrder)
	for i := 0; i < stepOrder; i++ {
		be, exists := baseMap[i]
		if !exists {
			return nil, false
		}
		baseExprs[i] = be
	}

	return &rcRecDef{
		Name:      name,
		RetType:   retType,
		Order:     stepOrder,
		BaseExprs: baseExprs,
		StepVar:   stepVar,
		StepExpr:  stepExpr,
		IsLetRec:  true,
	}, true
}

// parseLetRecPattern parses `0`, `1`, `2`, `n + 1`, `n + 2`, `n + 3`, `Nat.succ n`, `(n + 1)`.
func (p *rcParser) parseLetRecPattern() (isStep bool, num int, stepVar string, ok bool) {
	wrapped := false
	if p.peek().kind == rcTokLParen {
		wrapped = true
		p.next()
	}
	defer func() {
		if ok && wrapped {
			if p.peek().kind != rcTokRParen {
				ok = false
				return
			}
			p.next()
		}
	}()

	if p.peek().kind == rcTokInt {
		v, err := strconv.Atoi(p.next().text)
		if err != nil || v < 0 || v > 3 {
			return false, 0, "", false
		}
		return false, v, "", true
	}
	if p.peek().kind == rcTokIdent && p.peek().text == "Nat.succ" {
		p.next()
		if p.peek().kind != rcTokIdent {
			return false, 0, "", false
		}
		return true, 1, p.next().text, true
	}
	if p.peek().kind == rcTokIdent {
		vname := p.next().text
		total := 0
		for p.peek().kind == rcTokPlus {
			p.next()
			if p.peek().kind != rcTokInt {
				return false, 0, "", false
			}
			add, err := strconv.Atoi(p.next().text)
			if err != nil || add <= 0 {
				return false, 0, "", false
			}
			total += add
		}
		if total < 1 || total > 3 {
			return false, 0, "", false
		}
		return true, total, vname, true
	}
	return false, 0, "", false
}

func (p *rcParser) parseType() (rcBinderKind, bool) {
	if p.peek().kind != rcTokIdent {
		return rcBindNat, false
	}
	if p.peek().text == "Int" {
		p.next()
		return rcBindInt, true
	}
	if p.peek().text != "Nat" {
		return rcBindNat, false
	}
	p.next()
	if p.peek().kind != rcTokArrow {
		return rcBindNat, true
	}
	p.next()
	if p.peek().kind != rcTokIdent {
		return rcBindNat, false
	}
	switch p.peek().text {
	case "Nat":
		p.next()
		return rcBindNatToNat, true
	case "Int":
		p.next()
		return rcBindNatToInt, true
	default:
		return rcBindNat, false
	}
}

func (p *rcParser) parseBinders() ([]rcBinder, bool) {
	var out []rcBinder
	for p.peek().kind != rcTokComma && p.peek().kind != rcTokEOF {
		if p.peek().kind == rcTokLParen {
			p.next()
			var names []string
			for p.peek().kind == rcTokIdent {
				names = append(names, p.next().text)
			}
			if len(names) == 0 {
				return nil, false
			}
			kind := rcBindNat
			if p.peek().kind == rcTokColon {
				p.next()
				k, ok := p.parseType()
				if !ok {
					return nil, false
				}
				kind = k
			}
			if p.peek().kind != rcTokRParen {
				return nil, false
			}
			p.next()
			for _, name := range names {
				out = append(out, rcBinder{Name: name, Kind: kind})
			}
		} else if p.peek().kind == rcTokIdent {
			var names []string
			for p.peek().kind == rcTokIdent {
				names = append(names, p.next().text)
			}
			kind := rcBindNat
			if p.peek().kind == rcTokColon {
				p.next()
				k, ok := p.parseType()
				if !ok {
					return nil, false
				}
				kind = k
			}
			for _, name := range names {
				out = append(out, rcBinder{Name: name, Kind: kind})
			}
		} else {
			return nil, false
		}
	}
	if len(out) == 0 || p.peek().kind != rcTokComma {
		return nil, false
	}
	p.next() // consume ','
	return out, true
}

func (p *rcParser) parseProp() (rcProp, bool) {
	if p.peek().kind == rcTokForall {
		p.next()
		binders, ok := p.parseBinders()
		if !ok {
			return nil, false
		}
		// Register function-typed binders while parsing the body.
		var added []string
		for _, b := range binders {
			if b.Kind == rcBindNatToNat {
				if _, exists := p.fnNames[b.Name]; !exists {
					p.fnNames[b.Name] = rcTypeNat
					added = append(added, b.Name)
				}
			} else if b.Kind == rcBindNatToInt {
				if _, exists := p.fnNames[b.Name]; !exists {
					p.fnNames[b.Name] = rcTypeInt
					added = append(added, b.Name)
				}
			}
		}
		body, ok := p.parseProp()
		if !ok {
			for _, name := range added {
				delete(p.fnNames, name)
			}
			return nil, false
		}
		return rcForallProp{Binders: binders, Body: body}, true
	}
	return p.parseImpProp()
}

func (p *rcParser) parseImpProp() (rcProp, bool) {
	left, ok := p.parseOrProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == rcTokArrow {
		p.next()
		right, ok := p.parseProp()
		if !ok {
			return nil, false
		}
		return rcImpProp{Prem: left, Concl: right}, true
	}
	return left, true
}

func (p *rcParser) parseOrProp() (rcProp, bool) {
	left, ok := p.parseAndProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == rcTokOr {
		p.next()
		right, ok := p.parseOrProp()
		if !ok {
			return nil, false
		}
		return rcOrProp{Left: left, Right: right}, true
	}
	return left, true
}

func (p *rcParser) parseAndProp() (rcProp, bool) {
	left, ok := p.parseUnaryProp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == rcTokAnd {
		p.next()
		right, ok := p.parseAndProp()
		if !ok {
			return nil, false
		}
		return rcAndProp{Left: left, Right: right}, true
	}
	return left, true
}

func (p *rcParser) parseUnaryProp() (rcProp, bool) {
	if p.peek().kind == rcTokNot {
		p.next()
		sub, ok := p.parseUnaryProp()
		if !ok {
			return nil, false
		}
		return rcNotProp{Sub: sub}, true
	}
	if p.peek().kind == rcTokLParen {
		save := p.pos
		p.next()
		if sub, ok := p.parseProp(); ok && p.peek().kind == rcTokRParen {
			p.next()
			nxt := p.peek().kind
			if nxt != rcTokPlus && nxt != rcTokMinus && nxt != rcTokStar &&
				nxt != rcTokSlash && nxt != rcTokPercent && nxt != rcTokCaret &&
				nxt != rcTokDot && nxt != rcTokEq && nxt != rcTokNeq &&
				nxt != rcTokLt && nxt != rcTokLe && nxt != rcTokGt &&
				nxt != rcTokGe && nxt != rcTokDvd {
				return sub, true
			}
		}
		p.pos = save
	}
	return p.parseCmpProp()
}

func (p *rcParser) parseCmpProp() (rcProp, bool) {
	left, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	var op string
	switch p.peek().kind {
	case rcTokEq:
		op = "="
	case rcTokNeq:
		op = "≠"
	case rcTokLe:
		op = "≤"
	case rcTokGe:
		op = "≥"
	case rcTokLt:
		op = "<"
	case rcTokGt:
		op = ">"
	case rcTokDvd:
		op = "∣"
	default:
		return nil, false
	}
	p.next()
	right, ok := p.parseExpr()
	if !ok {
		return nil, false
	}
	return rcCmpProp{Op: op, Left: left, Right: right}, true
}

func (p *rcParser) parseExpr() (rcExpr, bool) {
	return p.parseAdd()
}

func (p *rcParser) parseAdd() (rcExpr, bool) {
	left, ok := p.parseMul()
	if !ok {
		return nil, false
	}
	for p.peek().kind == rcTokPlus || p.peek().kind == rcTokMinus {
		op := p.next().text
		right, ok := p.parseMul()
		if !ok {
			return nil, false
		}
		left = rcBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *rcParser) parseMul() (rcExpr, bool) {
	left, ok := p.parseUnary()
	if !ok {
		return nil, false
	}
	for p.peek().kind == rcTokStar || p.peek().kind == rcTokSlash || p.peek().kind == rcTokPercent {
		op := p.next().text
		right, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		left = rcBin{Op: op, Left: left, Right: right}
	}
	return left, true
}

func (p *rcParser) parseUnary() (rcExpr, bool) {
	if p.peek().kind == rcTokMinus {
		p.next()
		sub, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return rcNeg{Sub: sub}, true
	}
	if p.peek().kind == rcTokUpArrow {
		p.next()
		sub, ok := p.parsePow()
		if !ok {
			return nil, false
		}
		return rcOfNat{Sub: sub}, true
	}
	return p.parsePow()
}

func (p *rcParser) parsePow() (rcExpr, bool) {
	base, ok := p.parseApp()
	if !ok {
		return nil, false
	}
	if p.peek().kind == rcTokCaret {
		p.next()
		exp, ok := p.parseUnary()
		if !ok {
			return nil, false
		}
		return rcBin{Op: "^", Left: base, Right: exp}, true
	}
	return base, true
}

func (p *rcParser) parseApp() (rcExpr, bool) {
	t := p.peek()
	if t.kind == rcTokIdent {
		switch t.text {
		case "Int.ofNat":
			p.next()
			arg, ok := p.parseAtom()
			if !ok {
				return nil, false
			}
			return p.parsePostfix(rcOfNat{Sub: arg})
		case "Nat.succ":
			p.next()
			arg, ok := p.parseAtom()
			if !ok {
				return nil, false
			}
			return p.parsePostfix(rcBin{Op: "+", Left: arg, Right: rcIntLit{Val: big.NewInt(1)}})
		case "Nat.gcd":
			p.next()
			a1, ok := p.parseAtom()
			if !ok {
				return nil, false
			}
			a2, ok := p.parseAtom()
			if !ok {
				return nil, false
			}
			return p.parsePostfix(rcCall{Fn: "Nat.gcd", Args: []rcExpr{a1, a2}})
		default:
			if _, isFn := p.fnNames[t.text]; isFn {
				p.next()
				arity := 1
				if p.fnArity != nil && p.fnArity[t.text] > 1 {
					arity = p.fnArity[t.text]
				}
				args := make([]rcExpr, 0, arity)
				for i := 0; i < arity; i++ {
					arg, ok := p.parseAtom()
					if !ok {
						return nil, false
					}
					args = append(args, arg)
				}
				return p.parsePostfix(rcCall{Fn: t.text, Args: args})
			}
		}
	}
	atom, ok := p.parseAtom()
	if !ok {
		return nil, false
	}
	return p.parsePostfix(atom)
}

func (p *rcParser) parsePostfix(e rcExpr) (rcExpr, bool) {
	for p.peek().kind == rcTokDot {
		p.next()
		if p.peek().kind != rcTokIdent || p.peek().text != "toNat" {
			return nil, false
		}
		p.next()
		e = rcToNat{Sub: e}
	}
	return e, true
}

func (p *rcParser) parseAtom() (rcExpr, bool) {
	t := p.peek()
	switch t.kind {
	case rcTokInt:
		p.next()
		v, ok := new(big.Int).SetString(t.text, 10)
		if !ok {
			return nil, false
		}
		return rcIntLit{Val: v}, true
	case rcTokIdent:
		p.next()
		return rcVar{Name: t.text}, true
	case rcTokLParen:
		p.next()
		sub, ok := p.parseExpr()
		if !ok {
			return nil, false
		}
		if p.peek().kind == rcTokColon {
			p.next()
			kind, ok := p.parseType()
			if !ok || (kind != rcBindNat && kind != rcBindInt) {
				return nil, false
			}
			if p.peek().kind != rcTokRParen {
				return nil, false
			}
			p.next()
			typ := rcTypeNat
			if kind == rcBindInt {
				typ = rcTypeInt
			}
			return rcAscribe{Sub: sub, Typ: typ}, true
		}
		if p.peek().kind != rcTokRParen {
			return nil, false
		}
		p.next()
		return sub, true
	case rcTokUpArrow:
		p.next()
		sub, ok := p.parseAtom()
		if !ok {
			return nil, false
		}
		return rcOfNat{Sub: sub}, true
	default:
		return nil, false
	}
}

// ============================================================================
// Unpacking `let rec` and Axiomatic Statements
// ============================================================================

func rcUnpackLetRecGoal(prob *rcProblem, body rcProp) bool {
	// Peel leading ∀ (n : Nat), ... and optional side hypotheses `n ≥ T → ...`.
	cur := body
	for {
		switch node := cur.(type) {
		case rcForallProp:
			for _, b := range node.Binders {
				if b.Kind != rcBindNat {
					return false
				}
				prob.GoalVars = append(prob.GoalVars, b.Name)
			}
			cur = node.Body
		case rcImpProp:
			hname := rcFreshName(prob.Used, "_rc_side")
			prob.SideHyps = append(prob.SideHyps, rcSideHyp{HypName: hname, Prop: node.Prem})
			cur = node.Concl
		default:
			prob.Goal = cur
			return true
		}
	}
}

func rcUnpackAxiomaticProblem(prob *rcProblem, root rcProp) bool {
	// Collect leading binders (including function binders `F : Nat → Nat/Int`
	// and optional Nat binders) and leading implication hypotheses in exact order.
	cur := root
	type fnAccum struct {
		def       *rcRecDef
		baseExprs map[int]rcExpr
		baseHyps  map[int]string
		baseFlip  map[int]bool
		hasStep   bool
	}
	fnMap := make(map[string]*fnAccum)
	var fnOrder []string

	for {
		switch node := cur.(type) {
		case rcForallProp:
			for _, b := range node.Binders {
				switch b.Kind {
				case rcBindNatToNat, rcBindNatToInt:
					if _, dup := fnMap[b.Name]; dup {
						return false
					}
					rt := rcTypeNat
					if b.Kind == rcBindNatToInt {
						rt = rcTypeInt
					}
					fa := &fnAccum{
						def: &rcRecDef{
							Name:     b.Name,
							RetType:  rt,
							IsLetRec: false,
						},
						baseExprs: make(map[int]rcExpr),
						baseHyps:  make(map[int]string),
						baseFlip:  make(map[int]bool),
					}
					fnMap[b.Name] = fa
					fnOrder = append(fnOrder, b.Name)
					prob.Intros = append(prob.Intros, rcIntroItem{IsBinder: true, Name: b.Name, Kind: b.Kind})
				case rcBindNat:
					prob.GoalVars = append(prob.GoalVars, b.Name)
					prob.Intros = append(prob.Intros, rcIntroItem{IsBinder: true, Name: b.Name, Kind: b.Kind})
				default:
					return false
				}
			}
			cur = node.Body
		case rcImpProp:
			hname := rcFreshName(prob.Used, "_rc_h")
			prob.Intros = append(prob.Intros, rcIntroItem{IsBinder: false, Name: hname, Prop: node.Prem})

			// Try matching base case `F c = expr` or step `∀ k, F (k + d) = expr`.
			if fname, idx, rhs, flipped, ok := rcMatchAxiomaticBaseHyp(node.Prem, fnMap); ok {
				fa := fnMap[fname]
				if _, dup := fa.baseExprs[idx]; dup {
					return false
				}
				fa.baseExprs[idx] = rhs
				fa.baseHyps[idx] = hname
				fa.baseFlip[idx] = flipped
			} else if fname, order, svar, rhs, flipped, ok := rcMatchAxiomaticStepHyp(node.Prem, fnMap); ok {
				fa := fnMap[fname]
				if fa.hasStep {
					return false
				}
				fa.hasStep = true
				fa.def.Order = order
				fa.def.StepVar = svar
				fa.def.StepExpr = rhs
				fa.def.StepHyp = hname
				fa.def.StepFlipped = flipped
			} else {
				prob.SideHyps = append(prob.SideHyps, rcSideHyp{HypName: hname, Prop: node.Prem})
			}
			cur = node.Concl
		default:
			prob.Goal = cur
			goto donePeel
		}
	}

donePeel:
	if len(fnOrder) == 0 || len(fnOrder) > 2 {
		return false
	}
	for _, fname := range fnOrder {
		fa := fnMap[fname]
		if !fa.hasStep || fa.def.Order < 1 || fa.def.Order > 3 {
			return false
		}
		if len(fa.baseExprs) != fa.def.Order {
			return false
		}
		fa.def.BaseExprs = make([]rcExpr, fa.def.Order)
		fa.def.BaseHyps = make([]string, fa.def.Order)
		fa.def.BaseFlipped = make([]bool, fa.def.Order)
		for i := 0; i < fa.def.Order; i++ {
			be, ok := fa.baseExprs[i]
			if !ok {
				return false
			}
			fa.def.BaseExprs[i] = be
			fa.def.BaseHyps[i] = fa.baseHyps[i]
			fa.def.BaseFlipped[i] = fa.baseFlip[i]
		}
		prob.Defs = append(prob.Defs, fa.def)
		prob.DefByName[fname] = fa.def
	}
	return true
}

func rcMatchAxiomaticBaseHyp[T any](prop rcProp, fnMap map[string]T) (fname string, idx int, rhs rcExpr, flipped bool, ok bool) {
	cmp, isCmp := prop.(rcCmpProp)
	if !isCmp || cmp.Op != "=" {
		return "", 0, nil, false, false
	}
	if fn, c, matched := rcMatchFnConstCall(cmp.Left, fnMap); matched {
		if rcExprIsConstant(cmp.Right) {
			return fn, c, cmp.Right, false, true
		}
	}
	if fn, c, matched := rcMatchFnConstCall(cmp.Right, fnMap); matched {
		if rcExprIsConstant(cmp.Left) {
			return fn, c, cmp.Left, true, true
		}
	}
	return "", 0, nil, false, false
}

func rcMatchFnConstCall[T any](e rcExpr, fnMap map[string]T) (string, int, bool) {
	call, ok := e.(rcCall)
	if !ok || len(call.Args) != 1 {
		return "", 0, false
	}
	if _, exists := fnMap[call.Fn]; !exists {
		return "", 0, false
	}
	lit, ok := call.Args[0].(rcIntLit)
	if !ok || !lit.Val.IsInt64() {
		return "", 0, false
	}
	v := int(lit.Val.Int64())
	if v < 0 || v > 3 {
		return "", 0, false
	}
	return call.Fn, v, true
}

func rcMatchAxiomaticStepHyp[T any](prop rcProp, fnMap map[string]T) (fname string, order int, svar string, rhs rcExpr, flipped bool, ok bool) {
	fa, isFa := prop.(rcForallProp)
	if !isFa || len(fa.Binders) != 1 || fa.Binders[0].Kind != rcBindNat {
		return "", 0, "", nil, false, false
	}
	vname := fa.Binders[0].Name
	cmp, isCmp := fa.Body.(rcCmpProp)
	if !isCmp || cmp.Op != "=" {
		return "", 0, "", nil, false, false
	}
	if fn, d, matched := rcMatchFnShiftCall(cmp.Left, vname, fnMap); matched {
		return fn, d, vname, cmp.Right, false, true
	}
	if fn, d, matched := rcMatchFnShiftCall(cmp.Right, vname, fnMap); matched {
		return fn, d, vname, cmp.Left, true, true
	}
	return "", 0, "", nil, false, false
}

func rcMatchFnShiftCall[T any](e rcExpr, vname string, fnMap map[string]T) (string, int, bool) {
	call, ok := e.(rcCall)
	if !ok || len(call.Args) != 1 {
		return "", 0, false
	}
	if _, exists := fnMap[call.Fn]; !exists {
		return "", 0, false
	}
	a, b, ok := rcExtractLinearVar(call.Args[0], vname)
	if !ok || a != 1 || b < 1 || b > 3 {
		return "", 0, false
	}
	return call.Fn, b, true
}

// rcExtractLinearVar checks if e is `a * vname + b` with a >= 0, b >= 0.
func rcExtractLinearVar(e rcExpr, vname string) (int, int, bool) {
	switch node := e.(type) {
	case rcIntLit:
		if !node.Val.IsInt64() || node.Val.Sign() < 0 {
			return 0, 0, false
		}
		return 0, int(node.Val.Int64()), true
	case rcVar:
		if node.Name == vname {
			return 1, 0, true
		}
		return 0, 0, false
	case rcBin:
		switch node.Op {
		case "+":
			a1, b1, ok1 := rcExtractLinearVar(node.Left, vname)
			a2, b2, ok2 := rcExtractLinearVar(node.Right, vname)
			if !ok1 || !ok2 {
				return 0, 0, false
			}
			return a1 + a2, b1 + b2, true
		case "*":
			a1, b1, ok1 := rcExtractLinearVar(node.Left, vname)
			a2, b2, ok2 := rcExtractLinearVar(node.Right, vname)
			if !ok1 || !ok2 {
				return 0, 0, false
			}
			if a1 == 0 {
				return b1 * a2, b1 * b2, true
			}
			if a2 == 0 {
				return a1 * b2, b1 * b2, true
			}
			return 0, 0, false
		}
	}
	return 0, 0, false
}

func rcExprIsConstant(e rcExpr) bool {
	switch node := e.(type) {
	case rcIntLit:
		return true
	case rcNeg:
		return rcExprIsConstant(node.Sub)
	case rcOfNat:
		return rcExprIsConstant(node.Sub)
	case rcToNat:
		return rcExprIsConstant(node.Sub)
	case rcAscribe:
		return rcExprIsConstant(node.Sub)
	case rcBin:
		return rcExprIsConstant(node.Left) && rcExprIsConstant(node.Right)
	default:
		return false
	}
}

// ============================================================================
// Exact big.Int Lean 4 Semantics Evaluator (Soundness Guard)
// ============================================================================

const (
	rcEvalMaxIndex = 36
	rcEvalMaxExp   = 256
	rcEvalMaxBits  = 4096
)

func rcEvaluateAndCheckSoundness(prob *rcProblem) bool {
	recVals := make(map[string][]*big.Int, len(prob.Defs))
	for _, d := range prob.Defs {
		vals := make([]*big.Int, rcEvalMaxIndex+1)
		d.Base = make([]*big.Int, d.Order)
		for i := 0; i < d.Order; i++ {
			v, ok := rcEvalExpr(d.BaseExprs[i], nil, recVals, prob.DefByName, d.RetType)
			if !ok {
				return false
			}
			if d.RetType == rcTypeNat && v.Sign() < 0 {
				return false
			}
			d.Base[i] = new(big.Int).Set(v)
			vals[i] = new(big.Int).Set(v)
		}
		recVals[d.Name] = vals
		env := map[string]*big.Int{d.StepVar: big.NewInt(0)}
		for k := 0; k <= rcEvalMaxIndex-d.Order; k++ {
			env[d.StepVar] = big.NewInt(int64(k))
			v, ok := rcEvalExpr(d.StepExpr, env, recVals, prob.DefByName, d.RetType)
			if !ok {
				return false
			}
			if d.RetType == rcTypeNat && v.Sign() < 0 {
				return false
			}
			vals[k+d.Order] = new(big.Int).Set(v)
		}
	}
	prob.RecVals = recVals

	// Check Goal over concrete values of GoalVars.
	if len(prob.GoalVars) == 1 {
		vname := prob.GoalVars[0]
		checked := 0
		for n := 0; n <= 12; n++ {
			env := map[string]*big.Int{vname: big.NewInt(int64(n))}
			sideHold := true
			for _, sh := range prob.SideHyps {
				okVal, ok := rcEvalProp(sh.Prop, env, recVals, prob.DefByName)
				if !ok {
					return false
				}
				if !okVal {
					sideHold = false
					break
				}
			}
			if !sideHold {
				continue
			}
			hold, ok := rcEvalProp(prob.Goal, env, recVals, prob.DefByName)
			if !ok || !hold {
				return false
			}
			checked++
		}
		return checked >= 6
	}

	if len(prob.GoalVars) == 2 {
		v0, v1 := prob.GoalVars[0], prob.GoalVars[1]
		checked := 0
		for a := 0; a <= 6; a++ {
			for b := 0; b <= 6; b++ {
				env := map[string]*big.Int{
					v0: big.NewInt(int64(a)),
					v1: big.NewInt(int64(b)),
				}
				sideHold := true
				for _, sh := range prob.SideHyps {
					okVal, ok := rcEvalProp(sh.Prop, env, recVals, prob.DefByName)
					if !ok {
						return false
					}
					if !okVal {
						sideHold = false
						break
					}
				}
				if !sideHold {
					continue
				}
				hold, ok := rcEvalProp(prob.Goal, env, recVals, prob.DefByName)
				if !ok || !hold {
					return false
				}
				checked++
			}
		}
		return checked >= 12
	}
	return false
}

func rcInferExprType(e rcExpr, defs map[string]*rcRecDef) rcValType {
	switch node := e.(type) {
	case rcNeg, rcOfNat:
		return rcTypeInt
	case rcToNat:
		return rcTypeNat
	case rcAscribe:
		return node.Typ
	case rcCall:
		if node.Fn == "Nat.gcd" {
			return rcTypeNat
		}
		if d, ok := defs[node.Fn]; ok {
			return d.RetType
		}
		return rcTypeNat
	case rcBin:
		if node.Op == "^" {
			return rcInferExprType(node.Left, defs)
		}
		if rcInferExprType(node.Left, defs) == rcTypeInt || rcInferExprType(node.Right, defs) == rcTypeInt {
			return rcTypeInt
		}
		return rcTypeNat
	default:
		return rcTypeNat
	}
}

func rcEvalProp(prop rcProp, env map[string]*big.Int, recVals map[string][]*big.Int, defs map[string]*rcRecDef) (bool, bool) {
	switch node := prop.(type) {
	case rcAndProp:
		l, ok := rcEvalProp(node.Left, env, recVals, defs)
		if !ok {
			return false, false
		}
		if !l {
			return false, true
		}
		return rcEvalProp(node.Right, env, recVals, defs)
	case rcOrProp:
		l, ok := rcEvalProp(node.Left, env, recVals, defs)
		if !ok {
			return false, false
		}
		if l {
			return true, true
		}
		return rcEvalProp(node.Right, env, recVals, defs)
	case rcNotProp:
		s, ok := rcEvalProp(node.Sub, env, recVals, defs)
		if !ok {
			return false, false
		}
		return !s, true
	case rcImpProp:
		p, ok := rcEvalProp(node.Prem, env, recVals, defs)
		if !ok {
			return false, false
		}
		if !p {
			return true, true
		}
		return rcEvalProp(node.Concl, env, recVals, defs)
	case rcCmpProp:
		typ := rcTypeNat
		if rcInferExprType(node.Left, defs) == rcTypeInt || rcInferExprType(node.Right, defs) == rcTypeInt {
			typ = rcTypeInt
		}
		lv, ok := rcEvalExpr(node.Left, env, recVals, defs, typ)
		if !ok {
			return false, false
		}
		rv, ok := rcEvalExpr(node.Right, env, recVals, defs, typ)
		if !ok {
			return false, false
		}
		cmp := lv.Cmp(rv)
		switch node.Op {
		case "=":
			return cmp == 0, true
		case "≠":
			return cmp != 0, true
		case "<":
			return cmp < 0, true
		case "≤":
			return cmp <= 0, true
		case ">":
			return cmp > 0, true
		case "≥":
			return cmp >= 0, true
		case "∣":
			if lv.Sign() == 0 {
				return rv.Sign() == 0, true
			}
			rem := new(big.Int).Rem(rv, lv)
			return rem.Sign() == 0, true
		default:
			return false, false
		}
	default:
		return false, false
	}
}

func rcEvalExpr(e rcExpr, env map[string]*big.Int, recVals map[string][]*big.Int, defs map[string]*rcRecDef, typ rcValType) (*big.Int, bool) {
	var res *big.Int
	switch node := e.(type) {
	case rcIntLit:
		res = new(big.Int).Set(node.Val)
	case rcVar:
		v, ok := env[node.Name]
		if !ok {
			return nil, false
		}
		res = new(big.Int).Set(v)
	case rcNeg:
		sub, ok := rcEvalExpr(node.Sub, env, recVals, defs, rcTypeInt)
		if !ok {
			return nil, false
		}
		res = new(big.Int).Neg(sub)
	case rcOfNat:
		sub, ok := rcEvalExpr(node.Sub, env, recVals, defs, rcTypeNat)
		if !ok {
			return nil, false
		}
		res = sub
	case rcToNat:
		sub, ok := rcEvalExpr(node.Sub, env, recVals, defs, rcTypeInt)
		if !ok {
			return nil, false
		}
		if sub.Sign() < 0 {
			res = big.NewInt(0)
		} else {
			res = sub
		}
	case rcAscribe:
		return rcEvalExpr(node.Sub, env, recVals, defs, node.Typ)
	case rcCall:
		if node.Fn == "Nat.gcd" && len(node.Args) == 2 {
			a, ok1 := rcEvalExpr(node.Args[0], env, recVals, defs, rcTypeNat)
			b, ok2 := rcEvalExpr(node.Args[1], env, recVals, defs, rcTypeNat)
			if !ok1 || !ok2 {
				return nil, false
			}
			if a.Sign() == 0 {
				res = new(big.Int).Set(b)
			} else if b.Sign() == 0 {
				res = new(big.Int).Set(a)
			} else {
				res = new(big.Int).GCD(nil, nil, a, b)
			}
			break
		}
		if len(node.Args) != 1 {
			return nil, false
		}
		vals, ok := recVals[node.Fn]
		if !ok {
			return nil, false
		}
		idxVal, ok := rcEvalExpr(node.Args[0], env, recVals, defs, rcTypeNat)
		if !ok || !idxVal.IsInt64() {
			return nil, false
		}
		idx := int(idxVal.Int64())
		if idx < 0 || idx >= len(vals) || vals[idx] == nil {
			return nil, false
		}
		res = new(big.Int).Set(vals[idx])
	case rcBin:
		if node.Op == "^" {
			lv, ok1 := rcEvalExpr(node.Left, env, recVals, defs, typ)
			rv, ok2 := rcEvalExpr(node.Right, env, recVals, defs, rcTypeNat)
			if !ok1 || !ok2 || !rv.IsInt64() {
				return nil, false
			}
			exp := rv.Int64()
			if exp < 0 || exp > rcEvalMaxExp {
				return nil, false
			}
			// Guard against huge bit blowup before Exp.
			if lv.BitLen() > 1 && int64(lv.BitLen())*exp > rcEvalMaxBits {
				return nil, false
			}
			res = new(big.Int).Exp(lv, rv, nil)
			break
		}
		lv, ok1 := rcEvalExpr(node.Left, env, recVals, defs, typ)
		rv, ok2 := rcEvalExpr(node.Right, env, recVals, defs, typ)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch node.Op {
		case "+":
			res = new(big.Int).Add(lv, rv)
		case "-":
			res = new(big.Int).Sub(lv, rv)
			if typ == rcTypeNat && res.Sign() < 0 {
				res.SetInt64(0)
			}
		case "*":
			res = new(big.Int).Mul(lv, rv)
		case "/":
			if rv.Sign() == 0 {
				res = big.NewInt(0)
			} else if typ == rcTypeNat {
				res = new(big.Int).Quo(lv, rv)
			} else {
				// Lean 4 Int.ediv: Euclidean division with remainder in [0, |rv|).
				_, q := rcIntEdivMod(lv, rv)
				res = q
			}
		case "%":
			if rv.Sign() == 0 {
				res = new(big.Int).Set(lv)
			} else if typ == rcTypeNat {
				res = new(big.Int).Rem(lv, rv)
			} else {
				r, _ := rcIntEdivMod(lv, rv)
				res = r
			}
		default:
			return nil, false
		}
	default:
		return nil, false
	}
	if res == nil || res.BitLen() > rcEvalMaxBits {
		return nil, false
	}
	return res, true
}

// rcIntEdivMod implements Lean 4's Int.emod / Int.ediv (Euclidean remainder in [0, |b|)).
func rcIntEdivMod(a, b *big.Int) (rem, quot *big.Int) {
	absB := new(big.Int).Abs(b)
	rem = new(big.Int).Rem(a, absB)
	if rem.Sign() < 0 {
		rem.Add(rem, absB)
	}
	num := new(big.Int).Sub(a, rem)
	quot = new(big.Int).Quo(num, b)
	return rem, quot
}

// ============================================================================
// Recurrence Classifier (Constant-Coeff Linear vs 1st-Order Accumulator)
// ============================================================================

func rcClassifyRecDef(d *rcRecDef) {
	coeffs, cnst, hasSub, ok := rcExtractLinearStep(d.StepExpr, d.Name, d.StepVar, d.Order, d.RetType)
	if ok {
		d.IsLinear = true
		d.LinCoeffs = coeffs
		d.LinConst = cnst
		d.HasNatSub = hasSub
	}
	if d.Order == 1 && rcExprMentionsFn(d.StepExpr, d.Name) {
		// Verify f only appears as `f StepVar` (not at shifted indices).
		if rcSelfCallsOnlyAtVar(d.StepExpr, d.Name, d.StepVar) {
			d.IsAccum = true
		}
	}
}

// rcExtractLinearStep decomposes `StepExpr` into ∑_{j=0}^{order-1} c_j * f(k + j) + cnst.
func rcExtractLinearStep(e rcExpr, fn, svar string, order int, typ rcValType) ([]*big.Int, *big.Int, bool, bool) {
	coeffs := make([]*big.Int, order)
	for i := range coeffs {
		coeffs[i] = big.NewInt(0)
	}
	cnst := big.NewInt(0)
	hasSub := false

	var walk func(ex rcExpr, scale *big.Int) bool
	walk = func(ex rcExpr, scale *big.Int) bool {
		switch node := ex.(type) {
		case rcIntLit:
			term := new(big.Int).Mul(scale, node.Val)
			cnst.Add(cnst, term)
			return true
		case rcNeg:
			return walk(node.Sub, new(big.Int).Neg(scale))
		case rcAscribe:
			return walk(node.Sub, scale)
		case rcCall:
			if node.Fn != fn || len(node.Args) != 1 {
				return false
			}
			a, b, ok := rcExtractLinearVar(node.Args[0], svar)
			if !ok || a != 1 || b < 0 || b >= order {
				return false
			}
			coeffs[b].Add(coeffs[b], scale)
			return true
		case rcBin:
			switch node.Op {
			case "+":
				return walk(node.Left, scale) && walk(node.Right, scale)
			case "-":
				if typ == rcTypeNat {
					hasSub = true
				}
				return walk(node.Left, scale) && walk(node.Right, new(big.Int).Neg(scale))
			case "*":
				if c, ok := rcEvalConstInt(node.Left); ok {
					return walk(node.Right, new(big.Int).Mul(scale, c))
				}
				if c, ok := rcEvalConstInt(node.Right); ok {
					return walk(node.Left, new(big.Int).Mul(scale, c))
				}
				return false
			}
		}
		return false
	}

	if !walk(e, big.NewInt(1)) {
		return nil, nil, false, false
	}
	return coeffs, cnst, hasSub, true
}

func rcEvalConstInt(e rcExpr) (*big.Int, bool) {
	if !rcExprIsConstant(e) {
		return nil, false
	}
	return rcEvalExpr(e, nil, nil, nil, rcTypeInt)
}

func rcExprMentionsFn(e rcExpr, fn string) bool {
	switch node := e.(type) {
	case rcCall:
		if node.Fn == fn {
			return true
		}
		for _, a := range node.Args {
			if rcExprMentionsFn(a, fn) {
				return true
			}
		}
	case rcBin:
		return rcExprMentionsFn(node.Left, fn) || rcExprMentionsFn(node.Right, fn)
	case rcNeg:
		return rcExprMentionsFn(node.Sub, fn)
	case rcOfNat:
		return rcExprMentionsFn(node.Sub, fn)
	case rcToNat:
		return rcExprMentionsFn(node.Sub, fn)
	case rcAscribe:
		return rcExprMentionsFn(node.Sub, fn)
	}
	return false
}

func rcPropMentionsFn(p rcProp, fn string) bool {
	switch node := p.(type) {
	case rcForallProp:
		return rcPropMentionsFn(node.Body, fn)
	case rcImpProp:
		return rcPropMentionsFn(node.Prem, fn) || rcPropMentionsFn(node.Concl, fn)
	case rcAndProp:
		return rcPropMentionsFn(node.Left, fn) || rcPropMentionsFn(node.Right, fn)
	case rcOrProp:
		return rcPropMentionsFn(node.Left, fn) || rcPropMentionsFn(node.Right, fn)
	case rcNotProp:
		return rcPropMentionsFn(node.Sub, fn)
	case rcCmpProp:
		return rcExprMentionsFn(node.Left, fn) || rcExprMentionsFn(node.Right, fn)
	}
	return false
}

func rcSelfCallsOnlyAtVar(e rcExpr, fn, vname string) bool {
	switch node := e.(type) {
	case rcCall:
		if node.Fn == fn {
			if len(node.Args) != 1 {
				return false
			}
			v, ok := node.Args[0].(rcVar)
			return ok && v.Name == vname
		}
		for _, a := range node.Args {
			if !rcSelfCallsOnlyAtVar(a, fn, vname) {
				return false
			}
		}
		return true
	case rcBin:
		return rcSelfCallsOnlyAtVar(node.Left, fn, vname) && rcSelfCallsOnlyAtVar(node.Right, fn, vname)
	case rcNeg:
		return rcSelfCallsOnlyAtVar(node.Sub, fn, vname)
	case rcOfNat:
		return rcSelfCallsOnlyAtVar(node.Sub, fn, vname)
	case rcToNat:
		return rcSelfCallsOnlyAtVar(node.Sub, fn, vname)
	case rcAscribe:
		return rcSelfCallsOnlyAtVar(node.Sub, fn, vname)
	default:
		return true
	}
}

// ============================================================================
// AST Formatting & Substitution Utilities
// ============================================================================

// rcFormatExprClean produces clean Lean 4 syntax preserving exact left-assoc AST
// so `rfl` matches original `let rec` step equations identically.
func rcFormatExprClean(e rcExpr) string {
	switch node := e.(type) {
	case rcIntLit:
		if node.Val.Sign() < 0 {
			return fmt.Sprintf("(%s)", node.Val.String())
		}
		return node.Val.String()
	case rcVar:
		return node.Name
	case rcNeg:
		return fmt.Sprintf("(-%s)", rcFormatAtom(node.Sub))
	case rcOfNat:
		return fmt.Sprintf("Int.ofNat %s", rcFormatAtom(node.Sub))
	case rcToNat:
		return fmt.Sprintf("%s.toNat", rcFormatAtom(node.Sub))
	case rcAscribe:
		return fmt.Sprintf("(%s : %s)", rcFormatExprClean(node.Sub), node.Typ.String())
	case rcCall:
		if len(node.Args) == 1 {
			return fmt.Sprintf("%s %s", node.Fn, rcFormatAtom(node.Args[0]))
		}
		parts := make([]string, len(node.Args))
		for i, a := range node.Args {
			parts[i] = rcFormatAtom(a)
		}
		return fmt.Sprintf("%s %s", node.Fn, strings.Join(parts, " "))
	case rcBin:
		return rcFormatBin(node)
	default:
		return "0"
	}
}

func rcOpPrec(op string) int {
	switch op {
	case "+", "-":
		return 1
	case "*", "/", "%":
		return 2
	case "^":
		return 3
	default:
		return 0
	}
}

func rcFormatBin(b rcBin) string {
	p := rcOpPrec(b.Op)
	lStr := rcFormatExprClean(b.Left)
	rStr := rcFormatExprClean(b.Right)
	if lb, ok := b.Left.(rcBin); ok {
		lp := rcOpPrec(lb.Op)
		if lp < p || (b.Op == "^" && lp <= p) {
			lStr = "(" + lStr + ")"
		}
	} else if _, ok := b.Left.(rcNeg); ok && p >= 3 {
		lStr = "(" + lStr + ")"
	} else if _, ok := b.Left.(rcOfNat); ok && p >= 3 {
		lStr = "(" + lStr + ")"
	}
	if rb, ok := b.Right.(rcBin); ok {
		rp := rcOpPrec(rb.Op)
		if rp < p || (b.Op != "^" && rp == p) {
			rStr = "(" + rStr + ")"
		}
	} else if _, ok := b.Right.(rcOfNat); ok && p >= 2 {
		rStr = "(" + rStr + ")"
	}
	return fmt.Sprintf("%s %s %s", lStr, b.Op, rStr)
}

func rcFormatAtom(e rcExpr) string {
	switch node := e.(type) {
	case rcIntLit:
		if node.Val.Sign() < 0 {
			return fmt.Sprintf("(%s)", node.Val.String())
		}
		return node.Val.String()
	case rcVar:
		return node.Name
	default:
		return "(" + rcFormatExprClean(e) + ")"
	}
}

func rcFormatProp(p rcProp) string {
	switch node := p.(type) {
	case rcForallProp:
		parts := make([]string, len(node.Binders))
		for i, b := range node.Binders {
			parts[i] = fmt.Sprintf("(%s : %s)", b.Name, b.Kind.String())
		}
		return fmt.Sprintf("∀ %s, %s", strings.Join(parts, " "), rcFormatProp(node.Body))
	case rcImpProp:
		l := rcFormatProp(node.Prem)
		if _, isFa := node.Prem.(rcForallProp); isFa {
			l = "(" + l + ")"
		} else if _, isImp := node.Prem.(rcImpProp); isImp {
			l = "(" + l + ")"
		}
		return fmt.Sprintf("%s → %s", l, rcFormatProp(node.Concl))
	case rcAndProp:
		l := rcFormatProp(node.Left)
		r := rcFormatProp(node.Right)
		if _, isOr := node.Left.(rcOrProp); isOr {
			l = "(" + l + ")"
		}
		if _, isOr := node.Right.(rcOrProp); isOr {
			r = "(" + r + ")"
		}
		return fmt.Sprintf("%s ∧ %s", l, r)
	case rcOrProp:
		return fmt.Sprintf("%s ∨ %s", rcFormatProp(node.Left), rcFormatProp(node.Right))
	case rcNotProp:
		return fmt.Sprintf("¬ (%s)", rcFormatProp(node.Sub))
	case rcCmpProp:
		return fmt.Sprintf("%s %s %s", rcFormatExprClean(node.Left), node.Op, rcFormatExprClean(node.Right))
	default:
		return "True"
	}
}

func rcSubstExpr(e rcExpr, vname string, rep rcExpr) rcExpr {
	switch node := e.(type) {
	case rcVar:
		if node.Name == vname {
			return rep
		}
		return node
	case rcIntLit:
		return node
	case rcNeg:
		return rcNeg{Sub: rcSubstExpr(node.Sub, vname, rep)}
	case rcOfNat:
		return rcOfNat{Sub: rcSubstExpr(node.Sub, vname, rep)}
	case rcToNat:
		return rcToNat{Sub: rcSubstExpr(node.Sub, vname, rep)}
	case rcAscribe:
		return rcAscribe{Sub: rcSubstExpr(node.Sub, vname, rep), Typ: node.Typ}
	case rcBin:
		return rcBin{Op: node.Op, Left: rcSubstExpr(node.Left, vname, rep), Right: rcSubstExpr(node.Right, vname, rep)}
	case rcCall:
		args := make([]rcExpr, len(node.Args))
		for i, a := range node.Args {
			args[i] = rcSubstExpr(a, vname, rep)
		}
		return rcCall{Fn: node.Fn, Args: args}
	default:
		return e
	}
}

func rcSubstProp(p rcProp, vname string, rep rcExpr) rcProp {
	switch node := p.(type) {
	case rcForallProp:
		for _, b := range node.Binders {
			if b.Name == vname {
				return node
			}
		}
		return rcForallProp{Binders: node.Binders, Body: rcSubstProp(node.Body, vname, rep)}
	case rcImpProp:
		return rcImpProp{Prem: rcSubstProp(node.Prem, vname, rep), Concl: rcSubstProp(node.Concl, vname, rep)}
	case rcAndProp:
		return rcAndProp{Left: rcSubstProp(node.Left, vname, rep), Right: rcSubstProp(node.Right, vname, rep)}
	case rcOrProp:
		return rcOrProp{Left: rcSubstProp(node.Left, vname, rep), Right: rcSubstProp(node.Right, vname, rep)}
	case rcNotProp:
		return rcNotProp{Sub: rcSubstProp(node.Sub, vname, rep)}
	case rcCmpProp:
		return rcCmpProp{Op: node.Op, Left: rcSubstExpr(node.Left, vname, rep), Right: rcSubstExpr(node.Right, vname, rep)}
	default:
		return p
	}
}

// rcFoldConstNat folds constant Nat addition/multiplication inside call arguments
// (e.g., `0 + 2 -> 2`, `1 + 1 -> 2`) so concrete `have` types match `f 2` identically.
func rcFoldConstNat(e rcExpr) rcExpr {
	switch node := e.(type) {
	case rcBin:
		l := rcFoldConstNat(node.Left)
		r := rcFoldConstNat(node.Right)
		ll, okL := l.(rcIntLit)
		rl, okR := r.(rcIntLit)
		if okL && okR {
			switch node.Op {
			case "+":
				return rcIntLit{Val: new(big.Int).Add(ll.Val, rl.Val)}
			case "*":
				return rcIntLit{Val: new(big.Int).Mul(ll.Val, rl.Val)}
			case "-":
				diff := new(big.Int).Sub(ll.Val, rl.Val)
				if diff.Sign() < 0 {
					diff.SetInt64(0)
				}
				return rcIntLit{Val: diff}
			}
		}
		return rcBin{Op: node.Op, Left: l, Right: r}
	case rcCall:
		args := make([]rcExpr, len(node.Args))
		for i, a := range node.Args {
			args[i] = rcFoldConstNat(a)
		}
		return rcCall{Fn: node.Fn, Args: args}
	case rcNeg:
		return rcNeg{Sub: rcFoldConstNat(node.Sub)}
	case rcOfNat:
		return rcOfNat{Sub: rcFoldConstNat(node.Sub)}
	case rcToNat:
		return rcToNat{Sub: rcFoldConstNat(node.Sub)}
	case rcAscribe:
		return rcAscribe{Sub: rcFoldConstNat(node.Sub), Typ: node.Typ}
	default:
		return e
	}
}

func rcVarPlus(vname string, offset int) rcExpr {
	if offset == 0 {
		return rcVar{Name: vname}
	}
	return rcBin{Op: "+", Left: rcVar{Name: vname}, Right: rcIntLit{Val: big.NewInt(int64(offset))}}
}

func rcExprPlus(e rcExpr, offset int) rcExpr {
	if offset == 0 {
		return e
	}
	return rcBin{Op: "+", Left: e, Right: rcIntLit{Val: big.NewInt(int64(offset))}}
}

// ============================================================================
// Wrapper for Inline `let rec` -> Anonymous Axiomatic `have _rc_main`
// ============================================================================

func rcWrapLetRecProof(prob *rcProblem, coreProof string) string {
	mainName := rcFreshName(prob.Used, "_rc_main")
	var sig strings.Builder
	var rflLines []string

	// Determine equation ordering: if Defs[0] does not appear in RawBodyProp
	// (only inside Defs[1]), emit Defs[1]'s equations first so `apply` + `rfl`
	// unifies Defs[0] via Defs[1]'s step before checking Defs[0]'s base cases.
	eqOrder := make([]*rcRecDef, len(prob.Defs))
	copy(eqOrder, prob.Defs)
	if len(eqOrder) == 2 && !rcPropMentionsFn(prob.RawBodyProp, eqOrder[0].Name) {
		eqOrder[0], eqOrder[1] = eqOrder[1], eqOrder[0]
	}

	// Bind all function variables first.
	for _, d := range prob.Defs {
		fmt.Fprintf(&sig, "∀ (%s : Nat → %s), ", d.Name, d.RetType.String())
	}
	// Emit base & step equations in eqOrder.
	for _, d := range eqOrder {
		for i := 0; i < d.Order; i++ {
			fmt.Fprintf(&sig, "%s %d = %s → ", d.Name, i, rcFormatExprClean(d.BaseExprs[i]))
			rflLines = append(rflLines, "· rfl")
		}
		fmt.Fprintf(&sig, "(∀ %s : Nat, %s (%s + %d) = %s) → ",
			d.StepVar, d.Name, d.StepVar, d.Order, rcFormatExprClean(d.StepExpr))
		rflLines = append(rflLines, "· intro _; rfl")
	}
	sig.WriteString(rcFormatProp(prob.RawBodyProp))

	var sb strings.Builder
	fmt.Fprintf(&sb, "have %s : %s := by\n", mainName, sig.String())
	for _, line := range strings.Split(strings.TrimRight(coreProof, "\n"), "\n") {
		if strings.TrimSpace(line) == "" {
			continue
		}
		sb.WriteString("  ")
		sb.WriteString(line)
		sb.WriteByte('\n')
	}
	fmt.Fprintf(&sb, "apply %s\n", mainName)
	for _, rl := range rflLines {
		sb.WriteString(rl)
		sb.WriteByte('\n')
	}
	return strings.TrimRight(sb.String(), "\n")
}

// ============================================================================
// Axiomatic Core Dispatcher & Conjunction Orchestrator
// ============================================================================

// rcCtx holds the live Lean 4 local context names for the axiomatic proof.
type rcCtx struct {
	prob        *rcProblem
	stepHyps    map[string]string
	baseHyps    map[string][]string
	extraLemmas []rcExtraLemma // previously proved conjuncts / derived order reductions
	allHypNames []string       // quantified / top-level hyp names to clear before `grind`
	threshold   int            // >= 0 if side hyp `n >= T` was peeled
	threshHyp   string
}

type rcExtraLemma struct {
	Name   string
	Prop   rcProp
	Def    *rcRecDef // non-nil if this lemma defines an order-1 reduction `f (k+1) = a*f k + b`
	Ord1Fn string
	Ord1A  *big.Int
	Ord1B  *big.Int
}

func rcSynthAxiomaticCore(prob *rcProblem) (string, bool) {
	ctx := &rcCtx{
		prob:     prob,
		stepHyps: make(map[string]string),
		baseHyps: make(map[string][]string),
	}

	var introNames []string
	var flipLines []string

	if prob.IsLetRec {
		// Match the exact binder/equation order produced by rcWrapLetRecProof.
		eqOrder := make([]*rcRecDef, len(prob.Defs))
		copy(eqOrder, prob.Defs)
		if len(eqOrder) == 2 && !rcPropMentionsFn(prob.RawBodyProp, eqOrder[0].Name) {
			eqOrder[0], eqOrder[1] = eqOrder[1], eqOrder[0]
		}
		for _, d := range prob.Defs {
			introNames = append(introNames, d.Name)
		}
		for _, d := range eqOrder {
			d.BaseHyps = make([]string, d.Order)
			for i := 0; i < d.Order; i++ {
				h := rcFreshName(prob.Used, fmt.Sprintf("_rc_%s_b%d", d.Name, i))
				d.BaseHyps[i] = h
				introNames = append(introNames, h)
				ctx.allHypNames = append(ctx.allHypNames, h)
			}
			hs := rcFreshName(prob.Used, fmt.Sprintf("_rc_%s_step", d.Name))
			d.StepHyp = hs
			introNames = append(introNames, hs)
			ctx.allHypNames = append(ctx.allHypNames, hs)
			ctx.baseHyps[d.Name] = d.BaseHyps
			ctx.stepHyps[d.Name] = d.StepHyp
		}
		for _, gv := range prob.GoalVars {
			introNames = append(introNames, gv)
		}
		for _, sh := range prob.SideHyps {
			introNames = append(introNames, sh.HypName)
		}
	} else {
		for _, it := range prob.Intros {
			introNames = append(introNames, it.Name)
			if !it.IsBinder {
				ctx.allHypNames = append(ctx.allHypNames, it.Name)
			}
		}
		for _, d := range prob.Defs {
			ctx.baseHyps[d.Name] = make([]string, d.Order)
			for i := 0; i < d.Order; i++ {
				h := d.BaseHyps[i]
				if d.BaseFlipped[i] {
					hf := rcFreshName(prob.Used, fmt.Sprintf("_rc_%s_b%d", d.Name, i))
					flipLines = append(flipLines, fmt.Sprintf("have %s : %s %d = %s := %s.symm",
						hf, d.Name, i, rcFormatExprClean(d.BaseExprs[i]), h))
					ctx.baseHyps[d.Name][i] = hf
					ctx.allHypNames = append(ctx.allHypNames, hf)
				} else {
					ctx.baseHyps[d.Name][i] = h
				}
			}
			if d.StepFlipped {
				hs := rcFreshName(prob.Used, fmt.Sprintf("_rc_%s_step", d.Name))
				flipLines = append(flipLines, fmt.Sprintf("have %s : ∀ %s : Nat, %s (%s + %d) = %s := fun %s => (%s %s).symm",
					hs, d.StepVar, d.Name, d.StepVar, d.Order, rcFormatExprClean(d.StepExpr), d.StepVar, d.StepHyp, d.StepVar))
				ctx.stepHyps[d.Name] = hs
				ctx.allHypNames = append(ctx.allHypNames, hs)
			} else {
				ctx.stepHyps[d.Name] = d.StepHyp
			}
		}
	}

	// Check side hypotheses: support single threshold `n >= T` / `T <= n` / `n > T-1`
	// when len(GoalVars) == 1. Decline unrecognized side hypotheses safely.
	if len(prob.SideHyps) > 0 {
		if len(prob.GoalVars) != 1 || len(prob.SideHyps) > 1 {
			return "", false
		}
		T, ok := rcMatchThresholdHyp(prob.SideHyps[0].Prop, prob.GoalVars[0])
		if !ok || T < 0 || T > 10 {
			return "", false
		}
		ctx.threshold = T
		ctx.threshHyp = prob.SideHyps[0].HypName
	}

	var bodyLines []string
	bodyLines = append(bodyLines, "intro "+strings.Join(introNames, " "))
	bodyLines = append(bodyLines, flipLines...)

	// If there is a threshold hypothesis `n >= T` (with T >= 1), shift `n = m + T`
	// and solve the shifted goal for all `m : Nat`.
	targetGoal := prob.Goal
	targetVars := prob.GoalVars
	if ctx.threshold > 0 && len(targetVars) == 1 {
		v := targetVars[0]
		mVar := rcFreshName(prob.Used, "_rc_m")
		bodyLines = append(bodyLines,
			fmt.Sprintf("obtain ⟨%s, rfl⟩ := Nat.exists_eq_add_of_le (show %d ≤ %s by omega)", mVar, ctx.threshold, v),
		)
		// Note: `Nat.exists_eq_add_of_le` substitutes `v := T + mVar`.
		targetGoal = rcSubstProp(targetGoal, v, rcBin{Op: "+", Left: rcIntLit{Val: big.NewInt(int64(ctx.threshold))}, Right: rcVar{Name: mVar}})
		targetVars = []string{mVar}
	}

	proofLines, ok := rcSynthGoal(ctx, targetVars, targetGoal)
	if !ok {
		return "", false
	}
	bodyLines = append(bodyLines, proofLines...)
	return strings.Join(bodyLines, "\n"), true
}

func rcMatchThresholdHyp(p rcProp, vname string) (int, bool) {
	cmp, ok := p.(rcCmpProp)
	if !ok {
		return 0, false
	}
	lv, lIsVar := cmp.Left.(rcVar)
	rv, rIsVar := cmp.Right.(rcVar)
	ll, lIsLit := cmp.Left.(rcIntLit)
	rl, rIsLit := cmp.Right.(rcIntLit)
	switch {
	case lIsVar && lv.Name == vname && rIsLit && rl.Val.IsInt64():
		c := int(rl.Val.Int64())
		switch cmp.Op {
		case "≥":
			return c, true
		case ">":
			return c + 1, true
		}
	case rIsVar && rv.Name == vname && lIsLit && ll.Val.IsInt64():
		c := int(ll.Val.Int64())
		switch cmp.Op {
		case "≤":
			return c, true
		case "<":
			return c + 1, true
		}
	}
	return 0, false
}

// rcSynthGoal dispatches a goal (possibly a conjunction) across Engines R1, R2, R3.
func rcSynthGoal(ctx *rcCtx, vars []string, goal rcProp) ([]string, bool) {
	// 2-variable goals (e.g., general addition laws `∀ m k, f(m + k + s) = ...`):
	if len(vars) == 2 {
		return rcSynthBinaryAdditionGoal(ctx, vars[0], vars[1], goal)
	}

	v := vars[0]

	// First: if the goal is a conjunction, try coupled stride-s parity-split
	// induction (e.g., Jacobsthal `3*jac(2*k)+1 = 2^(2*k) ∧ 3*jac(2*k+1) = 2^(2*k+1)+1`).
	if _, isAnd := goal.(rcAndProp); isAnd {
		if lines, ok := rcSynthParityCoupled(ctx, v, goal); ok {
			return lines, true
		}
		// Otherwise split into independent conjuncts and thread each proved
		// conjunct into ctx.extraLemmas so later conjuncts can leverage it!
		conjuncts := rcFlattenAnd(goal)
		if len(conjuncts) >= 2 && len(conjuncts) <= 4 {
			if lines, ok := rcSynthConjuncts(ctx, v, conjuncts); ok {
				return lines, true
			}
		}
		return nil, false
	}

	return rcSynthAtomicGoal(ctx, v, goal)
}

func rcFlattenAnd(p rcProp) []rcProp {
	if a, ok := p.(rcAndProp); ok {
		return append(rcFlattenAnd(a.Left), rcFlattenAnd(a.Right)...)
	}
	return []rcProp{p}
}

func rcSynthConjuncts(ctx *rcCtx, v string, conjuncts []rcProp) ([]string, bool) {
	// Save extraLemmas snapshot so partial failures leave ctx untouched.
	savedExtras := append([]rcExtraLemma(nil), ctx.extraLemmas...)
	savedHyps := append([]string(nil), ctx.allHypNames...)

	var lines []string
	lemNames := make([]string, len(conjuncts))
	for i, conj := range conjuncts {
		kVar := rcFreshName(ctx.prob.Used, "_rc_k")
		conjK := rcSubstProp(conj, v, rcVar{Name: kVar})
		subLines, ok := rcSynthAtomicGoal(ctx, kVar, conjK)
		if !ok {
			ctx.extraLemmas = savedExtras
			ctx.allHypNames = savedHyps
			return nil, false
		}
		lname := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_c%d", i))
		lemNames[i] = lname
		lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %s := by", lname, kVar, rcFormatProp(conjK)))
		lines = append(lines, fmt.Sprintf("  intro %s", kVar))
		for _, sl := range subLines {
			lines = append(lines, "  "+sl)
		}

		// Record proved conjunct in ctx.extraLemmas; detect order-1 reduction `f(k+1) = a*f k + b`.
		el := rcExtraLemma{Name: lname, Prop: conjK}
		if fn, a, b, isOrd1 := rcMatchOrder1Reduction(conjK, kVar, ctx.prob.DefByName); isOrd1 {
			el.Ord1Fn = fn
			el.Ord1A = a
			el.Ord1B = b
		}
		ctx.extraLemmas = append(ctx.extraLemmas, el)
		ctx.allHypNames = append(ctx.allHypNames, lname)
	}

	// Reassemble right-nested `⟨c0 v, ⟨c1 v, ...⟩⟩`.
	expr := fmt.Sprintf("%s %s", lemNames[len(lemNames)-1], v)
	for i := len(lemNames) - 2; i >= 0; i-- {
		expr = fmt.Sprintf("⟨%s %s, %s⟩", lemNames[i], v, expr)
	}
	lines = append(lines, "exact "+expr)
	return lines, true
}

func rcMatchOrder1Reduction(p rcProp, kVar string, defs map[string]*rcRecDef) (string, *big.Int, *big.Int, bool) {
	cmp, ok := p.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return "", nil, nil, false
	}
	call, ok := cmp.Left.(rcCall)
	if !ok || len(call.Args) != 1 {
		return "", nil, nil, false
	}
	d, exists := defs[call.Fn]
	if !exists {
		return "", nil, nil, false
	}
	a, b, ok := rcExtractLinearVar(call.Args[0], kVar)
	if !ok || a != 1 || b != 1 {
		return "", nil, nil, false
	}
	coeffs, cnst, hasSub, ok := rcExtractLinearStep(cmp.Right, call.Fn, kVar, 1, d.RetType)
	if !ok || hasSub || len(coeffs) != 1 || coeffs[0].Sign() < 0 || cnst.Sign() < 0 {
		return "", nil, nil, false
	}
	return call.Fn, coeffs[0], cnst, true
}

// rcSynthAtomicGoal dispatches a single (non-conjunction) 1-variable goal across Engines R1, R2, R3.
func rcSynthAtomicGoal(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	// Engine R2-A: Consecutive GCD coprimality (`Nat.gcd (f (n+1)) (f n) = G`).
	if lines, ok := rcSynthConsecutiveGCD(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R2-E: Finite-state periodic modular / divisibility invariants.
	if lines, ok := rcSynthPeriodicMod(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R3-C: General bilinear addition law & index-doubling identities (`f(2*n + o)`).
	if lines, ok := rcSynthIndexDoubling(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R2-F: Nonlinear 1st-order Nat recurrences (coprimality & lower bounds, e.g. Sylvester).
	if lines, ok := rcSynthNonlinearOrder1(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R1: 1st-order telescoping accumulator induction (single or dual `let rec`).
	if lines, ok := rcSynthAccum(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R3-B: Dual-recurrence Cayley-Hamilton shift-matrix invariants (Lucas-Fib, Pell-Comp).
	if lines, ok := rcSynthDualShiftInvariant(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R3-A: Direct single-recurrence companion-matrix quadratic invariants (Cassini, etc.).
	if lines, ok := rcSynthSingleCompanionInvariant(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R2-B: Order-2 order-reduction linear identity (`u (n + 1) = a * u n + b`).
	if lines, ok := rcSynthOrderReduction(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R2-D: Order-2 linear Nat-subtraction exponential lower bounds (`f n ≥ r ^ n`).
	if lines, ok := rcSynthNatSubExpBound(ctx, v, goal); ok {
		return lines, true
	}

	// Engine R2-C: Order-d tuple induction (closed forms, char roots, exponential & lower bounds).
	if lines, ok := rcSynthTupleInduction(ctx, v, goal); ok {
		return lines, true
	}

	return nil, false
}

// ============================================================================
// Engine R1 — 1st-Order Telescoping Accumulator Induction
// ============================================================================

func rcSynthAccum(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	// Find the 1st-order accumulator recurrence referenced in goal.
	var acc *rcRecDef
	var helpers []*rcRecDef
	for _, d := range ctx.prob.Defs {
		if d.IsAccum && d.Order == 1 && rcPropMentionsFn(goal, d.Name) {
			if acc != nil {
				helpers = append(helpers, acc)
			}
			acc = d
		} else {
			helpers = append(helpers, d)
		}
	}
	if acc == nil {
		return nil, false
	}

	// Decline if goal contains doubled/scaled indices `acc (2 * v)` or `helper (2 * v)`
	// (those belong to R2/R3).
	if rcPropHasScaledCall(goal, v, ctx.prob.DefByName) {
		return nil, false
	}

	// Check max shift on `acc` and on any helper recurrence.
	accShifts := rcCollectFnShifts(goal, acc.Name, v)
	if len(accShifts) == 0 {
		return nil, false
	}
	maxAccShift := rcMaxInt(accShifts)
	if maxAccShift > 2 {
		return nil, false
	}

	// Collect any exact Nat divisions `num(v) / d` in acc.StepExpr and goal.
	stepAtV := rcSubstExpr(acc.StepExpr, acc.StepVar, rcVar{Name: v})
	divExprs := rcCollectConstDivs(stepAtV, v)
	divExprs = append(divExprs, rcCollectConstDivsInProp(goal, v)...)
	divExprs = append(divExprs, rcCollectConstDivsInProp(rcSubstProp(goal, v, rcVarPlus(v, 1)), v)...)
	divExprs = rcDedupeDivs(divExprs)

	// Verify every division is exact polynomial divisibility in Z[v].
	type exactDivInfo struct {
		num   rcExpr
		d     int
		quots []rcExpr // for r = 0..d-1, polynomial Q_r(v / d) such that num = d * Q_r
	}
	var exactDivs []exactDivInfo
	for _, dv := range divExprs {
		quots, ok := rcComputePolyDivQuotients(dv.num, v, dv.d)
		if !ok {
			return nil, false
		}
		exactDivs = append(exactDivs, exactDivInfo{num: dv.num, d: dv.d, quots: quots})
	}

	// Check if goal contains `v - c` (constant Nat subtraction on the induction var).
	maxVarSub := rcMaxNatVarSubInProp(goal, v)
	if maxVarSub > 3 {
		return nil, false
	}

	// Collect helper shift requirements for base & step.
	type helperReq struct {
		def      *rcRecDef
		maxShift int
	}
	var hReqs []helperReq
	for _, h := range helpers {
		shifts := rcCollectFnShifts(goal, h.Name, v)
		shifts = append(shifts, rcCollectFnShifts(rcSubstProp(goal, v, rcVarPlus(v, 1)), h.Name, v)...)
		shifts = append(shifts, rcCollectFnShiftsInExpr(stepAtV, h.Name, v)...)
		if len(shifts) > 0 {
			hReqs = append(hReqs, helperReq{def: h, maxShift: rcMaxInt(shifts)})
		}
	}

	// Collect constant exponential bases `b ^ (... v ...)` in step & goal.
	powBases := rcCollectPowBasesInProp(goal, v)
	powBases = append(powBases, rcCollectPowBasesInExpr(stepAtV, v)...)
	powBases = rcDedupeBigInts(powBases)

	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")
	var lines []string

	// Precompute concrete base values needed at v = 0 (and v = 1..maxVarSub if splitting).
	maxConcAcc := maxAccShift + maxVarSub
	for i := acc.Order; i <= maxConcAcc; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, acc, i)...)
	}
	for _, hr := range hReqs {
		maxConcH := hr.maxShift + maxVarSub
		for i := hr.def.Order; i <= maxConcH; i++ {
			lines = append(lines, rcEmitConcreteStepVal(ctx, hr.def, i)...)
		}
	}

	lines = append(lines, fmt.Sprintf("induction %s with", v))

	// Base case: v = 0
	var zeroLines []string
	if len(exactDivs) > 0 {
		// Concrete ground equality at 0.
		zeroLines = append(zeroLines, rcEmitClearAll(ctx))
		zeroLines = append(zeroLines, "grind")
	} else {
		zeroLines = append(zeroLines, rcEmitClearAll(ctx))
		zeroLines = append(zeroLines, "grind")
	}
	lines = append(lines, "| zero =>")
	for _, zl := range zeroLines {
		if zl != "" {
			lines = append(lines, "  "+zl)
		}
	}

	// Inductive step: succ v ih
	lines = append(lines, fmt.Sprintf("| succ %s %s =>", v, ihName))

	// Instantiate acc step for shifts 0..maxAccShift.
	for j := 0; j <= maxAccShift; j++ {
		arg := rcVarPlus(v, j)
		hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_as%d", j))
		lhsIdx := rcVarPlus(v, j+1)
		rhs := rcSubstExpr(acc.StepExpr, acc.StepVar, arg)
		lines = append(lines, fmt.Sprintf("  have %s : %s (%s) = %s := %s (%s)",
			hs, acc.Name, rcFormatExprClean(lhsIdx), rcFormatExprClean(rhs), ctx.stepHyps[acc.Name], rcFormatExprClean(arg)))
	}

	// Instantiate helper step equations up to maxShift.
	for _, hr := range hReqs {
		for j := 0; j+hr.def.Order <= hr.maxShift; j++ {
			arg := rcVarPlus(v, j)
			lhsIdx := rcVarPlus(v, j+hr.def.Order)
			rhs := rcSubstExpr(hr.def.StepExpr, hr.def.StepVar, arg)
			hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_hs_%s_%d", hr.def.Name, j))
			lines = append(lines, fmt.Sprintf("  have %s : %s (%s) = %s := %s (%s)",
				hs, hr.def.Name, rcFormatExprClean(lhsIdx), rcFormatExprClean(rhs), ctx.stepHyps[hr.def.Name], rcFormatExprClean(arg)))
		}
	}

	// Emit power-successor lemmas for any exponential bases.
	for _, b := range powBases {
		if b.Sign() >= 0 {
			hp := rcFreshName(ctx.prob.Used, "_rc_pw")
			lines = append(lines, fmt.Sprintf("  have %s : %s ^ (%s + 1) = %s ^ %s * %s := Nat.pow_succ %s %s",
				hp, b.String(), v, b.String(), v, b.String(), b.String(), v))
		}
	}

	// Clear quantified hypotheses before `grind` / division proofs.
	if cl := rcEmitClearAll(ctx); cl != "" {
		lines = append(lines, "  "+cl)
	}

	// Emit exact division elimination lemmas `d * (num / d) = num`.
	for idx, dv := range exactDivs {
		hdiv := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_div%d", idx))
		hmod := rcFreshName(ctx.prob.Used, "_rc_hm")
		hq := rcFreshName(ctx.prob.Used, "_rc_hq")
		hr := rcFreshName(ctx.prob.Used, "_rc_hr")
		hev := rcFreshName(ctx.prob.Used, "_rc_ev")

		var disj []string
		var rNames []string
		for r := 0; r < dv.d; r++ {
			disj = append(disj, fmt.Sprintf("%s %% %d = %d", v, dv.d, r))
			rNames = append(rNames, hr)
		}
		lines = append(lines, fmt.Sprintf("  have %s : %d * ((%s) / %d) = %s := by",
			hdiv, dv.d, rcFormatExprClean(dv.num), dv.d, rcFormatExprClean(dv.num)))
		lines = append(lines, fmt.Sprintf("    have %s : %s := by omega", hmod, strings.Join(disj, " ∨ ")))
		lines = append(lines, fmt.Sprintf("    have %s : %s = %d * (%s / %d) + %s %% %d := (Nat.div_add_mod %s %d).symm",
			hq, v, dv.d, v, dv.d, v, dv.d, v, dv.d))
		lines = append(lines, fmt.Sprintf("    rcases %s with %s", hmod, strings.Join(rNames, " | ")))
		for r := 0; r < dv.d; r++ {
			lines = append(lines, fmt.Sprintf("    · have %s : %s = %d * (%s) := by grind",
				hev, rcFormatExprClean(dv.num), dv.d, rcFormatExprClean(dv.quots[r])))
			lines = append(lines, fmt.Sprintf("      rw [%s, Nat.mul_div_right _ (by decide)]", hev))
		}
	}

	// If goal has `v - c` Nat subtraction, split `v` for `0..c-1` so `(m + c) - c` reduces cleanly.
	if maxVarSub > 0 {
		lines = append(lines, rcEmitNatSubSplit(v, maxVarSub, "  ", ctx.prob.Used)...)
	} else if cmp, okC := goal.(rcCmpProp); okC && cmp.Op == "=" && acc.RetType == rcTypeNat {
		lines = append(lines, "  first | grind | (have _rc_ihi := congrArg Int.ofNat "+ihName+"; apply Int.ofNat.inj; grind)")
	} else {
		lines = append(lines, "  grind")
	}

	return lines, true
}

func rcEmitNatSubSplit(v string, depth int, indent string, used map[string]bool) []string {
	if depth <= 0 {
		return []string{indent + "grind"}
	}
	mVar := rcFreshName(used, "_rc_m")
	var lines []string
	lines = append(lines, fmt.Sprintf("%scases %s with", indent, v))
	lines = append(lines, fmt.Sprintf("%s| zero => grind", indent))
	lines = append(lines, fmt.Sprintf("%s| succ %s =>", indent, mVar))
	lines = append(lines, rcEmitNatSubSplit(mVar, depth-1, indent+"  ", used)...)
	return lines
}

// ============================================================================
// Engine R2-A — Consecutive GCD Coprimality / Constant GCD
// ============================================================================

func rcSynthConsecutiveGCD(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}
	var gcdCall rcCall
	var targetConst *big.Int
	if c, isCall := cmp.Left.(rcCall); isCall && c.Fn == "Nat.gcd" && len(c.Args) == 2 {
		if val, ok := rcEvalConstInt(cmp.Right); ok && val.Sign() >= 0 {
			gcdCall = c
			targetConst = val
		}
	} else if c, isCall := cmp.Right.(rcCall); isCall && c.Fn == "Nat.gcd" && len(c.Args) == 2 {
		if val, ok := rcEvalConstInt(cmp.Left); ok && val.Sign() >= 0 {
			gcdCall = c
			targetConst = val
		}
	}
	if targetConst == nil {
		return nil, false
	}

	// Check args are `f (v + 1)` and `f v` (in either order).
	c0, ok0 := gcdCall.Args[0].(rcCall)
	c1, ok1 := gcdCall.Args[1].(rcCall)
	if !ok0 || !ok1 || c0.Fn != c1.Fn || len(c0.Args) != 1 || len(c1.Args) != 1 {
		return nil, false
	}
	d, exists := ctx.prob.DefByName[c0.Fn]
	if !exists || d.RetType != rcTypeNat || !d.IsLinear || d.Order != 2 || d.HasNatSub {
		return nil, false
	}
	// Require f(k + 2) = c1 * f(k + 1) + 1 * f(k) with c1 >= 0, LinConst == 0.
	if d.LinConst.Sign() != 0 || d.LinCoeffs[0].Cmp(big.NewInt(1)) != 0 || d.LinCoeffs[1].Sign() < 0 {
		return nil, false
	}
	// Verify base gcd matches targetConst.
	g0 := new(big.Int).GCD(nil, nil, d.Base[0], d.Base[1])
	if g0.Cmp(targetConst) != 0 {
		return nil, false
	}

	a0, b0, okA0 := rcExtractLinearVar(c0.Args[0], v)
	a1, b1, okA1 := rcExtractLinearVar(c1.Args[0], v)
	if !okA0 || !okA1 || a0 != 1 || a1 != 1 {
		return nil, false
	}
	var hiFirst bool
	var baseShift int
	if b0 == b1+1 {
		hiFirst = true
		baseShift = b1
	} else if b1 == b0+1 {
		hiFirst = false
		baseShift = b0
	} else {
		return nil, false
	}

	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")
	hsName := rcFreshName(ctx.prob.Used, "_rc_hs")
	hreName := rcFreshName(ctx.prob.Used, "_rc_hre")
	c1Str := d.LinCoeffs[1].String()

	var lines []string
	// Precompute concrete base values if baseShift > 0.
	for i := d.Order; i <= baseShift+1; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, d, i)...)
	}

	lines = append(lines, fmt.Sprintf("induction %s with", v))
	lines = append(lines, "| zero =>")
	lines = append(lines, "  "+rcZeroSimp)
	lines = append(lines, fmt.Sprintf("  rw [%s, %s]", ctx.baseHyps[d.Name][0], ctx.baseHyps[d.Name][1]))
	if baseShift > 0 {
		lines = append(lines, "  grind")
	} else {
		lines = append(lines, "  decide")
	}

	lines = append(lines, fmt.Sprintf("| succ %s %s =>", v, ihName))
	arg := rcVarPlus(v, baseShift)
	idxHi := rcExprPlus(rcVarPlus(v, baseShift), 2)
	// Match Lean's exact successor syntax `(v + 1) + 1` when baseShift == 0.
	var lhsIdxStr, midIdxStr, loIdxStr string
	if baseShift == 0 {
		lhsIdxStr = fmt.Sprintf("%s + 1 + 1", v)
		midIdxStr = fmt.Sprintf("%s + 1", v)
		loIdxStr = v
	} else {
		lhsIdxStr = rcFormatExprClean(idxHi)
		midIdxStr = rcFormatExprClean(rcVarPlus(v, baseShift+1))
		loIdxStr = rcFormatExprClean(arg)
	}
	rhsStep := rcSubstExpr(d.StepExpr, d.StepVar, arg)
	lines = append(lines, fmt.Sprintf("  have %s : %s (%s) = %s := %s (%s)",
		hsName, d.Name, lhsIdxStr, rcFormatExprClean(rhsStep), ctx.stepHyps[d.Name], rcFormatExprClean(arg)))
	lines = append(lines, fmt.Sprintf("  have %s : %s (%s) = %s (%s) + %s * %s (%s) := by omega",
		hreName, d.Name, lhsIdxStr, d.Name, loIdxStr, c1Str, d.Name, midIdxStr))

	// Handle flipped equality `G = Nat.gcd ...` via `Eq.symm` if needed.
	_, leftIsCall := cmp.Left.(rcCall)
	if !leftIsCall {
		lines = append(lines, "  symm")
	}
	if hiFirst {
		lines = append(lines, fmt.Sprintf("  rw [%s, Nat.gcd_comm, Nat.gcd_add_mul_right_right]", hreName))
	} else {
		lines = append(lines, fmt.Sprintf("  rw [%s, Nat.gcd_add_mul_right_right, Nat.gcd_comm]", hreName))
	}
	if !leftIsCall {
		lines = append(lines, fmt.Sprintf("  exact %s.symm", ihName))
	} else {
		lines = append(lines, fmt.Sprintf("  exact %s", ihName))
	}
	return lines, true
}

// ============================================================================
// Engine R2-E — Finite-State Periodic Modular & Divisibility Invariants
// ============================================================================

type rcModTarget struct {
	def     *rcRecDef
	stride  int    // a in `f(a * v + b)`
	offset  int    // b in `f(a * v + b)`
	mod     int    // M >= 2
	kind    string // "eq", "neq", "dvd", "ndvd", "disj"
	resSet  []int  // allowed or forbidden residue(s) in [0..M-1]
	origCmp rcProp
}

func rcSynthPeriodicMod(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	if lines, ok := rcSynthSelfPeriodMod(ctx, v, goal); ok {
		return lines, true
	}
	mt, ok := rcExtractModTarget(goal, v, ctx.prob.DefByName)
	if !ok || mt.mod < 2 || mt.mod > 64 {
		return nil, false
	}
	d := mt.def
	if !d.IsLinear || d.Order < 1 || d.Order > 3 {
		return nil, false
	}

	// Check if a proved order-1 reduction `f (k + 1) = a * f k + b` exists for d!
	var ord1 *rcExtraLemma
	for i := range ctx.extraLemmas {
		if ctx.extraLemmas[i].Ord1Fn == d.Name {
			ord1 = &ctx.extraLemmas[i]
			break
		}
	}

	// If d has Nat subtraction and NO order-1 reduction is available, verify a
	// non-underflow linear monotonicity guard `p * f k <= q * f (k + 1)`!
	var monoP, monoQ int64
	needMono := false
	if ord1 == nil && d.RetType == rcTypeNat && d.HasNatSub {
		if d.Order != 2 || d.LinConst.Sign() != 0 || d.LinCoeffs[1].Sign() <= 0 || d.LinCoeffs[0].Sign() >= 0 {
			return nil, false
		}
		p, q, found := rcFindNatNonUnderflowGuard(d)
		if !found {
			return nil, false
		}
		monoP, monoQ = p, q
		needMono = true
	}

	// Determine effective recurrence order & simulate modular state graph in Go.
	effOrder := d.Order
	if ord1 != nil {
		effOrder = 1
	}

	t0, period, residues, ok := rcFindModCycle(d, ord1, effOrder, mt.mod)
	if !ok || period < 1 || t0+period > 64 {
		return nil, false
	}

	// Verify the modular claim holds for EVERY index in the full stride cycle!
	// For strided index `s * k + o`, values for `k >= 0` repeat with period `period / gcd(period, s)`
	// once `s * k + o >= t0`.
	checkLimit := t0 + period*mt.stride + mt.offset + 2
	if checkLimit > 512 {
		checkLimit = 512
	}
	for k := 0; ; k++ {
		idx := mt.stride*k + mt.offset
		if idx > checkLimit {
			break
		}
		rem := rcLookupCycleMod(idx, t0, period, residues)
		if !rcModTargetSatisfied(mt, rem) {
			return nil, false
		}
	}

	var lines []string

	// Emit non-underflow monotonicity guard if needed for Nat subtraction.
	var monoHyp string
	if needMono {
		monoHyp = rcFreshName(ctx.prob.Used, "_rc_mono")
		mk := rcFreshName(ctx.prob.Used, "_rc_mk")
		mih := rcFreshName(ctx.prob.Used, "_rc_mih")
		mhs := rcFreshName(ctx.prob.Used, "_rc_mhs")
		lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %d * %s %s ≤ %d * %s (%s + 1) := by",
			monoHyp, mk, monoP, d.Name, mk, monoQ, d.Name, mk))
		lines = append(lines, fmt.Sprintf("  intro %s", mk))
		lines = append(lines, fmt.Sprintf("  induction %s with", mk))
		lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
		lines = append(lines, fmt.Sprintf("  | succ %s %s =>", mk, mih))
		rhs := rcSubstExpr(d.StepExpr, d.StepVar, rcVar{Name: mk})
		lines = append(lines, fmt.Sprintf("    have %s : %s (%s + 1 + 1) = %s := %s %s",
			mhs, d.Name, mk, rcFormatExprClean(rhs), ctx.stepHyps[d.Name], mk))
		lines = append(lines, "    omega")
	}

	// FAST PATH: t0 == 0 AND stride % period == 0 (e.g., `u (2 * n) % 4 = 0` with s=2, P=2;
	// or `fib (3 * n) % 2 = 0` with s=3, P=3). The state tuple at `s * k + o` is constant!
	if t0 == 0 && mt.stride >= 1 && mt.stride%period == 0 {
		tupName := rcFreshName(ctx.prob.Used, "_rc_mconst")
		tk := rcFreshName(ctx.prob.Used, "_rc_tk")
		tih := rcFreshName(ctx.prob.Used, "_rc_tih")

		var conjParts []string
		for j := 0; j < effOrder; j++ {
			idx := rcExprPlus(rcScaledVar(mt.stride, tk, mt.offset), j)
			val := rcLookupCycleMod(mt.offset+j, t0, period, residues)
			conjParts = append(conjParts, fmt.Sprintf("%s (%s) %% %d = %d", d.Name, rcFormatExprClean(idx), mt.mod, val))
		}
		// Precompute concrete mod values up to offset + effOrder - 1 if offset > 0.
		if mt.offset+effOrder > d.Order {
			for i := d.Order; i < mt.offset+effOrder; i++ {
				lines = append(lines, rcEmitConcreteModVal(ctx, d, ord1, monoHyp, i, mt.mod, rcLookupCycleMod(i, t0, period, residues))...)
			}
		}

		lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %s := by", tupName, tk, strings.Join(conjParts, " ∧ ")))
		lines = append(lines, fmt.Sprintf("  intro %s", tk))
		lines = append(lines, fmt.Sprintf("  induction %s with", tk))
		lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
		lines = append(lines, fmt.Sprintf("  | succ %s %s =>", tk, tih))

		// Unfold `stride` steps from `stride * tk + offset` up to `stride * (tk + 1) + offset + effOrder - 1`.
		idxAt := func(off int) rcExpr {
			if off >= mt.stride {
				return rcExprPlus(rcScaledVar(mt.stride, fmt.Sprintf("(%s + 1)", tk), mt.offset), off-mt.stride)
			}
			return rcExprPlus(rcScaledVar(mt.stride, tk, mt.offset), off)
		}
		for stepIdx := 0; stepIdx < mt.stride; stepIdx++ {
			if ord1 != nil {
				curArg := idxAt(stepIdx)
				nxtArg := idxAt(stepIdx + 1)
				hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_ms%d", stepIdx))
				lines = append(lines, rcEmitOrd1StepEq(hs, ord1, d.Name, nxtArg, curArg, "    ")...)
			} else {
				args := make([]rcExpr, d.Order+1)
				for j := 0; j <= d.Order; j++ {
					args[j] = idxAt(stepIdx + j)
				}
				hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_ms%d", stepIdx))
				lines = append(lines, rcEmitStepWithCanonicalArgs(hs, ctx.stepHyps[d.Name], d, args, "    ")...)
				if monoHyp != "" {
					hm := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_mm%d", stepIdx))
					lines = append(lines, fmt.Sprintf("    have %s : %d * %s (%s) ≤ %d * %s (%s) := by",
						hm, monoP, d.Name, rcFormatExprClean(args[0]), monoQ, d.Name, rcFormatExprClean(args[1])))
					lines = append(lines, fmt.Sprintf("      have _rc_mt := %s (%s)", monoHyp, rcFormatExprClean(args[0])))
					lines = append(lines, fmt.Sprintf("      have _rc_me : %s = (%s) + 1 := by omega",
						rcFormatExprClean(args[1]), rcFormatExprClean(args[0])))
					lines = append(lines, "      rw [_rc_me]; exact _rc_mt")
				}
			}
		}
		lines = append(lines, "    omega")

		// Extract first conjunct at `v` and conclude goal!
		hval := rcFreshName(ctx.prob.Used, "_rc_mv")
		if effOrder == 1 {
			lines = append(lines, fmt.Sprintf("have %s := %s %s", hval, tupName, v))
		} else {
			lines = append(lines, fmt.Sprintf("have %s := (%s %s).1", hval, tupName, v))
		}
		lines = append(lines, rcEmitModGoalClose(mt, v, hval)...)
		return lines, true
	}

	// GENERAL PATH: Precompute concrete mod values `0 .. t0 + period + effOrder - 1`,
	// prove period `f (k + t0 + P) % M = f (k + t0) % M`, reduce via `Nat.div_add_mod`,
	// and case-split on remainder `< P` (and `< t0` if preperiod > 0)!
	maxPrecomp := t0 + period + effOrder - 1
	for i := d.Order; i <= maxPrecomp; i++ {
		lines = append(lines, rcEmitConcreteModVal(ctx, d, ord1, monoHyp, i, mt.mod, rcLookupCycleMod(i, t0, period, residues))...)
	}

	perName := rcFreshName(ctx.prob.Used, "_rc_per")
	pk := rcFreshName(ctx.prob.Used, "_rc_pk")
	pih := rcFreshName(ctx.prob.Used, "_rc_pih")

	var perParts []string
	for j := 0; j < effOrder; j++ {
		idxL := rcVarPlus(pk, j+t0+period)
		idxR := rcVarPlus(pk, j+t0)
		perParts = append(perParts, fmt.Sprintf("%s (%s) %% %d = %s (%s) %% %d",
			d.Name, rcFormatExprClean(idxL), mt.mod, d.Name, rcFormatExprClean(idxR), mt.mod))
	}
	lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %s := by", perName, pk, strings.Join(perParts, " ∧ ")))
	lines = append(lines, fmt.Sprintf("  intro %s", pk))
	lines = append(lines, fmt.Sprintf("  induction %s with", pk))
	lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", pk, pih))

	if ord1 != nil {
		hsL := rcFreshName(ctx.prob.Used, "_rc_psL")
		hsR := rcFreshName(ctx.prob.Used, "_rc_psR")
		argL := rcVarPlus(pk, t0+period)
		argR := rcVarPlus(pk, t0)
		tgtL := rcExprPlus(rcVarPlus(pk, 1), t0+period)
		tgtR := rcExprPlus(rcVarPlus(pk, 1), t0)
		lines = append(lines, rcEmitOrd1StepEq(hsL, ord1, d.Name, tgtL, argL, "    ")...)
		lines = append(lines, rcEmitOrd1StepEq(hsR, ord1, d.Name, tgtR, argR, "    ")...)
	} else {
		argsL := make([]rcExpr, effOrder+1)
		argsR := make([]rcExpr, effOrder+1)
		for j := 0; j < effOrder; j++ {
			argsL[j] = rcVarPlus(pk, j+t0+period)
			argsR[j] = rcVarPlus(pk, j+t0)
		}
		argsL[effOrder] = rcExprPlus(rcVarPlus(pk, 1), (effOrder-1)+t0+period)
		argsR[effOrder] = rcExprPlus(rcVarPlus(pk, 1), (effOrder-1)+t0)

		// Link `k + 1 + (j + ...)` in goal to `k + (j + 1 + ...)` in ih.
		for j := 0; j < effOrder-1; j++ {
			gL := rcExprPlus(rcVarPlus(pk, 1), j+t0+period)
			gR := rcExprPlus(rcVarPlus(pk, 1), j+t0)
			lines = append(lines, fmt.Sprintf("    have %s : %s (%s) = %s (%s) := congrArg %s (by omega)",
				rcFreshName(ctx.prob.Used, "_rc_al"), d.Name, rcFormatExprClean(gL), d.Name, rcFormatExprClean(argsL[j+1]), d.Name))
			lines = append(lines, fmt.Sprintf("    have %s : %s (%s) = %s (%s) := congrArg %s (by omega)",
				rcFreshName(ctx.prob.Used, "_rc_ar"), d.Name, rcFormatExprClean(gR), d.Name, rcFormatExprClean(argsR[j+1]), d.Name))
		}

		hsL := rcFreshName(ctx.prob.Used, "_rc_psL")
		hsR := rcFreshName(ctx.prob.Used, "_rc_psR")
		lines = append(lines, rcEmitStepWithCanonicalArgs(hsL, ctx.stepHyps[d.Name], d, argsL, "    ")...)
		lines = append(lines, rcEmitStepWithCanonicalArgs(hsR, ctx.stepHyps[d.Name], d, argsR, "    ")...)
		if monoHyp != "" {
			lines = append(lines, fmt.Sprintf("    have _rc_ml : %d * %s (%s) ≤ %d * %s (%s) := by have _rc_mt := %s (%s); have _rc_me : %s = (%s) + 1 := by omega; rw [_rc_me]; exact _rc_mt",
				monoP, d.Name, rcFormatExprClean(argsL[0]), monoQ, d.Name, rcFormatExprClean(argsL[1]),
				monoHyp, rcFormatExprClean(argsL[0]), rcFormatExprClean(argsL[1]), rcFormatExprClean(argsL[0])))
			lines = append(lines, fmt.Sprintf("    have _rc_mr : %d * %s (%s) ≤ %d * %s (%s) := by have _rc_mt := %s (%s); have _rc_me : %s = (%s) + 1 := by omega; rw [_rc_me]; exact _rc_mt",
				monoP, d.Name, rcFormatExprClean(argsR[0]), monoQ, d.Name, rcFormatExprClean(argsR[1]),
				monoHyp, rcFormatExprClean(argsR[0]), rcFormatExprClean(argsR[1]), rcFormatExprClean(argsR[0])))
		}
	}
	lines = append(lines, "    omega")

	// Prove reduction `∀ q r, f (P * q + r + t0) % M = f (r + t0) % M`.
	redName := rcFreshName(ctx.prob.Used, "_rc_red")
	qVar := rcFreshName(ctx.prob.Used, "_rc_q")
	rVar := rcFreshName(ctx.prob.Used, "_rc_r")
	qih := rcFreshName(ctx.prob.Used, "_rc_qih")
	if t0 == 0 {
		lines = append(lines, fmt.Sprintf("have %s : ∀ %s %s : Nat, %s (%d * %s + %s) %% %d = %s %s %% %d := by",
			redName, qVar, rVar, d.Name, period, qVar, rVar, mt.mod, d.Name, rVar, mt.mod))
	} else {
		lines = append(lines, fmt.Sprintf("have %s : ∀ %s %s : Nat, %s (%d * %s + %s + %d) %% %d = %s (%s + %d) %% %d := by",
			redName, qVar, rVar, d.Name, period, qVar, rVar, t0, mt.mod, d.Name, rVar, t0, mt.mod))
	}
	lines = append(lines, fmt.Sprintf("  intro %s %s", qVar, rVar))
	lines = append(lines, fmt.Sprintf("  induction %s with", qVar))
	lines = append(lines, "  | zero => simp")
	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", qVar, qih))
	perProj := ""
	if effOrder > 1 {
		perProj = ".1"
	}
	if t0 == 0 {
		lines = append(lines, fmt.Sprintf("    have _rc_hp := (%s (%d * %s + %s))%s", perName, period, qVar, rVar, perProj))
		lines = append(lines, fmt.Sprintf("    have _rc_heq : %d * (%s + 1) + %s = (%d * %s + %s) + %d := by omega",
			period, qVar, rVar, period, qVar, rVar, period))
	} else {
		lines = append(lines, fmt.Sprintf("    have _rc_hp := (%s (%d * %s + %s))%s", perName, period, qVar, rVar, perProj))
		lines = append(lines, fmt.Sprintf("    have _rc_heq : %d * (%s + 1) + %s + %d = (%d * %s + %s) + %d := by omega",
			period, qVar, rVar, t0, period, qVar, rVar, t0+period))
	}
	lines = append(lines, fmt.Sprintf("    rw [_rc_heq, _rc_hp, %s]", qih))

	// Apply reduction to target index `idxExpr = stride * v + offset`.
	idxExpr := rcScaledVar(mt.stride, v, mt.offset)
	idxStr := rcFormatExprClean(idxExpr)

	hTarget := rcFreshName(ctx.prob.Used, "_rc_mgoal")
	// Prove the target modular property directly via case split on `idx < t0` (if t0 > 0) and `r < period`.
	if t0 == 0 {
		lines = append(lines, fmt.Sprintf("have %s : %s := by", hTarget, rcFormatModClaim(mt, idxExpr)))
		lines = append(lines, fmt.Sprintf("  have _rc_hdiv : %s = %d * ((%s) / %d) + (%s) %% %d := (Nat.div_add_mod (%s) %d).symm",
			idxStr, period, idxStr, period, idxStr, period, idxStr, period))
		lines = append(lines, fmt.Sprintf("  have _rc_hred : %s (%s) %% %d = %s ((%s) %% %d) %% %d := by",
			d.Name, idxStr, mt.mod, d.Name, idxStr, period, mt.mod))
		lines = append(lines, "    conv => lhs; rw [_rc_hdiv]")
		lines = append(lines, fmt.Sprintf("    exact %s ((%s) / %d) ((%s) %% %d)", redName, idxStr, period, idxStr, period))
		var rDisj []string
		var rBinds []string
		hrName := rcFreshName(ctx.prob.Used, "_rc_rem")
		for r := 0; r < period; r++ {
			rDisj = append(rDisj, fmt.Sprintf("(%s) %% %d = %d", idxStr, period, r))
			rBinds = append(rBinds, hrName)
		}
		lines = append(lines, fmt.Sprintf("  have _rc_hrc : %s := by omega", strings.Join(rDisj, " ∨ ")))
		lines = append(lines, fmt.Sprintf("  rcases _rc_hrc with %s", strings.Join(rBinds, " | ")))
		lines = append(lines, fmt.Sprintf("  all_goals (rw [%s] at _rc_hred; omega)", hrName))
	} else {
		// Split `idx < t0` vs `t0 <= idx`.
		lines = append(lines, fmt.Sprintf("have %s : %s := by", hTarget, rcFormatModClaim(mt, idxExpr)))
		lines = append(lines, fmt.Sprintf("  by_cases _rc_lt : %s < %d", idxStr, t0))
		lines = append(lines, "  ·")
		var preDisj []string
		var preBinds []string
		hpName := rcFreshName(ctx.prob.Used, "_rc_pre")
		for i := 0; i < t0; i++ {
			preDisj = append(preDisj, fmt.Sprintf("%s = %d", idxStr, i))
			preBinds = append(preBinds, hpName)
		}
		lines = append(lines, fmt.Sprintf("    have _rc_hpc : %s := by omega", strings.Join(preDisj, " ∨ ")))
		lines = append(lines, fmt.Sprintf("    rcases _rc_hpc with %s", strings.Join(preBinds, " | ")))
		lines = append(lines, fmt.Sprintf("    all_goals (rw [%s]; omega)", hpName))
		lines = append(lines, "  ·")
		mShift := fmt.Sprintf("(%s - %d)", idxStr, t0)
		lines = append(lines, fmt.Sprintf("    have _rc_hdiv : %s = %d * (%s / %d) + %s %% %d + %d := by omega",
			idxStr, period, mShift, period, mShift, period, t0))
		lines = append(lines, fmt.Sprintf("    have _rc_hred : %s (%s) %% %d = %s (%s %% %d + %d) %% %d := by",
			d.Name, idxStr, mt.mod, d.Name, mShift, period, t0, mt.mod))
		lines = append(lines, "      conv => lhs; rw [_rc_hdiv]")
		lines = append(lines, fmt.Sprintf("      exact %s (%s / %d) (%s %% %d)", redName, mShift, period, mShift, period))
		var rDisj []string
		var rBinds []string
		hrName := rcFreshName(ctx.prob.Used, "_rc_rem")
		for r := 0; r < period; r++ {
			rDisj = append(rDisj, fmt.Sprintf("%s %% %d = %d", mShift, period, r))
			rBinds = append(rBinds, hrName)
		}
		lines = append(lines, fmt.Sprintf("    have _rc_hrc : %s := by omega", strings.Join(rDisj, " ∨ ")))
		lines = append(lines, fmt.Sprintf("    rcases _rc_hrc with %s", strings.Join(rBinds, " | ")))
		lines = append(lines, fmt.Sprintf("    all_goals (rw [%s] at _rc_hred; omega)", hrName))
	}

	lines = append(lines, rcEmitModGoalClose(mt, v, hTarget)...)
	return lines, true
}

func rcExtractModTarget(goal rcProp, v string, defs map[string]*rcRecDef) (rcModTarget, bool) {
	// Case 1: `¬ (M ∣ f(s*v + o))`
	if np, ok := goal.(rcNotProp); ok {
		if cmp, ok := np.Sub.(rcCmpProp); ok && cmp.Op == "∣" {
			if m, okM := rcEvalConstInt(cmp.Left); okM && m.IsInt64() && m.Int64() >= 2 {
				if d, s, o, okF := rcMatchScaledFnCall(cmp.Right, v, defs); okF {
					return rcModTarget{def: d, stride: s, offset: o, mod: int(m.Int64()), kind: "ndvd", resSet: []int{0}, origCmp: goal}, true
				}
			}
		}
	}

	// Case 2: Disjunction `f(s*v+o) % M = r1 ∨ f(s*v+o) % M = r2 ∨ ...`
	if _, isOr := goal.(rcOrProp); isOr {
		parts := rcFlattenOr(goal)
		var base rcModTarget
		var resSet []int
		for i, p := range parts {
			mt, ok := rcExtractModTarget(p, v, defs)
			if !ok || mt.kind != "eq" {
				return rcModTarget{}, false
			}
			if i == 0 {
				base = mt
			} else if mt.def != base.def || mt.stride != base.stride || mt.offset != base.offset || mt.mod != base.mod {
				return rcModTarget{}, false
			}
			resSet = append(resSet, mt.resSet[0])
		}
		base.kind = "disj"
		base.resSet = resSet
		base.origCmp = goal
		return base, true
	}

	cmp, ok := goal.(rcCmpProp)
	if !ok {
		return rcModTarget{}, false
	}

	// Case 3: `M ∣ f(s*v + o)`
	if cmp.Op == "∣" {
		if m, okM := rcEvalConstInt(cmp.Left); okM && m.IsInt64() && m.Int64() >= 2 {
			if d, s, o, okF := rcMatchScaledFnCall(cmp.Right, v, defs); okF {
				return rcModTarget{def: d, stride: s, offset: o, mod: int(m.Int64()), kind: "dvd", resSet: []int{0}, origCmp: goal}, true
			}
		}
		return rcModTarget{}, false
	}

	// Case 4: `f(s*v + o) % M = r` or `f(s*v + o) % M ≠ r` (or flipped `r = f(...) % M`)
	if cmp.Op == "=" || cmp.Op == "≠" {
		kind := "eq"
		if cmp.Op == "≠" {
			kind = "neq"
		}
		matchSide := func(modExpr, valExpr rcExpr) (rcModTarget, bool) {
			bin, isBin := modExpr.(rcBin)
			if !isBin || bin.Op != "%" {
				return rcModTarget{}, false
			}
			m, okM := rcEvalConstInt(bin.Right)
			r, okR := rcEvalConstInt(valExpr)
			if !okM || !okR || !m.IsInt64() || !r.IsInt64() || m.Int64() < 2 {
				return rcModTarget{}, false
			}
			M := int(m.Int64())
			R := int(r.Int64())
			if R < 0 || R >= M {
				return rcModTarget{}, false
			}
			d, s, o, okF := rcMatchScaledFnCall(bin.Left, v, defs)
			if !okF {
				return rcModTarget{}, false
			}
			return rcModTarget{def: d, stride: s, offset: o, mod: M, kind: kind, resSet: []int{R}, origCmp: goal}, true
		}
		if mt, ok := matchSide(cmp.Left, cmp.Right); ok {
			return mt, true
		}
		if mt, ok := matchSide(cmp.Right, cmp.Left); ok {
			return mt, true
		}
	}

	return rcModTarget{}, false
}

func rcFlattenOr(p rcProp) []rcProp {
	if o, ok := p.(rcOrProp); ok {
		return append(rcFlattenOr(o.Left), rcFlattenOr(o.Right)...)
	}
	return []rcProp{p}
}

func rcMatchScaledFnCall(e rcExpr, v string, defs map[string]*rcRecDef) (*rcRecDef, int, int, bool) {
	call, ok := e.(rcCall)
	if !ok || len(call.Args) != 1 {
		return nil, 0, 0, false
	}
	d, exists := defs[call.Fn]
	if !exists {
		return nil, 0, 0, false
	}
	s, o, ok := rcExtractLinearVar(call.Args[0], v)
	if !ok || s < 1 || s > 6 || o < 0 || o > 64 {
		return nil, 0, 0, false
	}
	return d, s, o, true
}

func rcFindNatNonUnderflowGuard(d *rcRecDef) (int64, int64, bool) {
	// d is order 2: f(k+2) = c1 * f(k+1) - c0abs * f(k), with c1 > 0, c0abs > 0.
	c1 := d.LinCoeffs[1]
	c0abs := new(big.Int).Neg(d.LinCoeffs[0])
	f0 := d.Base[0]
	f1 := d.Base[1]
	cands := [][2]int64{{1, 1}, {2, 1}, {3, 1}, {1, 2}, {3, 2}, {2, 3}, {4, 1}}
	for _, pq := range cands {
		p := big.NewInt(pq[0])
		q := big.NewInt(pq[1])
		// Base: p * f0 <= q * f1
		if new(big.Int).Mul(p, f0).Cmp(new(big.Int).Mul(q, f1)) > 0 {
			continue
		}
		// Non-underflow: c0abs * f(k) <= c1 * f(k+1) follows from p*f(k) <= q*f(k+1)
		// if c0abs * q <= c1 * p.
		if new(big.Int).Mul(c0abs, q).Cmp(new(big.Int).Mul(c1, p)) > 0 {
			continue
		}
		// Inductive step: p * f(k+1) <= q * (c1 * f(k+1) - c0abs * f(k))
		// Using c0abs * f(k) <= (c0abs * q / p) * f(k+1), sufficient condition is:
		// p^2 + q^2 * c0abs <= p * q * c1.
		lhs := new(big.Int).Add(
			new(big.Int).Mul(p, p),
			new(big.Int).Mul(new(big.Int).Mul(q, q), c0abs),
		)
		rhs := new(big.Int).Mul(new(big.Int).Mul(p, q), c1)
		if lhs.Cmp(rhs) <= 0 {
			return pq[0], pq[1], true
		}
	}
	return 0, 0, false
}

func rcFindModCycle(d *rcRecDef, ord1 *rcExtraLemma, effOrder, mod int) (t0, period int, residues []int, ok bool) {
	M := big.NewInt(int64(mod))
	modOf := func(x *big.Int) int {
		r, _ := rcIntEdivMod(x, M)
		return int(r.Int64())
	}

	stateKey := func(seq []int, pos int) string {
		parts := make([]string, effOrder)
		for j := 0; j < effOrder; j++ {
			parts[j] = strconv.Itoa(seq[pos+j])
		}
		return strings.Join(parts, ",")
	}

	seq := make([]int, 0, 128)
	for i := 0; i < effOrder; i++ {
		seq = append(seq, modOf(d.Base[i]))
	}
	seen := make(map[string]int)
	seen[stateKey(seq, 0)] = 0

	const maxSteps = 256
	for step := 1; step <= maxSteps; step++ {
		var nxt *big.Int
		if ord1 != nil {
			prev := big.NewInt(int64(seq[len(seq)-1]))
			nxt = new(big.Int).Add(new(big.Int).Mul(ord1.Ord1A, prev), ord1.Ord1B)
		} else {
			nxt = new(big.Int).Set(d.LinConst)
			for j := 0; j < d.Order; j++ {
				term := new(big.Int).Mul(d.LinCoeffs[j], big.NewInt(int64(seq[len(seq)-d.Order+j])))
				nxt.Add(nxt, term)
			}
		}
		seq = append(seq, modOf(nxt))
		key := stateKey(seq, step)
		if prevPos, found := seen[key]; found {
			return prevPos, step - prevPos, seq[:step], true
		}
		seen[key] = step
	}
	return 0, 0, nil, false
}

func rcLookupCycleMod(idx, t0, period int, residues []int) int {
	if idx < t0 {
		return residues[idx]
	}
	return residues[t0+(idx-t0)%period]
}

func rcModTargetSatisfied(mt rcModTarget, rem int) bool {
	switch mt.kind {
	case "eq", "dvd":
		return rem == mt.resSet[0]
	case "neq", "ndvd":
		return rem != mt.resSet[0]
	case "disj":
		for _, r := range mt.resSet {
			if rem == r {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func rcFormatModClaim(mt rcModTarget, idxExpr rcExpr) string {
	idxStr := rcFormatExprClean(idxExpr)
	switch mt.kind {
	case "eq", "dvd":
		return fmt.Sprintf("%s (%s) %% %d = %d", mt.def.Name, idxStr, mt.mod, mt.resSet[0])
	case "neq", "ndvd":
		return fmt.Sprintf("%s (%s) %% %d ≠ %d", mt.def.Name, idxStr, mt.mod, mt.resSet[0])
	case "disj":
		parts := make([]string, len(mt.resSet))
		for i, r := range mt.resSet {
			parts[i] = fmt.Sprintf("%s (%s) %% %d = %d", mt.def.Name, idxStr, mt.mod, r)
		}
		return strings.Join(parts, " ∨ ")
	default:
		return "True"
	}
}

func rcEmitModGoalClose(mt rcModTarget, v, hval string) []string {
	switch mt.kind {
	case "dvd":
		if mt.def.RetType == rcTypeInt {
			return []string{fmt.Sprintf("exact Int.dvd_of_emod_eq_zero %s", hval)}
		}
		return []string{fmt.Sprintf("exact Nat.dvd_of_mod_eq_zero %s", hval)}
	case "ndvd":
		return []string{"intro ⟨_rc_q, _rc_hq⟩; omega"}
	case "disj":
		return []string{fmt.Sprintf("exact %s", hval)}
	default:
		// `eq` or `neq` (handles both `f(...) % M = r` and `r = f(...) % M` cleanly).
		return []string{"omega"}
	}
}

func rcEmitConcreteModVal(ctx *rcCtx, d *rcRecDef, ord1 *rcExtraLemma, monoHyp string, idx, mod, expectedMod int) []string {
	hv := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_m%d", idx))
	if ord1 != nil {
		prev := idx - 1
		return []string{
			fmt.Sprintf("have %s : %s %d %% %d = %d := by", hv, d.Name, idx, mod, expectedMod),
			fmt.Sprintf("  have _rc_s : %s %d = %s * %s %d + %s := %s %d",
				d.Name, idx, ord1.Ord1A.String(), d.Name, prev, ord1.Ord1B.String(), ord1.Name, prev),
			"  omega",
		}
	}
	arg := idx - d.Order
	rhs := rcFoldConstNat(rcSubstExpr(d.StepExpr, d.StepVar, rcIntLit{Val: big.NewInt(int64(arg))}))
	lines := []string{
		fmt.Sprintf("have %s : %s %d %% %d = %d := by", hv, d.Name, idx, mod, expectedMod),
		fmt.Sprintf("  have _rc_s : %s %d = %s := %s %d", d.Name, idx, rcFormatExprClean(rhs), ctx.stepHyps[d.Name], arg),
	}
	if monoHyp != "" {
		lines = append(lines, fmt.Sprintf("  have _rc_mo := %s %d", monoHyp, arg))
	}
	lines = append(lines, "  omega")
	return lines
}

func rcEmitOrd1StepEq(hName string, ord1 *rcExtraLemma, fn string, tgtArg, baseArg rcExpr, indent string) []string {
	tgtStr := rcFormatExprClean(tgtArg)
	baseStr := rcFormatExprClean(baseArg)
	return []string{
		fmt.Sprintf("%shave %s : %s (%s) = %s * %s (%s) + %s := by",
			indent, hName, fn, tgtStr, ord1.Ord1A.String(), fn, baseStr, ord1.Ord1B.String()),
		fmt.Sprintf("%s  have _rc_t := %s (%s)", indent, ord1.Name, baseStr),
		fmt.Sprintf("%s  have _rc_e : %s = (%s) + 1 := by omega", indent, tgtStr, baseStr),
		fmt.Sprintf("%s  rw [_rc_e]; exact _rc_t", indent),
	}
}

func rcEmitShiftedStepEq(hName, stepHyp string, d *rcRecDef, tgtArg, baseArg rcExpr, indent string) []string {
	tgtStr := rcFormatExprClean(tgtArg)
	baseStr := rcFormatExprClean(baseArg)
	rhs := rcSubstExpr(d.StepExpr, d.StepVar, baseArg)
	return []string{
		fmt.Sprintf("%shave %s : %s (%s) = %s := by",
			indent, hName, d.Name, tgtStr, rcFormatExprClean(rhs)),
		fmt.Sprintf("%s  have _rc_t := %s (%s)", indent, stepHyp, baseStr),
		fmt.Sprintf("%s  have _rc_e : %s = (%s) + %d := by omega", indent, tgtStr, baseStr, d.Order),
		fmt.Sprintf("%s  rw [_rc_e]; exact _rc_t", indent),
	}
}

// rcEmitStepWithCanonicalArgs instantiates `stepHyp` at `args[0]` and rewrites EVERY
// occurrence of `f (args[0] + j)` (for j = 1..d) into `f (args[j])` so that all
// atoms in the emitted equality syntactically match the surrounding goal and `ih`.
func rcEmitStepWithCanonicalArgs(hName, stepHyp string, d *rcRecDef, args []rcExpr, indent string) []string {
	baseStr := rcFormatExprClean(args[0])
	tgtStr := rcFormatExprClean(args[d.Order])
	rhsCanon := rcReplaceStepFnArgs(d.StepExpr, d.Name, d.StepVar, args[:d.Order])
	out := []string{
		fmt.Sprintf("%shave %s : %s (%s) = %s := by", indent, hName, d.Name, tgtStr, rcFormatExprClean(rhsCanon)),
		fmt.Sprintf("%s  have _rc_t := %s (%s)", indent, stepHyp, baseStr),
	}
	var rwNames []string
	out = append(out, fmt.Sprintf("%s  have _rc_ed : %s = (%s) + %d := by omega", indent, tgtStr, baseStr, d.Order))
	rwNames = append(rwNames, "_rc_ed")
	for j := 1; j < d.Order; j++ {
		aj := rcFormatExprClean(args[j])
		ej := fmt.Sprintf("_rc_e%d", j)
		out = append(out, fmt.Sprintf("%s  have %s : %s = (%s) + %d := by omega", indent, ej, aj, baseStr, j))
		rwNames = append(rwNames, ej)
	}
	out = append(out, fmt.Sprintf("%s  rw [%s]; exact _rc_t", indent, strings.Join(rwNames, ", ")))
	return out
}

func rcReplaceStepFnArgs(e rcExpr, fn, svar string, args []rcExpr) rcExpr {
	switch node := e.(type) {
	case rcCall:
		if node.Fn == fn && len(node.Args) == 1 {
			if a, b, ok := rcExtractLinearVar(node.Args[0], svar); ok && a == 1 && b >= 0 && b < len(args) {
				return rcCall{Fn: fn, Args: []rcExpr{args[b]}}
			}
		}
		newArgs := make([]rcExpr, len(node.Args))
		for i, a := range node.Args {
			newArgs[i] = rcReplaceStepFnArgs(a, fn, svar, args)
		}
		return rcCall{Fn: node.Fn, Args: newArgs}
	case rcBin:
		return rcBin{Op: node.Op, Left: rcReplaceStepFnArgs(node.Left, fn, svar, args), Right: rcReplaceStepFnArgs(node.Right, fn, svar, args)}
	case rcNeg:
		return rcNeg{Sub: rcReplaceStepFnArgs(node.Sub, fn, svar, args)}
	case rcOfNat:
		return rcOfNat{Sub: rcReplaceStepFnArgs(node.Sub, fn, svar, args)}
	case rcToNat:
		return rcToNat{Sub: rcReplaceStepFnArgs(node.Sub, fn, svar, args)}
	case rcAscribe:
		return rcAscribe{Sub: rcReplaceStepFnArgs(node.Sub, fn, svar, args), Typ: node.Typ}
	default:
		return e
	}
}

func rcScaledVar(stride int, vStr string, offset int) rcExpr {
	var base rcExpr
	if stride == 1 {
		base = rcVar{Name: vStr}
	} else {
		base = rcBin{Op: "*", Left: rcIntLit{Val: big.NewInt(int64(stride))}, Right: rcVar{Name: vStr}}
	}
	return rcExprPlus(base, offset)
}

// ============================================================================
// Engine R2-D — Stride-s Parity-Split Coupled Closed-Form Induction
// ============================================================================

func rcSynthParityCoupled(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	conjuncts := rcFlattenAnd(goal)
	if len(conjuncts) < 2 || len(conjuncts) > 3 {
		return nil, false
	}

	// Find a single linear recurrence referenced at strided indices `s * v + r`
	// across the conjuncts (e.g., `2 * k` and `2 * k + 1` for order-2 Jacobsthal).
	var targetDef *rcRecDef
	stride := 0
	for _, c := range conjuncts {
		calls := rcCollectScaledCalls(c, v, ctx.prob.DefByName)
		for _, cl := range calls {
			if cl.stride < 2 || cl.stride > 3 {
				return nil, false
			}
			if targetDef == nil {
				targetDef = cl.def
				stride = cl.stride
			} else if targetDef != cl.def || stride != cl.stride {
				return nil, false
			}
		}
	}
	if targetDef == nil || !targetDef.IsLinear || stride != len(conjuncts) || targetDef.Order != stride {
		return nil, false
	}
	// Require all conjuncts to be equalities (closed forms).
	for _, c := range conjuncts {
		cmp, ok := c.(rcCmpProp)
		if !ok || cmp.Op != "=" {
			return nil, false
		}
	}

	// Collect all offsets referenced across conjuncts and exponential bases.
	maxOff := 0
	var powBases []*big.Int
	for _, c := range conjuncts {
		for _, cl := range rcCollectScaledCalls(c, v, ctx.prob.DefByName) {
			if cl.offset > maxOff {
				maxOff = cl.offset
			}
		}
		powBases = append(powBases, rcCollectPowBasesInProp(c, v)...)
	}
	powBases = rcDedupeBigInts(powBases)
	if maxOff > stride+1 {
		return nil, false
	}

	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")
	var lines []string

	// Concrete base values if maxOff >= targetDef.Order.
	for i := targetDef.Order; i <= maxOff; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, targetDef, i)...)
	}

	lines = append(lines, fmt.Sprintf("induction %s with", v))
	lines = append(lines, "| zero =>")
	lines = append(lines, "  "+rcZeroSimp)
	for _, bh := range ctx.baseHyps[targetDef.Name] {
		lines = append(lines, fmt.Sprintf("  rw [%s]", bh))
	}
	lines = append(lines, "  decide")

	lines = append(lines, fmt.Sprintf("| succ %s %s =>", v, ihName))

	// Unfold `stride` recurrence steps using exact canonical arg expressions.
	idxAt := func(off int) rcExpr {
		if off >= stride {
			return rcExprPlus(rcScaledVar(stride, fmt.Sprintf("(%s + 1)", v), 0), off-stride)
		}
		return rcExprPlus(rcScaledVar(stride, v, 0), off)
	}
	totalSteps := stride + maxOff - targetDef.Order + 1
	for j := 0; j < totalSteps; j++ {
		args := make([]rcExpr, targetDef.Order+1)
		for r := 0; r <= targetDef.Order; r++ {
			args[r] = idxAt(j + r)
		}
		hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_ps%d", j))
		lines = append(lines, rcEmitStepWithCanonicalArgs(hs, ctx.stepHyps[targetDef.Name], targetDef, args, "  ")...)
	}

	// Emit power-successor lemmas for each base `b` across exponents `stride*v .. stride*(v+1)+maxOff`.
	maxPowStep := stride + maxOff
	for _, b := range powBases {
		if b.Sign() < 0 {
			continue
		}
		for j := 0; j < maxPowStep; j++ {
			ePrev := idxAt(j)
			eNext := idxAt(j + 1)
			hp := rcFreshName(ctx.prob.Used, "_rc_pw")
			lines = append(lines, fmt.Sprintf("  have %s : %s ^ (%s) = %s ^ (%s) * %s := by",
				hp, b.String(), rcFormatExprClean(eNext), b.String(), rcFormatExprClean(ePrev), b.String()))
			lines = append(lines, fmt.Sprintf("    have _rc_pe : %s = (%s) + 1 := by omega",
				rcFormatExprClean(eNext), rcFormatExprClean(ePrev)))
			lines = append(lines, "    rw [_rc_pe, Nat.pow_succ]")
		}
	}

	if rcPropIsLinearInFnsAndPows(goal, v, ctx.prob.DefByName) {
		lines = append(lines, "  omega")
	} else {
		if cl := rcEmitClearAll(ctx); cl != "" {
			lines = append(lines, "  "+cl)
		}
		lines = append(lines, "  grind")
	}
	return lines, true
}

// ============================================================================
// Engine R2-B — Order-2 Order-Reduction Linear Identity
// ============================================================================

func rcSynthOrderReduction(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}
	// Require single order-2 linear recurrence mentioned at shifts 0 and 1 (no scaling).
	var targetDef *rcRecDef
	for _, d := range ctx.prob.Defs {
		if rcPropMentionsFn(goal, d.Name) {
			if targetDef != nil {
				return nil, false
			}
			targetDef = d
		}
	}
	if targetDef == nil || !targetDef.IsLinear || targetDef.Order != 2 {
		return nil, false
	}
	if rcPropHasScaledCall(goal, v, ctx.prob.DefByName) {
		return nil, false
	}
	shifts := rcCollectFnShifts(goal, targetDef.Name, v)
	if rcMaxInt(shifts) != 1 || rcMinInt(shifts) != 0 {
		return nil, false
	}
	if !rcPropIsLinearInFnsAndPows(goal, v, ctx.prob.DefByName) {
		return nil, false
	}

	// Verify algebraically that a 1-step reduction closes: extract
	// A * f(v + 1) - B * f(v) = R(v), and check characteristic root condition
	// A^2 * c0 + A * B * c1 == B^2.
	A, B, okAB := rcExtractTwoShiftLinearCoeffs(cmp, targetDef.Name, v)
	if !okAB || A.Sign() == 0 {
		return nil, false
	}
	lhsRoot := new(big.Int).Add(
		new(big.Int).Mul(new(big.Int).Mul(A, A), targetDef.LinCoeffs[0]),
		new(big.Int).Mul(new(big.Int).Mul(A, B), targetDef.LinCoeffs[1]),
	)
	rhsRoot := new(big.Int).Mul(B, B)
	if lhsRoot.Cmp(rhsRoot) != 0 {
		return nil, false
	}

	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")
	hsName := rcFreshName(ctx.prob.Used, "_rc_hs")
	powBases := rcDedupeBigInts(rcCollectPowBasesInProp(goal, v))

	var lines []string
	lines = append(lines, fmt.Sprintf("induction %s with", v))
	lines = append(lines, "| zero =>")
	lines = append(lines, "  "+rcZeroSimp)
	lines = append(lines, "  omega")
	lines = append(lines, fmt.Sprintf("| succ %s %s =>", v, ihName))
	rhs := rcSubstExpr(targetDef.StepExpr, targetDef.StepVar, rcVar{Name: v})
	lines = append(lines, fmt.Sprintf("  have %s : %s (%s + 1 + 1) = %s := %s %s",
		hsName, targetDef.Name, v, rcFormatExprClean(rhs), ctx.stepHyps[targetDef.Name], v))
	for _, b := range powBases {
		if b.Sign() >= 0 {
			hp := rcFreshName(ctx.prob.Used, "_rc_pw")
			lines = append(lines, fmt.Sprintf("  have %s : %s ^ (%s + 1) = %s ^ %s * %s := Nat.pow_succ %s %s",
				hp, b.String(), v, b.String(), v, b.String(), b.String(), v))
		}
	}
	lines = append(lines, "  omega")
	return lines, true
}

func rcExtractTwoShiftLinearCoeffs(cmp rcCmpProp, fn, v string) (*big.Int, *big.Int, bool) {
	// Express Left - Right as A * f(v + 1) + (-B) * f(v) + rest(v).
	// Return (A, B) such that A * f(v + 1) = B * f(v) + ...
	c0 := big.NewInt(0)
	c1 := big.NewInt(0)
	var walk func(e rcExpr, sign *big.Int) bool
	walk = func(e rcExpr, sign *big.Int) bool {
		if !rcExprMentionsFn(e, fn) {
			return true
		}
		switch node := e.(type) {
		case rcCall:
			if node.Fn != fn || len(node.Args) != 1 {
				return false
			}
			a, b, ok := rcExtractLinearVar(node.Args[0], v)
			if !ok || a != 1 || (b != 0 && b != 1) {
				return false
			}
			if b == 1 {
				c1.Add(c1, sign)
			} else {
				c0.Add(c0, sign)
			}
			return true
		case rcNeg:
			return walk(node.Sub, new(big.Int).Neg(sign))
		case rcAscribe:
			return walk(node.Sub, sign)
		case rcBin:
			switch node.Op {
			case "+":
				return walk(node.Left, sign) && walk(node.Right, sign)
			case "-":
				return walk(node.Left, sign) && walk(node.Right, new(big.Int).Neg(sign))
			case "*":
				if k, ok := rcEvalConstInt(node.Left); ok {
					return walk(node.Right, new(big.Int).Mul(sign, k))
				}
				if k, ok := rcEvalConstInt(node.Right); ok {
					return walk(node.Left, new(big.Int).Mul(sign, k))
				}
				return false
			}
		}
		return false
	}
	if !walk(cmp.Left, big.NewInt(1)) || !walk(cmp.Right, big.NewInt(-1)) {
		return nil, nil, false
	}
	return c1, new(big.Int).Neg(c0), true
}

// ============================================================================
// Engine R2-C — Order-d Tuple Induction (Closed Forms, Char Roots, Exp/Lower Bounds)
// ============================================================================

func rcSynthTupleInduction(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok {
		return nil, false
	}
	if cmp.Op != "=" && cmp.Op != "≤" && cmp.Op != "<" && cmp.Op != "≥" && cmp.Op != ">" {
		return nil, false
	}

	var targetDef *rcRecDef
	for _, d := range ctx.prob.Defs {
		if rcPropMentionsFn(goal, d.Name) {
			if targetDef != nil {
				return nil, false
			}
			targetDef = d
		}
	}
	if targetDef == nil || !targetDef.IsLinear || targetDef.Order < 1 || targetDef.Order > 3 {
		return nil, false
	}
	if rcPropHasScaledCall(goal, v, ctx.prob.DefByName) {
		return nil, false
	}

	shifts := rcCollectFnShifts(goal, targetDef.Name, v)
	if len(shifts) == 0 {
		return nil, false
	}
	maxShift := rcMaxInt(shifts)
	if maxShift > 2 {
		return nil, false
	}

	// For inequalities on linear recurrences, verify inductive closure condition:
	// all recurrence coefficients must be >= 0 (no Nat subtraction) so the d-tuple
	// inequality propagates cleanly.
	if cmp.Op != "=" {
		if targetDef.HasNatSub {
			return nil, false
		}
		for _, c := range targetDef.LinCoeffs {
			if c.Sign() < 0 {
				return nil, false
			}
		}
	}

	d := targetDef.Order
	kVar := rcFreshName(ctx.prob.Used, "_rc_k")
	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")
	tupName := rcFreshName(ctx.prob.Used, "_rc_tup")

	// Build d-tuple `P(k) ∧ P(k + 1) [∧ P(k + 2)]`.
	goalK := rcSubstProp(goal, v, rcVar{Name: kVar})
	tupParts := make([]string, d)
	for j := 0; j < d; j++ {
		pj := rcSubstProp(goal, v, rcVarPlus(kVar, j))
		tupParts[j] = rcFormatProp(pj)
	}

	// Collect constant exponential bases `b ^ (... k ...)`.
	powBases := rcDedupeBigInts(rcCollectPowBasesInProp(goalK, kVar))

	var lines []string
	// Precompute concrete base values needed at k = 0 up to maxShift + d - 1.
	maxBaseIdx := maxShift + d - 1
	for i := d; i <= maxBaseIdx; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, targetDef, i)...)
	}

	lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %s := by", tupName, kVar, strings.Join(tupParts, " ∧ ")))
	lines = append(lines, fmt.Sprintf("  intro %s", kVar))
	lines = append(lines, fmt.Sprintf("  induction %s with", kVar))
	lines = append(lines, "  | zero =>")
	lines = append(lines, "    "+rcZeroSimp)
	if maxBaseIdx < d && len(powBases) == 0 && rcPropIsLinearInFnsAndPows(goal, v, ctx.prob.DefByName) {
		lines = append(lines, "    omega")
	} else {
		for _, bh := range ctx.baseHyps[targetDef.Name] {
			lines = append(lines, fmt.Sprintf("    rw [%s]", bh))
		}
		if maxBaseIdx >= d {
			lines = append(lines, "    omega")
		} else {
			lines = append(lines, "    decide")
		}
	}

	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", kVar, ihName))

	// Link `f (k + 1 + j) = f (k + (j + 1))` for all overlapping goal/ih indices!
	for j := 1; j < d+maxShift; j++ {
		ka := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_ka%d", j))
		lines = append(lines, fmt.Sprintf("    have %s : %s (%s + 1 + %d) = %s (%s + %d) := congrArg %s (by omega)",
			ka, targetDef.Name, kVar, j, targetDef.Name, kVar, j+1, targetDef.Name))
	}

	// Instantiate step equations for `f ((k + 1) + (d - 1) + s)` using canonical args `[k+s .. k+s+d-1, k+1+d-1+s]`.
	for s := 0; s <= maxShift; s++ {
		args := make([]rcExpr, d+1)
		for j := 0; j < d; j++ {
			args[j] = rcVarPlus(kVar, s+j)
		}
		args[d] = rcExprPlus(rcVarPlus(kVar, 1), d-1+s)
		hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_ts%d", s))
		lines = append(lines, rcEmitStepWithCanonicalArgs(hs, ctx.stepHyps[targetDef.Name], targetDef, args, "    ")...)
	}

	// Emit `pow_succ` chain for each base `b` from `k` up to `k + 1 + d - 1 + maxShift`.
	maxPowOff := d + maxShift
	for _, b := range powBases {
		if b.Sign() < 0 {
			continue
		}
		for j := 0; j < maxPowOff; j++ {
			hp := rcFreshName(ctx.prob.Used, "_rc_pw")
			ePrev := rcFormatExprClean(rcVarPlus(kVar, j))
			eNext := rcFormatExprClean(rcVarPlus(kVar, j+1))
			if targetDef.RetType == rcTypeInt {
				lines = append(lines, fmt.Sprintf("    have %s : (%s : Int) ^ (%s) = (%s : Int) ^ (%s) * (%s : Int) := by",
					hp, b.String(), eNext, b.String(), ePrev, b.String()))
				lines = append(lines, fmt.Sprintf("      have _rc_pe : %s = (%s) + 1 := by omega", eNext, ePrev))
				lines = append(lines, "      rw [_rc_pe, Int.pow_succ]")
			} else {
				lines = append(lines, fmt.Sprintf("    have %s : %s ^ (%s) = %s ^ (%s) * %s := by",
					hp, b.String(), eNext, b.String(), ePrev, b.String()))
				lines = append(lines, fmt.Sprintf("      have _rc_pe : %s = (%s) + 1 := by omega", eNext, ePrev))
				lines = append(lines, "      rw [_rc_pe, Nat.pow_succ]")
			}
			// Also link `b ^ (k + 1 + j) = b ^ (k + (j + 1))` when j >= 1!
			if j >= 1 {
				hp2 := rcFreshName(ctx.prob.Used, "_rc_pwa")
				if targetDef.RetType == rcTypeInt {
					lines = append(lines, fmt.Sprintf("    have %s : (%s : Int) ^ (%s + 1 + %d) = (%s : Int) ^ (%s + %d) := congrArg ((%s : Int) ^ ·) (by omega)",
						hp2, b.String(), kVar, j, b.String(), kVar, j+1, b.String()))
				} else {
					lines = append(lines, fmt.Sprintf("    have %s : %s ^ (%s + 1 + %d) = %s ^ (%s + %d) := congrArg (%s ^ ·) (by omega)",
						hp2, b.String(), kVar, j, b.String(), kVar, j+1, b.String()))
				}
			}
		}
	}

	if rcPropIsLinearInFnsAndPows(goal, v, ctx.prob.DefByName) {
		lines = append(lines, "    omega")
	} else {
		if cl := rcEmitClearAll(ctx); cl != "" {
			lines = append(lines, "    "+cl)
		}
		lines = append(lines, "    grind")
	}

	if d == 1 {
		lines = append(lines, fmt.Sprintf("exact %s %s", tupName, v))
	} else {
		lines = append(lines, fmt.Sprintf("exact (%s %s).1", tupName, v))
	}
	return lines, true
}

// ============================================================================
// Engine R3-A — Single-Recurrence Companion-Matrix Quadratic Invariants (Cassini, etc.)
// ============================================================================

func rcSynthSingleCompanionInvariant(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}
	var targetDef *rcRecDef
	for _, d := range ctx.prob.Defs {
		if rcPropMentionsFn(goal, d.Name) {
			if targetDef != nil {
				return nil, false
			}
			targetDef = d
		}
	}
	if targetDef == nil || !targetDef.IsLinear || targetDef.Order != 2 {
		return nil, false
	}
	if rcPropHasScaledCall(goal, v, ctx.prob.DefByName) {
		return nil, false
	}
	// Companion-matrix quadratic invariants are nonlinear in f (otherwise R2-B/R2-C handles them).
	if rcPropIsLinearInFnsAndPows(goal, v, ctx.prob.DefByName) {
		return nil, false
	}

	shifts := rcCollectFnShifts(goal, targetDef.Name, v)
	if len(shifts) == 0 {
		return nil, false
	}
	maxShift := rcMaxInt(shifts)
	if maxShift < 1 || maxShift > 4 {
		return nil, false
	}

	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")
	var lines []string

	// Concrete base values up to maxShift for v = 0.
	for i := targetDef.Order; i <= maxShift; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, targetDef, i)...)
	}

	lines = append(lines, fmt.Sprintf("induction %s with", v))
	lines = append(lines, "| zero =>")
	lines = append(lines, "  "+rcZeroSimp)
	if cl := rcEmitClearAll(ctx); cl != "" {
		lines = append(lines, "  "+cl)
	}
	lines = append(lines, "  grind")

	lines = append(lines, fmt.Sprintf("| succ %s %s =>", v, ihName))
	// Unfold targetDef from v up to v + maxShift + 1 so all f(v+j) express in terms of (f v, f (v+1)).
	for j := 0; j <= maxShift-1; j++ {
		arg := rcVarPlus(v, j)
		tgt := rcExprPlus(rcVarPlus(v, 1), j+1)
		hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_cs%d", j))
		lines = append(lines, rcEmitShiftedStepEq(hs, ctx.stepHyps[targetDef.Name], targetDef, tgt, arg, "  ")...)
		// Also emit direct `v + (j + 2)` alias when j >= 0 so both `v + 2` and `v + 1 + 1` match.
		if j == 0 {
			hsa := rcFreshName(ctx.prob.Used, "_rc_cs0a")
			rhs := rcSubstExpr(targetDef.StepExpr, targetDef.StepVar, rcVar{Name: v})
			lines = append(lines, fmt.Sprintf("  have %s : %s (%s + 2) = %s := %s %s",
				hsa, targetDef.Name, v, rcFormatExprClean(rhs), ctx.stepHyps[targetDef.Name], v))
		}
	}
	if cl := rcEmitClearAll(ctx); cl != "" {
		lines = append(lines, "  "+cl)
	}
	lines = append(lines, "  grind")
	return lines, true
}

// ============================================================================
// Engine R3-B — Dual-Recurrence Cayley-Hamilton Shift-Matrix Invariants
// ============================================================================

func rcSynthDualShiftInvariant(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}
	if len(ctx.prob.Defs) != 2 {
		return nil, false
	}
	d0, d1 := ctx.prob.Defs[0], ctx.prob.Defs[1]
	if !rcPropMentionsFn(goal, d0.Name) || !rcPropMentionsFn(goal, d1.Name) {
		return nil, false
	}
	if !d0.IsLinear || !d1.IsLinear || d0.Order != 2 || d1.Order != 2 {
		return nil, false
	}
	if d0.RetType != d1.RetType || d0.HasNatSub || d1.HasNatSub {
		return nil, false
	}
	if d0.LinConst.Sign() != 0 || d1.LinConst.Sign() != 0 {
		return nil, false
	}
	// Require identical order-2 recurrence coefficients `(c0, c1)`.
	if d0.LinCoeffs[0].Cmp(d1.LinCoeffs[0]) != 0 || d0.LinCoeffs[1].Cmp(d1.LinCoeffs[1]) != 0 {
		return nil, false
	}
	if rcPropHasScaledCall(goal, v, ctx.prob.DefByName) {
		return nil, false
	}

	// Solve the exact 2x2 shift matrix:
	//   D * d0(k + 1) = a11 * d0(k) + a12 * d1(k)
	//   D * d1(k + 1) = a21 * d0(k) + a22 * d1(k)
	vals0 := ctx.prob.RecVals[d0.Name]
	vals1 := ctx.prob.RecVals[d1.Name]
	f0, f1, f2 := vals0[0], vals0[1], vals0[2]
	g0, g1, g2 := vals1[0], vals1[1], vals1[2]

	det := new(big.Int).Sub(new(big.Int).Mul(f0, g1), new(big.Int).Mul(f1, g0))
	if det.Sign() == 0 {
		return nil, false
	}
	a11 := new(big.Int).Sub(new(big.Int).Mul(f1, g1), new(big.Int).Mul(f2, g0))
	a12 := new(big.Int).Sub(new(big.Int).Mul(f0, f2), new(big.Int).Mul(f1, f1))
	a21 := new(big.Int).Sub(new(big.Int).Mul(g1, g1), new(big.Int).Mul(g2, g0))
	a22 := new(big.Int).Sub(new(big.Int).Mul(f0, g2), new(big.Int).Mul(f1, g1))
	D := new(big.Int).Set(det)
	if D.Sign() < 0 {
		D.Neg(D)
		a11.Neg(a11)
		a12.Neg(a12)
		a21.Neg(a21)
		a22.Neg(a22)
	}
	g := rcGCDAll(D, a11, a12, a21, a22)
	if g.Cmp(big.NewInt(1)) > 0 {
		D.Quo(D, g)
		a11.Quo(a11, g)
		a12.Quo(a12, g)
		a21.Quo(a21, g)
		a22.Quo(a22, g)
	}

	// Verify shift matrix on k = 0..8 numerically.
	for k := 0; k <= 8; k++ {
		lhs0 := new(big.Int).Mul(D, vals0[k+1])
		rhs0 := new(big.Int).Add(new(big.Int).Mul(a11, vals0[k]), new(big.Int).Mul(a12, vals1[k]))
		lhs1 := new(big.Int).Mul(D, vals1[k+1])
		rhs1 := new(big.Int).Add(new(big.Int).Mul(a21, vals0[k]), new(big.Int).Mul(a22, vals1[k]))
		if lhs0.Cmp(rhs0) != 0 || lhs1.Cmp(rhs1) != 0 {
			return nil, false
		}
	}

	// Format shift equations (move negative coeffs to LHS when RetType == Nat).
	formatShiftEq := func(fnName string, cF, cG *big.Int, kStr string) string {
		lhsTerms := []string{rcCoeffTerm(D, fmt.Sprintf("%s (%s + 1)", fnName, kStr), d0.RetType)}
		var rhsTerms []string
		if d0.RetType == rcTypeNat {
			if cF.Sign() > 0 {
				rhsTerms = append(rhsTerms, rcCoeffTerm(cF, fmt.Sprintf("%s %s", d0.Name, kStr), rcTypeNat))
			} else if cF.Sign() < 0 {
				lhsTerms = append(lhsTerms, rcCoeffTerm(new(big.Int).Neg(cF), fmt.Sprintf("%s %s", d0.Name, kStr), rcTypeNat))
			}
			if cG.Sign() > 0 {
				rhsTerms = append(rhsTerms, rcCoeffTerm(cG, fmt.Sprintf("%s %s", d1.Name, kStr), rcTypeNat))
			} else if cG.Sign() < 0 {
				lhsTerms = append(lhsTerms, rcCoeffTerm(new(big.Int).Neg(cG), fmt.Sprintf("%s %s", d1.Name, kStr), rcTypeNat))
			}
			if len(rhsTerms) == 0 {
				rhsTerms = []string{"0"}
			}
			return strings.Join(lhsTerms, " + ") + " = " + strings.Join(rhsTerms, " + ")
		}
		return fmt.Sprintf("%s = (%s) * %s %s + (%s) * %s %s",
			lhsTerms[0], cF.String(), d0.Name, kStr, cG.String(), d1.Name, kStr)
	}

	shiftName := rcFreshName(ctx.prob.Used, "_rc_shift")
	sk := rcFreshName(ctx.prob.Used, "_rc_sk")
	sih := rcFreshName(ctx.prob.Used, "_rc_sih")
	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")

	eq0 := formatShiftEq(d0.Name, a11, a12, sk)
	eq1 := formatShiftEq(d1.Name, a21, a22, sk)

	var lines []string
	lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, (%s) ∧ (%s) := by", shiftName, sk, eq0, eq1))
	lines = append(lines, fmt.Sprintf("  intro %s", sk))
	lines = append(lines, fmt.Sprintf("  induction %s with", sk))
	lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", sk, sih))
	rhs0 := rcSubstExpr(d0.StepExpr, d0.StepVar, rcVar{Name: sk})
	rhs1 := rcSubstExpr(d1.StepExpr, d1.StepVar, rcVar{Name: sk})
	lines = append(lines, fmt.Sprintf("    have _rc_s0 : %s (%s + 1 + 1) = %s := %s %s",
		d0.Name, sk, rcFormatExprClean(rhs0), ctx.stepHyps[d0.Name], sk))
	lines = append(lines, fmt.Sprintf("    have _rc_s1 : %s (%s + 1 + 1) = %s := %s %s",
		d1.Name, sk, rcFormatExprClean(rhs1), ctx.stepHyps[d1.Name], sk))
	lines = append(lines, "    omega")

	// Determine max shift of d0 / d1 in goal.
	maxShift := rcMaxInt(append(rcCollectFnShifts(goal, d0.Name, v), rcCollectFnShifts(goal, d1.Name, v)...))
	for i := d0.Order; i <= maxShift; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, d0, i)...)
		lines = append(lines, rcEmitConcreteStepVal(ctx, d1, i)...)
	}

	clearHyps := append(append([]string(nil), ctx.allHypNames...), shiftName)
	lines = append(lines, fmt.Sprintf("induction %s with", v))
	lines = append(lines, "| zero =>")
	lines = append(lines, "  "+rcZeroSimp)
	lines = append(lines, fmt.Sprintf("  clear %s", strings.Join(rcFilterNonBase(clearHyps, ctx), " ")))
	lines = append(lines, "  grind")
	lines = append(lines, fmt.Sprintf("| succ %s %s =>", v, ihName))
	for j := 0; j <= maxShift; j++ {
		sh := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_sh%d", j))
		lines = append(lines, fmt.Sprintf("  have %s := %s (%s)", sh, shiftName, rcFormatExprClean(rcVarPlus(v, j))))
	}
	lines = append(lines, fmt.Sprintf("  clear %s", strings.Join(clearHyps, " ")))
	lines = append(lines, "  grind")
	return lines, true
}

func rcFilterNonBase(hyps []string, ctx *rcCtx) []string {
	isBase := make(map[string]bool)
	for _, bhs := range ctx.baseHyps {
		for _, bh := range bhs {
			isBase[bh] = true
		}
	}
	var out []string
	for _, h := range hyps {
		if !isBase[h] {
			out = append(out, h)
		}
	}
	return out
}

// ============================================================================
// Engine R3-C — General Bilinear Addition Law & Index-Doubling Engine
// ============================================================================

type rcBilinearLaw struct {
	shift int      // s in D * f(m + k + s) = c00*f(m)f(k) + c01*(f(m)f(k+1)+f(m+1)f(k)) + c11*f(m+1)f(k+1)
	D     *big.Int // > 0
	c00   *big.Int
	c01   *big.Int
	c11   *big.Int
}

func rcDiscoverBilinearAdditionLaw(d *rcRecDef, vals []*big.Int) (rcBilinearLaw, bool) {
	if !d.IsLinear || d.Order != 2 || d.LinConst.Sign() != 0 || d.HasNatSub {
		return rcBilinearLaw{}, false
	}
	f0, f1, f2 := vals[0], vals[1], vals[2]

	// Try s in {1, 2, 0}; prefer all-nonnegative coefficients (especially for Nat), smallest D, fewest terms.
	bestFound := false
	var best rcBilinearLaw
	bestScore := 1 << 30

	for _, s := range []int{1, 2, 0} {
		// 3x3 rational system for (c00, c01, c11):
		//   (0,0): f0^2 * c00 + 2*f0*f1 * c01 + f1^2 * c11 = f(s)
		//   (0,1): f0*f1 * c00 + (f0*f2 + f1^2) * c01 + f1*f2 * c11 = f(s+1)
		//   (1,1): f1^2 * c00 + 2*f1*f2 * c01 + f2^2 * c11 = f(s+2)
		mat := [3][4]*big.Rat{
			{
				new(big.Rat).SetInt(new(big.Int).Mul(f0, f0)),
				new(big.Rat).SetInt(new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(f0, f1))),
				new(big.Rat).SetInt(new(big.Int).Mul(f1, f1)),
				new(big.Rat).SetInt(vals[s]),
			},
			{
				new(big.Rat).SetInt(new(big.Int).Mul(f0, f1)),
				new(big.Rat).SetInt(new(big.Int).Add(new(big.Int).Mul(f0, f2), new(big.Int).Mul(f1, f1))),
				new(big.Rat).SetInt(new(big.Int).Mul(f1, f2)),
				new(big.Rat).SetInt(vals[s+1]),
			},
			{
				new(big.Rat).SetInt(new(big.Int).Mul(f1, f1)),
				new(big.Rat).SetInt(new(big.Int).Mul(big.NewInt(2), new(big.Int).Mul(f1, f2))),
				new(big.Rat).SetInt(new(big.Int).Mul(f2, f2)),
				new(big.Rat).SetInt(vals[s+2]),
			},
		}
		sol, ok := rcSolve3x3Rat(mat)
		if !ok {
			continue
		}

		// Clear denominators to minimal integer (D > 0, c00, c01, c11).
		D := big.NewInt(1)
		for i := 0; i < 3; i++ {
			den := sol[i].Denom()
			g := new(big.Int).GCD(nil, nil, D, den)
			D.Mul(D, new(big.Int).Quo(den, g))
		}
		c := [3]*big.Int{}
		for i := 0; i < 3; i++ {
			mul := new(big.Int).Quo(D, sol[i].Denom())
			c[i] = new(big.Int).Mul(sol[i].Num(), mul)
		}
		g := rcGCDAll(D, c[0], c[1], c[2])
		if g.Cmp(big.NewInt(1)) > 0 {
			D.Quo(D, g)
			for i := 0; i < 3; i++ {
				c[i].Quo(c[i], g)
			}
		}

		// Verify on all (m, k) in [0..6] x [0..6].
		valid := true
		for m := 0; m <= 6 && valid; m++ {
			for k := 0; k <= 6; k++ {
				lhs := new(big.Int).Mul(D, vals[m+k+s])
				t0 := new(big.Int).Mul(c[0], new(big.Int).Mul(vals[m], vals[k]))
				t1 := new(big.Int).Mul(c[1], new(big.Int).Add(
					new(big.Int).Mul(vals[m], vals[k+1]),
					new(big.Int).Mul(vals[m+1], vals[k]),
				))
				t2 := new(big.Int).Mul(c[2], new(big.Int).Mul(vals[m+1], vals[k+1]))
				rhs := new(big.Int).Add(t0, new(big.Int).Add(t1, t2))
				if lhs.Cmp(rhs) != 0 {
					valid = false
					break
				}
			}
		}
		if !valid {
			continue
		}

		negCount := 0
		nzCount := 0
		for i := 0; i < 3; i++ {
			if c[i].Sign() < 0 {
				negCount++
			}
			if c[i].Sign() != 0 {
				nzCount++
			}
		}
		score := negCount*1000 + int(D.Int64())*10 + nzCount
		if !bestFound || score < bestScore {
			bestFound = true
			bestScore = score
			best = rcBilinearLaw{shift: s, D: D, c00: c[0], c01: c[1], c11: c[2]}
		}
	}
	return best, bestFound
}

func rcSolve3x3Rat(a [3][4]*big.Rat) ([3]*big.Rat, bool) {
	var out [3]*big.Rat
	for col := 0; col < 3; col++ {
		piv := -1
		for row := col; row < 3; row++ {
			if a[row][col].Sign() != 0 {
				piv = row
				break
			}
		}
		if piv == -1 {
			return out, false
		}
		a[col], a[piv] = a[piv], a[col]
		pv := new(big.Rat).Set(a[col][col])
		for j := col; j < 4; j++ {
			a[col][j] = new(big.Rat).Quo(a[col][j], pv)
		}
		for row := 0; row < 3; row++ {
			if row == col || a[row][col].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(a[row][col])
			for j := col; j < 4; j++ {
				sub := new(big.Rat).Mul(f, a[col][j])
				a[row][j] = new(big.Rat).Sub(a[row][j], sub)
			}
		}
	}
	for i := 0; i < 3; i++ {
		out[i] = a[i][3]
	}
	return out, true
}

func rcFormatBilinearEq(d *rcRecDef, law rcBilinearLaw, sumIdx, mStr, m1Str, kStr, k1Str string) string {
	var lhsTerms, rhsTerms []string
	lhsTerms = append(lhsTerms, rcCoeffTerm(law.D, fmt.Sprintf("%s (%s)", d.Name, sumIdx), d.RetType))

	addTerm := func(c *big.Int, prod string) {
		if c.Sign() == 0 {
			return
		}
		if d.RetType == rcTypeNat {
			if c.Sign() > 0 {
				rhsTerms = append(rhsTerms, rcCoeffTerm(c, prod, rcTypeNat))
			} else {
				lhsTerms = append(lhsTerms, rcCoeffTerm(new(big.Int).Neg(c), prod, rcTypeNat))
			}
		} else {
			rhsTerms = append(rhsTerms, fmt.Sprintf("(%s) * (%s)", c.String(), prod))
		}
	}

	addTerm(law.c00, fmt.Sprintf("%s (%s) * %s (%s)", d.Name, mStr, d.Name, kStr))
	addTerm(law.c01, fmt.Sprintf("%s (%s) * %s (%s) + %s (%s) * %s (%s)",
		d.Name, mStr, d.Name, k1Str, d.Name, m1Str, d.Name, kStr))
	addTerm(law.c11, fmt.Sprintf("%s (%s) * %s (%s)", d.Name, m1Str, d.Name, k1Str))

	if len(rhsTerms) == 0 {
		rhsTerms = []string{"0"}
	}
	return strings.Join(lhsTerms, " + ") + " = " + strings.Join(rhsTerms, " + ")
}

func rcEmitBilinearAdditionLemma(ctx *rcCtx, d *rcRecDef, law rcBilinearLaw) (lemName string, lines []string) {
	s := law.shift
	lemName = rcFreshName(ctx.prob.Used, "_rc_add")
	h0Name := rcFreshName(ctx.prob.Used, "_rc_add0")
	h1Name := rcFreshName(ctx.prob.Used, "_rc_add1")
	mVar := rcFreshName(ctx.prob.Used, "_rc_m")
	kVar := rcFreshName(ctx.prob.Used, "_rc_k")

	// Precompute concrete values f 2 .. f (s + 3) once.
	for i := d.Order; i <= s+3; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, d, i)...)
	}

	clearNoBase := rcFilterNonBase(ctx.allHypNames, ctx)

	// Helper: prove `hadd0 : ∀ k, Eq(0, k) ∧ Eq(0, k+1)` and `hadd1 : ∀ k, Eq(1, k) ∧ Eq(1, k+1)`.
	emitRow := func(rowName string, rowIdx int) {
		ih := rcFreshName(ctx.prob.Used, "_rc_rih")
		eqA := rcFormatBilinearEq(d, law, fmt.Sprintf("%s + %d", kVar, rowIdx+s),
			strconv.Itoa(rowIdx), strconv.Itoa(rowIdx+1), kVar, fmt.Sprintf("%s + 1", kVar))
		eqB := rcFormatBilinearEq(d, law, fmt.Sprintf("%s + %d", kVar, rowIdx+s+1),
			strconv.Itoa(rowIdx), strconv.Itoa(rowIdx+1), fmt.Sprintf("%s + 1", kVar), fmt.Sprintf("%s + 2", kVar))
		lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, (%s) ∧ (%s) := by", rowName, kVar, eqA, eqB))
		lines = append(lines, fmt.Sprintf("  intro %s", kVar))
		lines = append(lines, fmt.Sprintf("  induction %s with", kVar))
		lines = append(lines, "  | zero =>")
		lines = append(lines, "    "+rcZeroSimp)
		if len(clearNoBase) > 0 {
			lines = append(lines, fmt.Sprintf("    clear %s", strings.Join(clearNoBase, " ")))
		}
		lines = append(lines, "    grind")
		lines = append(lines, fmt.Sprintf("  | succ %s %s =>", kVar, ih))
		// Instantiate step equations for `f (k + 1 + rowIdx + s + 1)` and `f (k + 1 + 2)`.
		lines = append(lines, rcEmitShiftedStepEq(rcFreshName(ctx.prob.Used, "_rc_rs1"), ctx.stepHyps[d.Name], d,
			rcExprPlus(rcVarPlus(kVar, 1), rowIdx+s+1), rcVarPlus(kVar, rowIdx+s), "    ")...)
		lines = append(lines, rcEmitShiftedStepEq(rcFreshName(ctx.prob.Used, "_rc_rs2"), ctx.stepHyps[d.Name], d,
			rcExprPlus(rcVarPlus(kVar, 1), 2), rcVarPlus(kVar, 1), "    ")...)
		// Also provide equality aliases `k + 1 + c = k + (c + 1)` for `f` arguments that `ih` mentions!
		lines = append(lines, fmt.Sprintf("    have _rc_ra1 : %s (%s + 1 + %d) = %s (%s + %d) := congrArg %s (by omega)",
			d.Name, kVar, rowIdx+s, d.Name, kVar, rowIdx+s+1, d.Name))
		lines = append(lines, fmt.Sprintf("    have _rc_ra2 : %s (%s + 1 + 1) = %s (%s + 2) := congrArg %s (by omega)",
			d.Name, kVar, d.Name, kVar, d.Name))
		if len(clearNoBase) > 0 {
			lines = append(lines, fmt.Sprintf("    clear %s", strings.Join(clearNoBase, " ")))
		}
		lines = append(lines, "    grind")
	}

	emitRow(h0Name, 0)
	emitRow(h1Name, 1)

	// Main 2D addition law by induction on m:
	//   `(∀ k, Eq(m, k)) ∧ (∀ k, Eq(m + 1, k))`
	mih := rcFreshName(ctx.prob.Used, "_rc_mih")
	eqM := rcFormatBilinearEq(d, law, fmt.Sprintf("%s + %s + %d", mVar, kVar, s),
		mVar, fmt.Sprintf("%s + 1", mVar), kVar, fmt.Sprintf("%s + 1", kVar))
	eqM1 := rcFormatBilinearEq(d, law, fmt.Sprintf("%s + 1 + %s + %d", mVar, kVar, s),
		fmt.Sprintf("%s + 1", mVar), fmt.Sprintf("%s + 2", mVar), kVar, fmt.Sprintf("%s + 1", kVar))
	lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, (∀ %s : Nat, %s) ∧ (∀ %s : Nat, %s) := by",
		lemName, mVar, kVar, eqM, kVar, eqM1))
	lines = append(lines, fmt.Sprintf("  intro %s", mVar))
	lines = append(lines, fmt.Sprintf("  induction %s with", mVar))
	lines = append(lines, "  | zero =>")
	lines = append(lines, fmt.Sprintf("    refine ⟨fun %s => ?_, fun %s => ?_⟩", kVar, kVar))
	lines = append(lines, fmt.Sprintf("    · have _rc_e : 0 + %s + %d = %s + %d := by omega", kVar, s, kVar, s))
	lines = append(lines, fmt.Sprintf("      rw [_rc_e]; exact (%s %s).1", h0Name, kVar))
	lines = append(lines, fmt.Sprintf("    · have _rc_e : 0 + 1 + %s + %d = %s + %d := by omega", kVar, s, kVar, s+1))
	lines = append(lines, fmt.Sprintf("      have _rc_e1 : (0 : Nat) + 1 = 1 := rfl"))
	lines = append(lines, fmt.Sprintf("      have _rc_e2 : (0 : Nat) + 2 = 2 := rfl"))
	lines = append(lines, fmt.Sprintf("      rw [_rc_e, _rc_e1, _rc_e2]; exact (%s %s).1", h1Name, kVar))
	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", mVar, mih))
	lines = append(lines, fmt.Sprintf("    refine ⟨%s.2, fun %s => ?_⟩", mih, kVar))
	lines = append(lines, rcEmitShiftedStepEq(rcFreshName(ctx.prob.Used, "_rc_ms0"), ctx.stepHyps[d.Name], d,
		rcVarPlus(mVar, 2), rcVar{Name: mVar}, "    ")...)
	lines = append(lines, rcEmitShiftedStepEq(rcFreshName(ctx.prob.Used, "_rc_ms1"), ctx.stepHyps[d.Name], d,
		rcExprPlus(rcVarPlus(mVar, 1), 2), rcVarPlus(mVar, 1), "    ")...)
	lines = append(lines, fmt.Sprintf("    have _rc_ma1 : %s (%s + 1 + 1) = %s (%s + 2) := congrArg %s (by omega)",
		d.Name, mVar, d.Name, mVar, d.Name))
	lines = append(lines, rcEmitShiftedStepEq(rcFreshName(ctx.prob.Used, "_rc_mmk"), ctx.stepHyps[d.Name], d,
		rcBin{Op: "+", Left: rcBin{Op: "+", Left: rcExprPlus(rcVarPlus(mVar, 1), 1), Right: rcVar{Name: kVar}}, Right: rcIntLit{Val: big.NewInt(int64(s))}},
		rcBin{Op: "+", Left: rcBin{Op: "+", Left: rcVar{Name: mVar}, Right: rcVar{Name: kVar}}, Right: rcIntLit{Val: big.NewInt(int64(s))}},
		"    ")...)
	lines = append(lines, fmt.Sprintf("    have _rc_ma2 : %s (%s + %s + %d + 1) = %s (%s + 1 + %s + %d) := congrArg %s (by omega)",
		d.Name, mVar, kVar, s, d.Name, mVar, kVar, s, d.Name))
	lines = append(lines, fmt.Sprintf("    have _rc_hi1 := %s.1 %s", mih, kVar))
	lines = append(lines, fmt.Sprintf("    have _rc_hi2 := %s.2 %s", mih, kVar))
	clearAll := append(append([]string(nil), ctx.allHypNames...), h0Name, h1Name, mih)
	lines = append(lines, fmt.Sprintf("    clear %s", strings.Join(clearAll, " ")))
	lines = append(lines, "    grind")

	return lemName, lines
}

func rcSynthIndexDoubling(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}

	// Find a single order-2 linear recurrence appearing with doubled index `2 * v + offset`.
	scaledCalls := rcCollectScaledCalls(goal, v, ctx.prob.DefByName)
	var targetDef *rcRecDef
	var doubledOffsets []int
	for _, sc := range scaledCalls {
		if sc.stride == 2 {
			if targetDef == nil {
				targetDef = sc.def
			} else if targetDef != sc.def {
				return nil, false
			}
			doubledOffsets = append(doubledOffsets, sc.offset)
		} else if sc.stride != 1 {
			return nil, false
		}
	}
	if targetDef == nil || len(doubledOffsets) == 0 {
		return nil, false
	}
	doubledOffsets = rcDedupeInts(doubledOffsets)

	// Discover the exact bilinear addition law for targetDef.
	law, ok := rcDiscoverBilinearAdditionLaw(targetDef, ctx.prob.RecVals[targetDef.Name])
	if !ok {
		return nil, false
	}

	lemName, lines := rcEmitBilinearAdditionLemma(ctx, targetDef, law)

	// Check if any doubled offset is strictly smaller than `law.shift` (e.g. `f(2*n)` when `s = 1`):
	// if so, split `cases v with | zero => ... | succ v' => ...` so `2*(v'+1)+off = 2*v'+(off+2) >= s`.
	needZeroSplit := false
	for _, off := range doubledOffsets {
		if off < law.shift {
			needZeroSplit = true
			break
		}
	}

	emitSpecAndClose := func(curV string, offShift int, indent string) []string {
		var out []string
		maxLinShift := rcMaxInt(rcCollectFnShifts(goal, targetDef.Name, v)) + offShift
		if maxLinShift < 1 {
			maxLinShift = 1
		}

		// Instantiate `lemName` for each doubled index `2 * curV + (off + 2*offShift)`.
		for idx, off := range doubledOffsets {
			effOff := off + 2*offShift
			delta := effOff - law.shift
			a := delta / 2
			b := delta - a
			if a+1 > maxLinShift {
				maxLinShift = a + 1
			}
			if b+1 > maxLinShift {
				maxLinShift = b + 1
			}
			mArg := rcFormatExprClean(rcVarPlus(curV, a))
			kArg := rcFormatExprClean(rcVarPlus(curV, b))
			m1Arg := rcFormatExprClean(rcVarPlus(curV, a+1))
			k1Arg := rcFormatExprClean(rcVarPlus(curV, b+1))
			var tgtIdx string
			if offShift == 0 {
				tgtIdx = rcFormatExprClean(rcScaledVar(2, curV, off))
			} else {
				tgtIdx = rcFormatExprClean(rcScaledVar(2, fmt.Sprintf("(%s + 1)", curV), off))
			}
			hspec := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_sp%d", idx))
			specEq := rcFormatBilinearEq(targetDef, law, tgtIdx, mArg, m1Arg, kArg, k1Arg)
			out = append(out, fmt.Sprintf("%shave %s : %s := by", indent, hspec, specEq))
			out = append(out, fmt.Sprintf("%s  have _rc_raw := (%s (%s)).1 (%s)", indent, lemName, mArg, kArg))
			out = append(out, fmt.Sprintf("%s  have _rc_heq : %s = (%s) + (%s) + %d := by omega", indent, tgtIdx, mArg, kArg, law.shift))
			if a > 0 {
				out = append(out, fmt.Sprintf("%s  have _rc_hm1 : (%s) + 1 = %s := by omega", indent, mArg, m1Arg))
			}
			if b > 0 {
				out = append(out, fmt.Sprintf("%s  have _rc_hk1 : (%s) + 1 = %s := by omega", indent, kArg, k1Arg))
			}
			out = append(out, fmt.Sprintf("%s  try simp only [_rc_heq] at _rc_raw ⊢", indent))
			if a > 0 {
				out = append(out, fmt.Sprintf("%s  try simp only [_rc_hm1] at _rc_raw ⊢", indent))
			}
			if b > 0 {
				out = append(out, fmt.Sprintf("%s  try simp only [_rc_hk1] at _rc_raw ⊢", indent))
			}
			out = append(out, fmt.Sprintf("%s  exact _rc_raw", indent))
		}

		// Instantiate `hstep` from `curV` up to `curV + maxLinShift` so all linear shifts
		// express in terms of `f curV` and `f (curV + 1)`.
		for j := 0; j+targetDef.Order <= maxLinShift; j++ {
			hs := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_ls%d", j))
			out = append(out, rcEmitShiftedStepEq(hs, ctx.stepHyps[targetDef.Name], targetDef,
				rcVarPlus(curV, j+targetDef.Order), rcVarPlus(curV, j), indent)...)
			if offShift > 0 {
				hsa := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_lsa%d", j))
				out = append(out, fmt.Sprintf("%shave %s : %s (%s + 1 + %d) = %s (%s + %d) := congrArg %s (by omega)",
					indent, hsa, targetDef.Name, curV, j+1, targetDef.Name, curV, j+2, targetDef.Name))
			}
		}

		// Handle Nat subtraction `A - B = C` (or `C = A - B`) cleanly by proving `A = C + B` via `grind`, then `omega`!
		curCmp := cmp
		if offShift > 0 {
			curCmp = rcSubstProp(cmp, v, rcVarPlus(curV, 1)).(rcCmpProp)
		}
		clearAll := append(append([]string(nil), ctx.allHypNames...), lemName)
		if targetDef.RetType == rcTypeNat {
			if lsub, ok := curCmp.Left.(rcBin); ok && lsub.Op == "-" {
				haddEq := rcFreshName(ctx.prob.Used, "_rc_sub_add")
				out = append(out, fmt.Sprintf("%shave %s : %s = %s + %s := by",
					indent, haddEq, rcFormatExprClean(lsub.Left), rcFormatExprClean(curCmp.Right), rcFormatExprClean(lsub.Right)))
				out = append(out, fmt.Sprintf("%s  clear %s", indent, strings.Join(clearAll, " ")))
				out = append(out, indent+"  grind")
				out = append(out, indent+"omega")
				return out
			}
			if rsub, ok := curCmp.Right.(rcBin); ok && rsub.Op == "-" {
				haddEq := rcFreshName(ctx.prob.Used, "_rc_sub_add")
				out = append(out, fmt.Sprintf("%shave %s : %s = %s + %s := by",
					indent, haddEq, rcFormatExprClean(rsub.Left), rcFormatExprClean(curCmp.Left), rcFormatExprClean(rsub.Right)))
				out = append(out, fmt.Sprintf("%s  clear %s", indent, strings.Join(clearAll, " ")))
				out = append(out, indent+"  grind")
				out = append(out, indent+"omega")
				return out
			}
		}

		out = append(out, fmt.Sprintf("%sclear %s", indent, strings.Join(clearAll, " ")))
		out = append(out, indent+"grind")
		return out
	}

	if needZeroSplit {
		vSub := rcFreshName(ctx.prob.Used, "_rc_n")
		clearNoBase := append(rcFilterNonBase(ctx.allHypNames, ctx), lemName)
		lines = append(lines, fmt.Sprintf("cases %s with", v))
		lines = append(lines, "| zero =>")
		lines = append(lines, "  "+rcZeroSimp)
		lines = append(lines, fmt.Sprintf("  clear %s", strings.Join(clearNoBase, " ")))
		lines = append(lines, "  grind")
		lines = append(lines, fmt.Sprintf("| succ %s =>", vSub))
		lines = append(lines, emitSpecAndClose(vSub, 1, "  ")...)
	} else {
		lines = append(lines, emitSpecAndClose(v, 0, "")...)
	}

	return lines, true
}

func rcSynthBinaryAdditionGoal(ctx *rcCtx, mVar, kVar string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}
	var targetDef *rcRecDef
	for _, d := range ctx.prob.Defs {
		if rcPropMentionsFn(goal, d.Name) {
			if targetDef != nil {
				return nil, false
			}
			targetDef = d
		}
	}
	if targetDef == nil || !targetDef.IsLinear || targetDef.Order != 2 || targetDef.HasNatSub {
		return nil, false
	}
	law, ok := rcDiscoverBilinearAdditionLaw(targetDef, ctx.prob.RecVals[targetDef.Name])
	if !ok {
		return nil, false
	}
	lemName, lines := rcEmitBilinearAdditionLemma(ctx, targetDef, law)
	hspec := rcFreshName(ctx.prob.Used, "_rc_bspec")
	lines = append(lines, fmt.Sprintf("have %s := (%s %s).1 %s", hspec, lemName, mVar, kVar))
	clearAll := append(append([]string(nil), ctx.allHypNames...), lemName)
	lines = append(lines, fmt.Sprintf("clear %s", strings.Join(clearAll, " ")))
	lines = append(lines, "grind")
	return lines, true
}

// ============================================================================
// AST Analysis, Polynomial Division & Proof Emission Helpers
// ============================================================================

const rcZeroSimp = "(try simp only [Nat.mul_zero]); (try simp only [Nat.zero_add]); (try simp only [Nat.add_zero])"

func rcEmitConcreteStepVal(ctx *rcCtx, d *rcRecDef, idx int) []string {
	if idx < d.Order || idx >= len(ctx.prob.RecVals[d.Name]) {
		return nil
	}
	hv := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_%s_v%d", d.Name, idx))
	arg := idx - d.Order
	rhs := rcFoldConstNat(rcSubstExpr(d.StepExpr, d.StepVar, rcIntLit{Val: big.NewInt(int64(arg))}))
	val := ctx.prob.RecVals[d.Name][idx]
	valStr := val.String()
	if val.Sign() < 0 {
		valStr = fmt.Sprintf("(%s : Int)", valStr)
	}
	return []string{
		fmt.Sprintf("have %s : %s %d = %s := by", hv, d.Name, idx, valStr),
		fmt.Sprintf("  have _rc_cs : %s %d = %s := %s %d", d.Name, idx, rcFormatExprClean(rhs), ctx.stepHyps[d.Name], arg),
		"  omega",
	}
}

func rcEmitClearAll(ctx *rcCtx) string {
	clearList := rcFilterNonBase(ctx.allHypNames, ctx)
	if len(clearList) == 0 {
		return ""
	}
	return "clear " + strings.Join(clearList, " ")
}

type rcScaledCall struct {
	def    *rcRecDef
	stride int
	offset int
}

func rcCollectScaledCalls(p rcProp, v string, defs map[string]*rcRecDef) []rcScaledCall {
	var out []rcScaledCall
	var walkE func(e rcExpr)
	walkE = func(e rcExpr) {
		switch node := e.(type) {
		case rcCall:
			if d, ok := defs[node.Fn]; ok && len(node.Args) == 1 {
				if s, o, okL := rcExtractLinearVar(node.Args[0], v); okL && s >= 1 {
					out = append(out, rcScaledCall{def: d, stride: s, offset: o})
				}
			}
			for _, a := range node.Args {
				walkE(a)
			}
		case rcBin:
			walkE(node.Left)
			walkE(node.Right)
		case rcNeg:
			walkE(node.Sub)
		case rcOfNat:
			walkE(node.Sub)
		case rcToNat:
			walkE(node.Sub)
		case rcAscribe:
			walkE(node.Sub)
		}
	}
	var walkP func(pr rcProp)
	walkP = func(pr rcProp) {
		switch node := pr.(type) {
		case rcCmpProp:
			walkE(node.Left)
			walkE(node.Right)
		case rcAndProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcOrProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcNotProp:
			walkP(node.Sub)
		case rcImpProp:
			walkP(node.Prem)
			walkP(node.Concl)
		}
	}
	walkP(p)
	return out
}

func rcPropHasScaledCall(p rcProp, v string, defs map[string]*rcRecDef) bool {
	for _, sc := range rcCollectScaledCalls(p, v, defs) {
		if sc.stride > 1 {
			return true
		}
	}
	return false
}

func rcCollectFnShifts(p rcProp, fn, v string) []int {
	var out []int
	var walkP func(pr rcProp)
	walkP = func(pr rcProp) {
		switch node := pr.(type) {
		case rcCmpProp:
			out = append(out, rcCollectFnShiftsInExpr(node.Left, fn, v)...)
			out = append(out, rcCollectFnShiftsInExpr(node.Right, fn, v)...)
		case rcAndProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcOrProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcNotProp:
			walkP(node.Sub)
		case rcImpProp:
			walkP(node.Prem)
			walkP(node.Concl)
		}
	}
	walkP(p)
	return out
}

func rcCollectFnShiftsInExpr(e rcExpr, fn, v string) []int {
	var out []int
	var walk func(ex rcExpr)
	walk = func(ex rcExpr) {
		switch node := ex.(type) {
		case rcCall:
			if node.Fn == fn && len(node.Args) == 1 {
				if a, b, ok := rcExtractLinearVar(node.Args[0], v); ok && a == 1 {
					out = append(out, b)
				}
			}
			for _, arg := range node.Args {
				walk(arg)
			}
		case rcBin:
			walk(node.Left)
			walk(node.Right)
		case rcNeg:
			walk(node.Sub)
		case rcOfNat:
			walk(node.Sub)
		case rcToNat:
			walk(node.Sub)
		case rcAscribe:
			walk(node.Sub)
		}
	}
	walk(e)
	return out
}

func rcCollectPowBasesInProp(p rcProp, v string) []*big.Int {
	var out []*big.Int
	var walkP func(pr rcProp)
	walkP = func(pr rcProp) {
		switch node := pr.(type) {
		case rcCmpProp:
			out = append(out, rcCollectPowBasesInExpr(node.Left, v)...)
			out = append(out, rcCollectPowBasesInExpr(node.Right, v)...)
		case rcAndProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcOrProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcNotProp:
			walkP(node.Sub)
		case rcImpProp:
			walkP(node.Prem)
			walkP(node.Concl)
		}
	}
	walkP(p)
	return out
}

func rcCollectPowBasesInExpr(e rcExpr, v string) []*big.Int {
	var out []*big.Int
	var walk func(ex rcExpr)
	walk = func(ex rcExpr) {
		switch node := ex.(type) {
		case rcBin:
			if node.Op == "^" && rcExprMentionsVar(node.Right, v) {
				if c, ok := rcEvalConstInt(node.Left); ok {
					out = append(out, c)
				}
			}
			walk(node.Left)
			walk(node.Right)
		case rcCall:
			for _, a := range node.Args {
				walk(a)
			}
		case rcNeg:
			walk(node.Sub)
		case rcOfNat:
			walk(node.Sub)
		case rcToNat:
			walk(node.Sub)
		case rcAscribe:
			walk(node.Sub)
		}
	}
	walk(e)
	return out
}

func rcExprMentionsVar(e rcExpr, v string) bool {
	switch node := e.(type) {
	case rcVar:
		return node.Name == v
	case rcBin:
		return rcExprMentionsVar(node.Left, v) || rcExprMentionsVar(node.Right, v)
	case rcCall:
		for _, a := range node.Args {
			if rcExprMentionsVar(a, v) {
				return true
			}
		}
	case rcNeg:
		return rcExprMentionsVar(node.Sub, v)
	case rcOfNat:
		return rcExprMentionsVar(node.Sub, v)
	case rcToNat:
		return rcExprMentionsVar(node.Sub, v)
	case rcAscribe:
		return rcExprMentionsVar(node.Sub, v)
	}
	return false
}

// rcPropIsLinearInFnsAndPows returns true if every product/power in the proposition
// multiplies at most a constant by a function call, a `b ^ expr`, or a variable (so `omega` applies).
func rcPropIsLinearInFnsAndPows(p rcProp, v string, defs map[string]*rcRecDef) bool {
	var isLinExpr func(e rcExpr) bool
	isLinExpr = func(e rcExpr) bool {
		switch node := e.(type) {
		case rcIntLit, rcVar:
			return true
		case rcNeg:
			return isLinExpr(node.Sub)
		case rcOfNat, rcToNat:
			return false
		case rcAscribe:
			return isLinExpr(node.Sub)
		case rcCall:
			if _, ok := defs[node.Fn]; ok {
				return true
			}
			return false
		case rcBin:
			switch node.Op {
			case "+", "-":
				return isLinExpr(node.Left) && isLinExpr(node.Right)
			case "*":
				if rcExprIsConstant(node.Left) {
					return isLinExpr(node.Right)
				}
				if rcExprIsConstant(node.Right) {
					return isLinExpr(node.Left)
				}
				return false
			case "^":
				// `const ^ expr` is treated as an atomic term for `omega` (expanded via `pow_succ`).
				return rcExprIsConstant(node.Left)
			case "%", "/":
				return rcExprIsConstant(node.Right) && isLinExpr(node.Left)
			}
		}
		return false
	}
	switch node := p.(type) {
	case rcCmpProp:
		return isLinExpr(node.Left) && isLinExpr(node.Right)
	case rcAndProp:
		return rcPropIsLinearInFnsAndPows(node.Left, v, defs) && rcPropIsLinearInFnsAndPows(node.Right, v, defs)
	case rcOrProp:
		return rcPropIsLinearInFnsAndPows(node.Left, v, defs) && rcPropIsLinearInFnsAndPows(node.Right, v, defs)
	case rcNotProp:
		return rcPropIsLinearInFnsAndPows(node.Sub, v, defs)
	default:
		return false
	}
}

type rcDivEntry struct {
	num rcExpr
	d   int
}

func rcCollectConstDivs(e rcExpr, v string) []rcDivEntry {
	var out []rcDivEntry
	var walk func(ex rcExpr)
	walk = func(ex rcExpr) {
		switch node := ex.(type) {
		case rcBin:
			if node.Op == "/" && rcExprMentionsVar(node.Left, v) {
				if c, ok := rcEvalConstInt(node.Right); ok && c.IsInt64() && c.Int64() >= 2 && c.Int64() <= 12 {
					out = append(out, rcDivEntry{num: node.Left, d: int(c.Int64())})
				}
			}
			walk(node.Left)
			walk(node.Right)
		case rcCall:
			for _, a := range node.Args {
				walk(a)
			}
		case rcNeg:
			walk(node.Sub)
		case rcOfNat:
			walk(node.Sub)
		case rcToNat:
			walk(node.Sub)
		case rcAscribe:
			walk(node.Sub)
		}
	}
	walk(e)
	return out
}

func rcCollectConstDivsInProp(p rcProp, v string) []rcDivEntry {
	var out []rcDivEntry
	switch node := p.(type) {
	case rcCmpProp:
		out = append(out, rcCollectConstDivs(node.Left, v)...)
		out = append(out, rcCollectConstDivs(node.Right, v)...)
	case rcAndProp:
		out = append(out, rcCollectConstDivsInProp(node.Left, v)...)
		out = append(out, rcCollectConstDivsInProp(node.Right, v)...)
	case rcOrProp:
		out = append(out, rcCollectConstDivsInProp(node.Left, v)...)
		out = append(out, rcCollectConstDivsInProp(node.Right, v)...)
	case rcNotProp:
		out = append(out, rcCollectConstDivsInProp(node.Sub, v)...)
	}
	return out
}

func rcDedupeDivs(in []rcDivEntry) []rcDivEntry {
	seen := make(map[string]bool)
	var out []rcDivEntry
	for _, dv := range in {
		key := fmt.Sprintf("%s/%d", rcFormatExprClean(dv.num), dv.d)
		if !seen[key] {
			seen[key] = true
			out = append(out, dv)
		}
	}
	return out
}

// rcComputePolyDivQuotients parses a univariate Nat polynomial `num(v)` and,
// for each residue `r in 0..d-1`, substitutes `v = d * q + r` and checks that
// every coefficient of the resulting polynomial in `q` is an exact nonnegative
// multiple of `d`, returning the exact quotient expression `Q_r(v / d)`.
func rcComputePolyDivQuotients(num rcExpr, v string, d int) ([]rcExpr, bool) {
	poly, ok := rcExprToUniPoly(num, v)
	if !ok || len(poly) == 0 {
		return nil, false
	}
	D := big.NewInt(int64(d))
	qExpr := rcBin{Op: "/", Left: rcVar{Name: v}, Right: rcIntLit{Val: big.NewInt(int64(d))}}
	quots := make([]rcExpr, d)
	for r := 0; r < d; r++ {
		// Substitute v = d*q + r into poly.
		subPoly := rcPolyComposeLinear(poly, D, big.NewInt(int64(r)))
		qCoeffs := make([]*big.Int, len(subPoly))
		for i, c := range subPoly {
			rem := new(big.Int).Rem(c, D)
			if rem.Sign() != 0 {
				return nil, false
			}
			qc := new(big.Int).Quo(c, D)
			if qc.Sign() < 0 {
				return nil, false
			}
			qCoeffs[i] = qc
		}
		quots[r] = rcPolyToExpr(qCoeffs, qExpr)
	}
	return quots, true
}

func rcExprToUniPoly(e rcExpr, v string) ([]*big.Int, bool) {
	switch node := e.(type) {
	case rcIntLit:
		return []*big.Int{new(big.Int).Set(node.Val)}, true
	case rcVar:
		if node.Name != v {
			return nil, false
		}
		return []*big.Int{big.NewInt(0), big.NewInt(1)}, true
	case rcBin:
		switch node.Op {
		case "+":
			a, ok1 := rcExprToUniPoly(node.Left, v)
			b, ok2 := rcExprToUniPoly(node.Right, v)
			if !ok1 || !ok2 {
				return nil, false
			}
			return rcPolyAdd(a, b), true
		case "*":
			a, ok1 := rcExprToUniPoly(node.Left, v)
			b, ok2 := rcExprToUniPoly(node.Right, v)
			if !ok1 || !ok2 {
				return nil, false
			}
			return rcPolyMul(a, b), true
		case "^":
			a, ok1 := rcExprToUniPoly(node.Left, v)
			k, ok2 := rcEvalConstInt(node.Right)
			if !ok1 || !ok2 || !k.IsInt64() || k.Int64() < 0 || k.Int64() > 6 {
				return nil, false
			}
			res := []*big.Int{big.NewInt(1)}
			for i := int64(0); i < k.Int64(); i++ {
				res = rcPolyMul(res, a)
			}
			return res, true
		}
	}
	return nil, false
}

func rcPolyAdd(a, b []*big.Int) []*big.Int {
	n := len(a)
	if len(b) > n {
		n = len(b)
	}
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		out[i] = big.NewInt(0)
		if i < len(a) {
			out[i].Add(out[i], a[i])
		}
		if i < len(b) {
			out[i].Add(out[i], b[i])
		}
	}
	return out
}

func rcPolyMul(a, b []*big.Int) []*big.Int {
	out := make([]*big.Int, len(a)+len(b)-1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	for i, ca := range a {
		for j, cb := range b {
			out[i+j].Add(out[i+j], new(big.Int).Mul(ca, cb))
		}
	}
	return out
}

func rcPolyComposeLinear(poly []*big.Int, a, b *big.Int) []*big.Int {
	// Evaluate poly(a * q + b) as a polynomial in q.
	lin := []*big.Int{new(big.Int).Set(b), new(big.Int).Set(a)}
	pow := []*big.Int{big.NewInt(1)}
	res := []*big.Int{big.NewInt(0)}
	for _, c := range poly {
		scaled := make([]*big.Int, len(pow))
		for j, p := range pow {
			scaled[j] = new(big.Int).Mul(c, p)
		}
		res = rcPolyAdd(res, scaled)
		pow = rcPolyMul(pow, lin)
	}
	return res
}

func rcPolyToExpr(coeffs []*big.Int, x rcExpr) rcExpr {
	var acc rcExpr
	for deg := len(coeffs) - 1; deg >= 0; deg-- {
		c := coeffs[deg]
		if c.Sign() == 0 {
			continue
		}
		var term rcExpr
		if deg == 0 {
			term = rcIntLit{Val: new(big.Int).Set(c)}
		} else {
			var xp rcExpr = x
			if deg > 1 {
				xp = rcBin{Op: "^", Left: x, Right: rcIntLit{Val: big.NewInt(int64(deg))}}
			}
			if c.Cmp(big.NewInt(1)) == 0 {
				term = xp
			} else {
				term = rcBin{Op: "*", Left: rcIntLit{Val: new(big.Int).Set(c)}, Right: xp}
			}
		}
		if acc == nil {
			acc = term
		} else {
			acc = rcBin{Op: "+", Left: acc, Right: term}
		}
	}
	if acc == nil {
		return rcIntLit{Val: big.NewInt(0)}
	}
	return acc
}

func rcMaxNatVarSubInProp(p rcProp, v string) int {
	maxC := 0
	var walkE func(e rcExpr)
	walkE = func(e rcExpr) {
		switch node := e.(type) {
		case rcBin:
			if node.Op == "-" {
				if lv, okV := node.Left.(rcVar); okV && lv.Name == v {
					if c, okC := rcEvalConstInt(node.Right); okC && c.IsInt64() && c.Int64() > int64(maxC) {
						maxC = int(c.Int64())
					}
				}
			}
			walkE(node.Left)
			walkE(node.Right)
		case rcCall:
			for _, a := range node.Args {
				walkE(a)
			}
		case rcNeg:
			walkE(node.Sub)
		case rcOfNat:
			walkE(node.Sub)
		case rcToNat:
			walkE(node.Sub)
		case rcAscribe:
			walkE(node.Sub)
		}
	}
	var walkP func(pr rcProp)
	walkP = func(pr rcProp) {
		switch node := pr.(type) {
		case rcCmpProp:
			walkE(node.Left)
			walkE(node.Right)
		case rcAndProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcOrProp:
			walkP(node.Left)
			walkP(node.Right)
		case rcNotProp:
			walkP(node.Sub)
		}
	}
	walkP(p)
	return maxC
}

func rcCoeffTerm(c *big.Int, expr string, typ rcValType) string {
	if c.Cmp(big.NewInt(1)) == 0 {
		return expr
	}
	if typ == rcTypeInt && c.Sign() < 0 {
		return fmt.Sprintf("(%s) * (%s)", c.String(), expr)
	}
	return fmt.Sprintf("%s * (%s)", c.String(), expr)
}

func rcGCDAll(vals ...*big.Int) *big.Int {
	g := big.NewInt(0)
	for _, v := range vals {
		abs := new(big.Int).Abs(v)
		if g.Sign() == 0 {
			g.Set(abs)
		} else if abs.Sign() != 0 {
			g.GCD(nil, nil, g, abs)
		}
	}
	if g.Sign() == 0 {
		return big.NewInt(1)
	}
	return g
}

func rcMaxInt(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	m := xs[0]
	for _, x := range xs[1:] {
		if x > m {
			m = x
		}
	}
	return m
}

func rcMinInt(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	m := xs[0]
	for _, x := range xs[1:] {
		if x < m {
			m = x
		}
	}
	return m
}

func rcDedupeInts(xs []int) []int {
	seen := make(map[int]bool)
	var out []int
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	sort.Ints(out)
	return out
}

func rcDedupeBigInts(xs []*big.Int) []*big.Int {
	seen := make(map[string]bool)
	var out []*big.Int
	for _, x := range xs {
		k := x.String()
		if !seen[k] {
			seen[k] = true
			out = append(out, x)
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Cmp(out[j]) < 0 })
	return out
}

// ============================================================================
// Engine R2-E (ext) — Self-Period Modular Invariants (`f(n+P) % M = f n % M`)
// ============================================================================

func rcSynthSelfPeriodMod(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok || cmp.Op != "=" {
		return nil, false
	}
	bl, okL := cmp.Left.(rcBin)
	br, okR := cmp.Right.(rcBin)
	if !okL || !okR || bl.Op != "%" || br.Op != "%" {
		return nil, false
	}
	mL, okML := rcEvalConstInt(bl.Right)
	mR, okMR := rcEvalConstInt(br.Right)
	if !okML || !okMR || !mL.IsInt64() || mL.Cmp(mR) != 0 || mL.Int64() < 2 || mL.Int64() > 64 {
		return nil, false
	}
	mod := int(mL.Int64())

	dL, sL, oL, okFL := rcMatchScaledFnCall(bl.Left, v, ctx.prob.DefByName)
	dR, sR, oR, okFR := rcMatchScaledFnCall(br.Left, v, ctx.prob.DefByName)
	if !okFL || !okFR || dL != dR || sL != sR || oL == oR {
		return nil, false
	}
	d := dL
	if !d.IsLinear || d.Order < 1 || d.Order > 3 {
		return nil, false
	}
	stride := sL
	loOff, hiOff := oL, oR
	if loOff > hiOff {
		loOff, hiOff = hiOff, loOff
	}
	P := hiOff - loOff
	if P < 1 || P > 64 {
		return nil, false
	}

	var ord1 *rcExtraLemma
	for i := range ctx.extraLemmas {
		if ctx.extraLemmas[i].Ord1Fn == d.Name {
			ord1 = &ctx.extraLemmas[i]
			break
		}
	}
	var monoP, monoQ int64
	needMono := false
	if ord1 == nil && d.RetType == rcTypeNat && d.HasNatSub {
		if d.Order != 2 || d.LinConst.Sign() != 0 || d.LinCoeffs[1].Sign() <= 0 || d.LinCoeffs[0].Sign() >= 0 {
			return nil, false
		}
		p, q, found := rcFindNatNonUnderflowGuard(d)
		if !found {
			return nil, false
		}
		monoP, monoQ = p, q
		needMono = true
	}

	effOrder := d.Order
	if ord1 != nil {
		effOrder = 1
	}
	t0, period, residues, okC := rcFindModCycle(d, ord1, effOrder, mod)
	if !okC || period < 1 || P%period != 0 || loOff+P+effOrder > 72 {
		return nil, false
	}
	// Verify exact agreement for all indices starting at loOff (including any preperiod).
	for idx := loOff; idx <= t0+P+2*period+effOrder; idx++ {
		if rcLookupCycleMod(idx+P, t0, period, residues) != rcLookupCycleMod(idx, t0, period, residues) {
			return nil, false
		}
	}

	var lines []string
	var monoHyp string
	if needMono {
		monoHyp = rcFreshName(ctx.prob.Used, "_rc_mono")
		mk := rcFreshName(ctx.prob.Used, "_rc_mk")
		mih := rcFreshName(ctx.prob.Used, "_rc_mih")
		mhs := rcFreshName(ctx.prob.Used, "_rc_mhs")
		lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %d * %s %s ≤ %d * %s (%s + 1) := by",
			monoHyp, mk, monoP, d.Name, mk, monoQ, d.Name, mk))
		lines = append(lines, fmt.Sprintf("  intro %s", mk))
		lines = append(lines, fmt.Sprintf("  induction %s with", mk))
		lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
		lines = append(lines, fmt.Sprintf("  | succ %s %s =>", mk, mih))
		rhs := rcSubstExpr(d.StepExpr, d.StepVar, rcVar{Name: mk})
		lines = append(lines, fmt.Sprintf("    have %s : %s (%s + 1 + 1) = %s := %s %s",
			mhs, d.Name, mk, rcFormatExprClean(rhs), ctx.stepHyps[d.Name], mk))
		lines = append(lines, "    omega")
	}

	// Precompute concrete mod values step-by-step up to loOff + P + effOrder - 1 (O(P) time).
	maxPre := loOff + P + effOrder - 1
	for i := d.Order; i <= maxPre; i++ {
		lines = append(lines, rcEmitConcreteModVal(ctx, d, ord1, monoHyp, i, mod, rcLookupCycleMod(i, t0, period, residues))...)
	}

	perName := rcFreshName(ctx.prob.Used, "_rc_sper")
	pk := rcFreshName(ctx.prob.Used, "_rc_pk")
	pih := rcFreshName(ctx.prob.Used, "_rc_pih")

	var perParts []string
	for j := 0; j < effOrder; j++ {
		idxL := rcVarPlus(pk, loOff+j+P)
		idxR := rcVarPlus(pk, loOff+j)
		perParts = append(perParts, fmt.Sprintf("%s (%s) %% %d = %s (%s) %% %d",
			d.Name, rcFormatExprClean(idxL), mod, d.Name, rcFormatExprClean(idxR), mod))
	}
	lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %s := by", perName, pk, strings.Join(perParts, " ∧ ")))
	lines = append(lines, fmt.Sprintf("  intro %s", pk))
	lines = append(lines, fmt.Sprintf("  induction %s with", pk))
	lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", pk, pih))

	// Link overlapping indices `pk + 1 + c = pk + (c + 1)`.
	for j := 1; j < effOrder; j++ {
		hlL := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_plL%d", j))
		hlR := rcFreshName(ctx.prob.Used, fmt.Sprintf("_rc_plR%d", j))
		aL1 := rcExprPlus(rcVarPlus(pk, 1), loOff+j-1+P)
		aL2 := rcVarPlus(pk, loOff+j+P)
		aR1 := rcExprPlus(rcVarPlus(pk, 1), loOff+j-1)
		aR2 := rcVarPlus(pk, loOff+j)
		lines = append(lines, fmt.Sprintf("    have %s : %s (%s) = %s (%s) := congrArg %s (by omega)",
			hlL, d.Name, rcFormatExprClean(aL1), d.Name, rcFormatExprClean(aL2), d.Name))
		lines = append(lines, fmt.Sprintf("    have %s : %s (%s) = %s (%s) := congrArg %s (by omega)",
			hlR, d.Name, rcFormatExprClean(aR1), d.Name, rcFormatExprClean(aR2), d.Name))
	}

	// Unfold both sides once at `pk + loOff + P` and `pk + loOff` with explicit index alignment.
	emitAlignedStep := func(hName string, baseOff int, tgtExpr rcExpr) {
		baseArg := rcVarPlus(pk, baseOff)
		canonRHS := rcReplaceStepFnArgs(d.StepExpr, d.Name, d.StepVar, func() []rcExpr {
			as := make([]rcExpr, d.Order)
			for j := 0; j < d.Order; j++ {
				as[j] = rcVarPlus(pk, baseOff+j)
			}
			return as
		}())
		rawRHS := rcSubstExpr(d.StepExpr, d.StepVar, baseArg)
		lines = append(lines, fmt.Sprintf("    have %s : %s (%s) = %s := by", hName, d.Name, rcFormatExprClean(tgtExpr), rcFormatExprClean(canonRHS)))
		lines = append(lines, fmt.Sprintf("      have _t := %s (%s)", ctx.stepHyps[d.Name], rcFormatExprClean(baseArg)))
		lines = append(lines, fmt.Sprintf("      have _el : %s (%s) = %s ((%s) + %d) := congrArg %s (by omega)",
			d.Name, rcFormatExprClean(tgtExpr), d.Name, rcFormatExprClean(baseArg), d.Order, d.Name))
		lines = append(lines, fmt.Sprintf("      have _er : %s = %s := by", rcFormatExprClean(rawRHS), rcFormatExprClean(canonRHS)))
		for j := 0; j < d.Order; j++ {
			rawJ := rcExprPlus(baseArg, j)
			canJ := rcVarPlus(pk, baseOff+j)
			if rcFormatExprClean(rawJ) != rcFormatExprClean(canJ) {
				lines = append(lines, fmt.Sprintf("        have _aj%d : %s (%s) = %s (%s) := congrArg %s (by omega)",
					j, d.Name, rcFormatExprClean(rawJ), d.Name, rcFormatExprClean(canJ), d.Name))
			}
		}
		lines = append(lines, "        omega")
		lines = append(lines, "      rw [_el, _t, _er]")
	}
	argsL := make([]rcExpr, d.Order+1)
	argsR := make([]rcExpr, d.Order+1)
	for j := 0; j < d.Order; j++ {
		argsL[j] = rcVarPlus(pk, loOff+j+P)
		argsR[j] = rcVarPlus(pk, loOff+j)
	}
	argsL[d.Order] = rcExprPlus(rcVarPlus(pk, 1), loOff+effOrder-1+P)
	argsR[d.Order] = rcExprPlus(rcVarPlus(pk, 1), loOff+effOrder-1)
	hsL := rcFreshName(ctx.prob.Used, "_rc_spL")
	hsR := rcFreshName(ctx.prob.Used, "_rc_spR")
	emitAlignedStep(hsL, loOff+P, argsL[d.Order])
	emitAlignedStep(hsR, loOff, argsR[d.Order])
	if monoHyp != "" {
		hmL := rcFreshName(ctx.prob.Used, "_rc_smL")
		hmR := rcFreshName(ctx.prob.Used, "_rc_smR")
		lines = append(lines, fmt.Sprintf("    have %s : %d * %s (%s) ≤ %d * %s (%s) := by have _t := %s (%s); have _e : %s = (%s) + 1 := by omega; rw [_e]; exact _t",
			hmL, monoP, d.Name, rcFormatExprClean(argsL[0]), monoQ, d.Name, rcFormatExprClean(argsL[1]), monoHyp, rcFormatExprClean(argsL[0]), rcFormatExprClean(argsL[1]), rcFormatExprClean(argsL[0])))
		lines = append(lines, fmt.Sprintf("    have %s : %d * %s (%s) ≤ %d * %s (%s) := by have _t := %s (%s); have _e : %s = (%s) + 1 := by omega; rw [_e]; exact _t",
			hmR, monoP, d.Name, rcFormatExprClean(argsR[0]), monoQ, d.Name, rcFormatExprClean(argsR[1]), monoHyp, rcFormatExprClean(argsR[0]), rcFormatExprClean(argsR[1]), rcFormatExprClean(argsR[0])))
	}
	lines = append(lines, "    omega")

	// Instantiate at `stride * v` and close goal (allowing either orientation).
	instArg := rcFormatExprClean(rcScaledVar(stride, v, 0))
	hv := rcFreshName(ctx.prob.Used, "_rc_spv")
	if effOrder == 1 {
		lines = append(lines, fmt.Sprintf("have %s := %s (%s)", hv, perName, instArg))
	} else {
		lines = append(lines, fmt.Sprintf("have %s := (%s (%s)).1", hv, perName, instArg))
	}
	if oL > oR {
		lines = append(lines, fmt.Sprintf("have _rc_sp1 : %s (%s) = %s (%s) := congrArg %s (by omega)",
			d.Name, rcFormatExprClean(bl.Left.(rcCall).Args[0]), d.Name, rcFormatExprClean(rcVarPlus(instArg, loOff+P)), d.Name))
		lines = append(lines, fmt.Sprintf("have _rc_sp2 : %s (%s) = %s (%s) := congrArg %s (by omega)",
			d.Name, rcFormatExprClean(br.Left.(rcCall).Args[0]), d.Name, rcFormatExprClean(rcVarPlus(instArg, loOff)), d.Name))
		lines = append(lines, fmt.Sprintf("rw [_rc_sp1, _rc_sp2]; exact %s", hv))
	} else {
		lines = append(lines, fmt.Sprintf("have _rc_sp1 : %s (%s) = %s (%s) := congrArg %s (by omega)",
			d.Name, rcFormatExprClean(bl.Left.(rcCall).Args[0]), d.Name, rcFormatExprClean(rcVarPlus(instArg, loOff)), d.Name))
		lines = append(lines, fmt.Sprintf("have _rc_sp2 : %s (%s) = %s (%s) := congrArg %s (by omega)",
			d.Name, rcFormatExprClean(br.Left.(rcCall).Args[0]), d.Name, rcFormatExprClean(rcVarPlus(instArg, loOff+P)), d.Name))
		lines = append(lines, fmt.Sprintf("rw [_rc_sp1, _rc_sp2]; exact %s.symm", hv))
	}
	return lines, true
}

// ============================================================================
// Engine R2-D — Order-2 Linear Nat-Subtraction Exponential Lower Bounds
// (`f (n + o) ≥ [c *] r ^ n` for `f(k+2) = c1 * f(k+1) - c0 * f(k)`)
// ============================================================================

func rcMatchConstMulPow(e rcExpr, v string) (coeff *big.Int, base *big.Int, ok bool) {
	if b, isB := e.(rcBin); isB && b.Op == "^" {
		if bv, okB := rcEvalConstInt(b.Left); okB && bv.Cmp(big.NewInt(2)) >= 0 {
			if ev, okV := b.Right.(rcVar); okV && ev.Name == v {
				return big.NewInt(1), bv, true
			}
		}
	}
	if b, isB := e.(rcBin); isB && b.Op == "*" {
		if cv, okC := rcEvalConstInt(b.Left); okC && cv.Sign() >= 1 {
			if c2, bv, okP := rcMatchConstMulPow(b.Right, v); okP && c2.Cmp(big.NewInt(1)) == 0 {
				return cv, bv, true
			}
		}
		if cv, okC := rcEvalConstInt(b.Right); okC && cv.Sign() >= 1 {
			if c2, bv, okP := rcMatchConstMulPow(b.Left, v); okP && c2.Cmp(big.NewInt(1)) == 0 {
				return cv, bv, true
			}
		}
	}
	return nil, nil, false
}

func rcSynthNatSubExpBound(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	cmp, ok := goal.(rcCmpProp)
	if !ok {
		return nil, false
	}
	var loE, hiE rcExpr
	switch cmp.Op {
	case "≤":
		loE, hiE = cmp.Left, cmp.Right
	case "≥":
		loE, hiE = cmp.Right, cmp.Left
	default:
		return nil, false
	}
	d, s, off, okF := rcMatchScaledFnCall(hiE, v, ctx.prob.DefByName)
	if !okF || s != 1 || d.RetType != rcTypeNat || !d.IsLinear || !d.HasNatSub || d.Order != 2 {
		return nil, false
	}
	if d.LinConst.Sign() != 0 || d.LinCoeffs[1].Sign() <= 0 || d.LinCoeffs[0].Sign() >= 0 {
		return nil, false
	}
	coeff, base, okP := rcMatchConstMulPow(loE, v)
	if !okP || !base.IsInt64() || !coeff.IsInt64() {
		return nil, false
	}
	c1 := d.LinCoeffs[1]
	c0 := new(big.Int).Neg(d.LinCoeffs[0])
	if !c1.IsInt64() || !c0.IsInt64() {
		return nil, false
	}
	rInt := base.Int64()
	cInt := coeff.Int64()
	c1Int := c1.Int64()
	c0Int := c0.Int64()

	// Precompute concrete values f(0..off+1).
	vals := ctx.prob.RecVals[d.Name]
	if len(vals) <= off+1 {
		return nil, false
	}
	fOff := vals[off]
	fOff1 := vals[off+1]
	if fOff.Cmp(coeff) < 0 {
		return nil, false
	}

	// Find integer growth ratio alpha in [rInt .. c1Int-1] such that:
	//   alpha * (c1 - alpha) >= c0  and  alpha * f(off) <= f(off+1).
	var alpha int64
	found := false
	for a := rInt; a < c1Int; a++ {
		if a*(c1Int-a) < c0Int {
			continue
		}
		if new(big.Int).Mul(big.NewInt(a), fOff).Cmp(fOff1) <= 0 {
			alpha = a
			found = true
			break
		}
	}
	if !found {
		return nil, false
	}

	var lines []string
	for i := d.Order; i <= off+1; i++ {
		lines = append(lines, rcEmitConcreteStepVal(ctx, d, i)...)
	}

	lemName := rcFreshName(ctx.prob.Used, "_rc_nseb")
	kVar := rcFreshName(ctx.prob.Used, "_rc_k")
	ihName := rcFreshName(ctx.prob.Used, "_rc_ih")

	powTerm := fmt.Sprintf("%d ^ %s", rInt, kVar)
	if cInt != 1 {
		powTerm = fmt.Sprintf("%d * %d ^ %s", cInt, rInt, kVar)
	}
	fk0 := rcFormatExprClean(rcVarPlus(kVar, off))
	fk1 := rcFormatExprClean(rcVarPlus(kVar, off+1))

	lines = append(lines, fmt.Sprintf("have %s : ∀ %s : Nat, %s ≤ %s (%s) ∧ %d * %s (%s) ≤ %s (%s) := by",
		lemName, kVar, powTerm, d.Name, fk0, alpha, d.Name, fk0, d.Name, fk1))
	lines = append(lines, fmt.Sprintf("  intro %s", kVar))
	lines = append(lines, fmt.Sprintf("  induction %s with", kVar))
	lines = append(lines, "  | zero => "+rcZeroSimp+"; omega")
	lines = append(lines, fmt.Sprintf("  | succ %s %s =>", kVar, ihName))

	fk1s := rcFormatExprClean(rcVarPlus(fmt.Sprintf("(%s + 1)", kVar), off))
	args := []rcExpr{rcVarPlus(kVar, off), rcVarPlus(kVar, off+1), rcVarPlus(fmt.Sprintf("(%s + 1)", kVar), off+1)}
	lines = append(lines, fmt.Sprintf("    have _rc_el : %s (%s) = %s (%s) := congrArg %s (by omega)", d.Name, fk1s, d.Name, fk1, d.Name))
	lines = append(lines, rcEmitStepWithCanonicalArgs("_rc_es", ctx.stepHyps[d.Name], d, args, "    ")...)
	lines = append(lines, fmt.Sprintf("    have _rc_pw : %d ^ (%s + 1) = %d ^ %s * %d := Nat.pow_succ %d %s", rInt, kVar, rInt, kVar, rInt, rInt, kVar))
	lines = append(lines, fmt.Sprintf("    have _rc_mul1 : %d * (%d ^ %s) ≤ %d * %s (%s) := Nat.mul_le_mul_left %d %s.1",
		rInt, rInt, kVar, rInt, d.Name, fk0, rInt, ihName))
	if cInt != 1 {
		lines = append(lines, fmt.Sprintf("    have _rc_cm : %d * (%d ^ %s * %d) ≤ %d * %s (%s) := by",
			cInt, rInt, kVar, rInt, rInt, d.Name, fk0))
		lines = append(lines, fmt.Sprintf("      have := Nat.mul_le_mul_left %d %s.1; omega", rInt, ihName))
	}
	lines = append(lines, fmt.Sprintf("    have _rc_ra : %d * %s (%s) ≤ %d * %s (%s) := Nat.mul_le_mul_right _ (show %d ≤ %d by decide)",
		rInt, d.Name, fk0, alpha, d.Name, fk0, rInt, alpha))
	lines = append(lines, fmt.Sprintf("    have _rc_cm1 : %d * %s (%s) ≤ %d * (%d * %s (%s)) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (show %d ≤ %d by decide)",
		c0Int, d.Name, fk0, c1Int-alpha, alpha, d.Name, fk0, c0Int, (c1Int-alpha)*alpha))
	lines = append(lines, fmt.Sprintf("    have _rc_cm2 : %d * (%d * %s (%s)) ≤ %d * %s (%s) := Nat.mul_le_mul_left _ %s.2",
		c1Int-alpha, alpha, d.Name, fk0, c1Int-alpha, d.Name, fk1, ihName))
	lines = append(lines, "    refine ⟨?_, ?_⟩")
	lines = append(lines, "    · rw [_rc_el, _rc_pw]; omega")
	lines = append(lines, fmt.Sprintf("    · rw [_rc_el, _rc_es]; omega"))
	lines = append(lines, fmt.Sprintf("exact (%s %s).1", lemName, v))
	return lines, true
}

// ============================================================================
// Engine R2-F — Nonlinear 1st-Order Nat Recurrences (`f(k+1) = P(f k)`)
// Supports lower bounds `f n ≥ B` and consecutive coprimality `gcd(f(n+1), f n) = 1`
// (e.g., Sylvester `s(n+1) = s n * s n - s n + 1`, Fermat `f(n+1) = (f n - 1)^2 + 1`).
// ============================================================================

type rcUniPoly struct {
	coeffs []*big.Int // coeffs[d] = coeff of x^d
}

func rcStepExprToUniPoly(e rcExpr, fn, svar string, xMin int64) (rcUniPoly, bool) {
	add := func(a, b rcUniPoly) rcUniPoly {
		n := len(a.coeffs)
		if len(b.coeffs) > n {
			n = len(b.coeffs)
		}
		out := make([]*big.Int, n)
		for i := 0; i < n; i++ {
			s := big.NewInt(0)
			if i < len(a.coeffs) {
				s.Add(s, a.coeffs[i])
			}
			if i < len(b.coeffs) {
				s.Add(s, b.coeffs[i])
			}
			out[i] = s
		}
		return rcUniPoly{coeffs: out}
	}
	sub := func(a, b rcUniPoly) rcUniPoly {
		neg := make([]*big.Int, len(b.coeffs))
		for i, c := range b.coeffs {
			neg[i] = new(big.Int).Neg(c)
		}
		return add(a, rcUniPoly{coeffs: neg})
	}
	mul := func(a, b rcUniPoly) rcUniPoly {
		if len(a.coeffs) == 0 || len(b.coeffs) == 0 {
			return rcUniPoly{}
		}
		out := make([]*big.Int, len(a.coeffs)+len(b.coeffs)-1)
		for i := range out {
			out[i] = big.NewInt(0)
		}
		for i, ca := range a.coeffs {
			for j, cb := range b.coeffs {
				out[i+j].Add(out[i+j], new(big.Int).Mul(ca, cb))
			}
		}
		return rcUniPoly{coeffs: out}
	}
	shiftNonneg := func(p rcUniPoly, shift int64) bool {
		// Expand p(shift + t) and verify every coefficient is >= 0.
		if len(p.coeffs) == 0 {
			return true
		}
		deg := len(p.coeffs) - 1
		acc := make([]*big.Int, deg+1)
		for i := range acc {
			acc[i] = big.NewInt(0)
		}
		base := rcUniPoly{coeffs: []*big.Int{big.NewInt(shift), big.NewInt(1)}}
		pw := rcUniPoly{coeffs: []*big.Int{big.NewInt(1)}}
		for d := 0; d <= deg; d++ {
			c := p.coeffs[d]
			for j, pc := range pw.coeffs {
				acc[j].Add(acc[j], new(big.Int).Mul(c, pc))
			}
			pw = mul(pw, base)
		}
		for _, v := range acc {
			if v.Sign() < 0 {
				return false
			}
		}
		return true
	}

	var conv func(ex rcExpr) (rcUniPoly, bool)
	conv = func(ex rcExpr) (rcUniPoly, bool) {
		switch node := ex.(type) {
		case rcIntLit:
			return rcUniPoly{coeffs: []*big.Int{new(big.Int).Set(node.Val)}}, true
		case rcCall:
			if node.Fn == fn && len(node.Args) == 1 {
				if vr, okV := node.Args[0].(rcVar); okV && vr.Name == svar {
					return rcUniPoly{coeffs: []*big.Int{big.NewInt(0), big.NewInt(1)}}, true
				}
			}
			return rcUniPoly{}, false
		case rcBin:
			switch node.Op {
			case "+":
				l, okL := conv(node.Left)
				r, okR := conv(node.Right)
				if !okL || !okR {
					return rcUniPoly{}, false
				}
				return add(l, r), true
			case "-":
				l, okL := conv(node.Left)
				r, okR := conv(node.Right)
				if !okL || !okR {
					return rcUniPoly{}, false
				}
				diff := sub(l, r)
				// Ensure Nat subtraction never underflows for x >= xMin.
				if !shiftNonneg(diff, xMin) {
					return rcUniPoly{}, false
				}
				return diff, true
			case "*":
				l, okL := conv(node.Left)
				r, okR := conv(node.Right)
				if !okL || !okR {
					return rcUniPoly{}, false
				}
				return mul(l, r), true
			case "^":
				ev, okE := rcEvalConstInt(node.Right)
				if !okE || !ev.IsInt64() || ev.Int64() < 0 || ev.Int64() > 6 {
					return rcUniPoly{}, false
				}
				b, okB := conv(node.Left)
				if !okB {
					return rcUniPoly{}, false
				}
				res := rcUniPoly{coeffs: []*big.Int{big.NewInt(1)}}
				for i := int64(0); i < ev.Int64(); i++ {
					res = mul(res, b)
				}
				return res, true
			}
		}
		return rcUniPoly{}, false
	}
	return conv(e)
}

func rcUniPolyShift(p rcUniPoly, shift int64) []*big.Int {
	if len(p.coeffs) == 0 {
		return nil
	}
	deg := len(p.coeffs) - 1
	acc := make([]*big.Int, deg+1)
	for i := range acc {
		acc[i] = big.NewInt(0)
	}
	mul := func(a, b []*big.Int) []*big.Int {
		out := make([]*big.Int, len(a)+len(b)-1)
		for i := range out {
			out[i] = big.NewInt(0)
		}
		for i, ca := range a {
			for j, cb := range b {
				out[i+j].Add(out[i+j], new(big.Int).Mul(ca, cb))
			}
		}
		return out
	}
	base := []*big.Int{big.NewInt(shift), big.NewInt(1)}
	pw := []*big.Int{big.NewInt(1)}
	for d := 0; d <= deg; d++ {
		for j, pc := range pw {
			acc[j].Add(acc[j], new(big.Int).Mul(p.coeffs[d], pc))
		}
		pw = mul(pw, base)
	}
	return acc
}

func rcFormatUniPolyNat(coeffs []*big.Int, v string) string {
	var parts []string
	for d := len(coeffs) - 1; d >= 0; d-- {
		c := coeffs[d]
		if c == nil || c.Sign() <= 0 {
			continue
		}
		switch {
		case d == 0:
			parts = append(parts, c.String())
		case d == 1 && c.Cmp(big.NewInt(1)) == 0:
			parts = append(parts, v)
		case d == 1:
			parts = append(parts, fmt.Sprintf("%s * %s", c.String(), v))
		case c.Cmp(big.NewInt(1)) == 0:
			parts = append(parts, fmt.Sprintf("%s ^ %d", v, d))
		default:
			parts = append(parts, fmt.Sprintf("%s * %s ^ %d", c.String(), v, d))
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " + ")
}

func rcFormatUniPolyInt(coeffs []*big.Int, v string) string {
	var parts []string
	for d := len(coeffs) - 1; d >= 0; d-- {
		c := coeffs[d]
		if c == nil || c.Sign() == 0 {
			continue
		}
		cs := c.String()
		if c.Sign() < 0 {
			cs = "(" + cs + ")"
		}
		switch d {
		case 0:
			parts = append(parts, cs)
		case 1:
			parts = append(parts, fmt.Sprintf("%s * %s", cs, v))
		default:
			parts = append(parts, fmt.Sprintf("%s * %s ^ %d", cs, v, d))
		}
	}
	if len(parts) == 0 {
		return "0"
	}
	return strings.Join(parts, " + ")
}

func rcEmitNatStepNoUnderflowLines(d *rcRecDef, xVar string, p rcUniPoly, xMin int64, indent string) ([]string, bool) {
	// Emit proof of `((stepExpr[f k := xVar]) : Int) = pInt(xVar)` given `hx : xMin ≤ xVar`.
	// First check every subexpression subtraction is nonneg for x >= xMin (already guaranteed by rcStepExprToUniPoly!).
	var lines []string
	var walkSub func(ex rcExpr) (string, bool)
	idx := 0
	walkSub = func(ex rcExpr) (string, bool) {
		switch node := ex.(type) {
		case rcIntLit:
			return node.Val.String(), true
		case rcCall:
			if node.Fn == d.Name && len(node.Args) == 1 {
				return xVar, true
			}
			return "", false
		case rcBin:
			ls, okL := walkSub(node.Left)
			rs, okR := walkSub(node.Right)
			if !okL || !okR {
				return "", false
			}
			if node.Op == "-" {
				lp, okLP := rcStepExprToUniPoly(node.Left, d.Name, d.StepVar, xMin)
				rp, okRP := rcStepExprToUniPoly(node.Right, d.Name, d.StepVar, xMin)
				if !okLP || !okRP {
					return "", false
				}
				// diff(xMin + t) has all nonneg coeffs!
				diff := make([]*big.Int, max(len(lp.coeffs), len(rp.coeffs)))
				for i := range diff {
					s := big.NewInt(0)
					if i < len(lp.coeffs) {
						s.Add(s, lp.coeffs[i])
					}
					if i < len(rp.coeffs) {
						s.Sub(s, rp.coeffs[i])
					}
					diff[i] = s
				}
				sh := rcUniPolyShift(rcUniPoly{coeffs: diff}, xMin)
				for _, v := range sh {
					if v.Sign() < 0 {
						return "", false
					}
				}
				hnm := fmt.Sprintf("_rc_ns%d", idx)
				idx++
				shStr := rcFormatUniPolyNat(sh, "_rc_t")
				lines = append(lines, fmt.Sprintf("%shave %s : %s ≤ %s := by", indent, hnm, rs, ls))
				lines = append(lines, fmt.Sprintf("%s  have _hnn : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _", indent, shStr))
				lines = append(lines, fmt.Sprintf("%s  have _hid : ((%s : Nat) : Int) - ((%s : Nat) : Int) = ((%s : Nat) : Int) := by grind", indent, ls, rs, shStr))
				lines = append(lines, fmt.Sprintf("%s  omega", indent))
			}
			return fmt.Sprintf("(%s %s %s)", ls, node.Op, rs), true
		}
		return "", false
	}
	if _, ok := walkSub(d.StepExpr); !ok {
		return nil, false
	}
	return lines, true
}

func rcSynthNonlinearOrder1(ctx *rcCtx, v string, goal rcProp) ([]string, bool) {
	// Helper to prove `∀ k : Nat, B ≤ d.Name (k + off)` for a nonlinear polynomial order-1 Nat recurrence.
	emitLowerBound := func(d *rcRecDef, off int, B int64) ([]string, bool) {
		p, okP := rcStepExprToUniPoly(d.StepExpr, d.Name, d.StepVar, B)
		if !okP {
			return nil, false
		}
		// Check f(off) >= B.
		vals := ctx.prob.RecVals[d.Name]
		if len(vals) <= off || vals[off].Cmp(big.NewInt(B)) < 0 {
			return nil, false
		}
		// Check p(B + t) - B has all nonneg coefficients!
		sh := rcUniPolyShift(p, B)
		if len(sh) == 0 {
			sh = []*big.Int{big.NewInt(0)}
		}
		sh[0] = new(big.Int).Sub(sh[0], big.NewInt(B))
		for _, c := range sh {
			if c.Sign() < 0 {
				return nil, false
			}
		}
		shStr := rcFormatUniPolyNat(sh, "_rc_t")
		pIntStr := rcFormatUniPolyInt(p.coeffs, fmt.Sprintf("(%s (%s) : Int)", d.Name, rcFormatExprClean(rcVarPlus("_rc_k", off))))
		stepSubLines, okSub := rcEmitNatStepNoUnderflowLines(d, fmt.Sprintf("(%s (%s))", d.Name, rcFormatExprClean(rcVarPlus("_rc_k", off))), p, B, "    ")
		if !okSub {
			return nil, false
		}
		var out []string
		for i := 1; i <= off; i++ {
			out = append(out, rcEmitConcreteStepVal(ctx, d, i)...)
		}
		out = append(out,
			"induction "+v+" with",
			"| zero => "+rcZeroSimp+"; omega",
			"| succ _rc_k _rc_ih =>",
		)
		fk0 := rcFormatExprClean(rcVarPlus("_rc_k", off))
		fk1 := rcFormatExprClean(rcVarPlus("(_rc_k + 1)", off))
		rhs := rcSubstExpr(d.StepExpr, d.StepVar, rcVarPlus("_rc_k", off))
		out = append(out,
			fmt.Sprintf("  have _rc_el : %s (%s) = %s (%s + 1) := congrArg %s (by omega)", d.Name, fk1, d.Name, fk0, d.Name),
			fmt.Sprintf("  have _rc_st : %s (%s + 1) = %s := %s (%s)", d.Name, fk0, rcFormatExprClean(rhs), ctx.stepHyps[d.Name], fk0),
			"  obtain ⟨_rc_t, _rc_ht⟩ := Nat.exists_eq_add_of_le _rc_ih",
			fmt.Sprintf("  have _rc_hti : (%s (%s) : Int) = %d + (_rc_t : Int) := congrArg Int.ofNat _rc_ht", d.Name, fk0, B),
		)
		for _, sl := range stepSubLines {
			out = append(out, sl[2:])
		}
		out = append(out,
			fmt.Sprintf("  have _rc_peq : ((%s : Nat) : Int) = %s := by grind", rcFormatExprClean(rhs), pIntStr),
			fmt.Sprintf("  have _rc_hnn : (0 : Int) ≤ ((%s : Nat) : Int) := Int.natCast_nonneg _", shStr),
			fmt.Sprintf("  have _rc_hid : %s - %d = ((%s : Nat) : Int) := by grind", pIntStr, B, shStr),
			"  rw [_rc_el, _rc_st]; omega",
		)
		return out, true
	}

	// Case 1: Lower bound `f (v + off) ≥ B` (or `B ≤ f (v + off)` or `f (v + off) > B - 1`).
	if cmp, ok := goal.(rcCmpProp); ok && (cmp.Op == "≥" || cmp.Op == "≤" || cmp.Op == ">" || cmp.Op == "<") {
		var fnE, bE rcExpr
		var strict bool
		switch cmp.Op {
		case "≥":
			fnE, bE = cmp.Left, cmp.Right
		case "≤":
			fnE, bE = cmp.Right, cmp.Left
		case ">":
			fnE, bE, strict = cmp.Left, cmp.Right, true
		case "<":
			fnE, bE, strict = cmp.Right, cmp.Left, true
		}
		d, s, off, okF := rcMatchScaledFnCall(fnE, v, ctx.prob.DefByName)
		bv, okB := rcEvalConstInt(bE)
		if okF && okB && s == 1 && d.Order == 1 && !d.IsLinear && d.RetType == rcTypeNat && bv.IsInt64() {
			B := bv.Int64()
			if strict {
				B++
			}
			if B >= 0 {
				return emitLowerBound(d, off, B)
			}
		}
	}

	// Case 2: Consecutive coprimality `Nat.gcd (f (v + off + 1)) (f (v + off)) = 1`.
	if cmp, ok := goal.(rcCmpProp); ok && cmp.Op == "=" {
		var gcdCall rcCall
		var okG bool
		if c, isC := cmp.Left.(rcCall); isC && c.Fn == "Nat.gcd" && len(c.Args) == 2 {
			if lit, isL := rcEvalConstInt(cmp.Right); isL && lit.Cmp(big.NewInt(1)) == 0 {
				gcdCall, okG = c, true
			}
		} else if c, isC := cmp.Right.(rcCall); isC && c.Fn == "Nat.gcd" && len(c.Args) == 2 {
			if lit, isL := rcEvalConstInt(cmp.Left); isL && lit.Cmp(big.NewInt(1)) == 0 {
				gcdCall, okG = c, true
			}
		}
		if !okG {
			return nil, false
		}
		d0, s0, o0, ok0 := rcMatchScaledFnCall(gcdCall.Args[0], v, ctx.prob.DefByName)
		d1, s1, o1, ok1 := rcMatchScaledFnCall(gcdCall.Args[1], v, ctx.prob.DefByName)
		if !ok0 || !ok1 || d0 != d1 || s0 != 1 || s1 != 1 {
			return nil, false
		}
		d := d0
		if d.Order != 1 || d.IsLinear || d.RetType != rcTypeNat {
			return nil, false
		}
		hiFirst := false
		off := 0
		if o0 == o1+1 {
			hiFirst, off = true, o1
		} else if o1 == o0+1 {
			hiFirst, off = false, o0
		} else {
			return nil, false
		}
		// Require f(k) >= 1 (proved automatically) and P(0) == 1 so P(x) = x * Q(x) + 1.
		p, okP := rcStepExprToUniPoly(d.StepExpr, d.Name, d.StepVar, 1)
		if !okP || len(p.coeffs) < 2 || p.coeffs[0].Cmp(big.NewInt(1)) != 0 {
			return nil, false
		}
		lbLines, okLB := emitLowerBound(d, off, 1)
		if !okLB {
			return nil, false
		}
		qCoeffs := p.coeffs[1:]
		// Shift Q(1 + t) must be all nonneg so qNat has no Nat subtraction!
		qSh := rcUniPolyShift(rcUniPoly{coeffs: qCoeffs}, 1)
		for _, c := range qSh {
			if c.Sign() < 0 {
				return nil, false
			}
		}
		qNatStr := rcFormatUniPolyNat(qSh, "_rc_t")
		pIntStr := rcFormatUniPolyInt(p.coeffs, fmt.Sprintf("(%s (%s) : Int)", d.Name, rcFormatExprClean(rcVarPlus(v, off))))
		fk0 := rcFormatExprClean(rcVarPlus(v, off))
		fk1 := rcFormatExprClean(rcVarPlus(v, off+1))
		rhs := rcSubstExpr(d.StepExpr, d.StepVar, rcVarPlus(v, off))
		stepSubLines, okSub := rcEmitNatStepNoUnderflowLines(d, fmt.Sprintf("(%s (%s))", d.Name, fk0), p, 1, "  ")
		if !okSub {
			return nil, false
		}

		// Wrap lower bound at `v` inside a `have`.
		var out []string
		out = append(out, fmt.Sprintf("have _rc_ge1 : 1 ≤ %s (%s) := by", d.Name, fk0))
		for _, l := range lbLines {
			out = append(out, "  "+l)
		}
		out = append(out,
			"obtain ⟨_rc_t, _rc_ht⟩ := Nat.exists_eq_add_of_le _rc_ge1",
			fmt.Sprintf("have _rc_hti : (%s (%s) : Int) = 1 + (_rc_t : Int) := congrArg Int.ofNat _rc_ht", d.Name, fk0),
			fmt.Sprintf("have _rc_st : %s (%s) = %s := %s (%s)", d.Name, fk1, rcFormatExprClean(rhs), ctx.stepHyps[d.Name], fk0),
		)
		for _, sl := range stepSubLines {
			out = append(out, sl[2:])
		}
		out = append(out,
			fmt.Sprintf("have _rc_peq : ((%s : Nat) : Int) = %s := by grind", rcFormatExprClean(rhs), pIntStr),
			fmt.Sprintf("have _rc_fac : %s (%s) = %s (%s) * (%s) + 1 := by", d.Name, fk1, d.Name, fk0, qNatStr),
			"  rw [_rc_st]; apply Int.ofNat.inj; grind",
			"have _rc_g1 : ∀ _x _q : Nat, Nat.gcd (_x * _q + 1) _x = 1 := by",
			"  intro _x _q",
			"  have _h1 := Nat.gcd_dvd_left (_x * _q + 1) _x",
			"  have _h2 := Nat.gcd_dvd_right (_x * _q + 1) _x",
			"  have _h3 : Nat.gcd (_x * _q + 1) _x ∣ _x * _q := Nat.dvd_trans _h2 (Nat.dvd_mul_right _x _q)",
			"  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right _h3).mp _h1)",
		)
		_, leftIsCall := cmp.Left.(rcCall)
		if !leftIsCall {
			out = append(out, "symm")
		}
		if hiFirst {
			out = append(out, fmt.Sprintf("rw [_rc_fac]; exact _rc_g1 (%s (%s)) (%s)", d.Name, fk0, qNatStr))
		} else {
			out = append(out, fmt.Sprintf("rw [_rc_fac, Nat.gcd_comm]; exact _rc_g1 (%s (%s)) (%s)", d.Name, fk0, qNatStr))
		}
		return out, true
	}
	return nil, false
}

// ============================================================================
// Engine R4 — Parametric Order-2 Pair Invariant (`let rec f, g : Int → Nat → Int`)
// (e.g., Chebyshev `(T_n(x), U_n(x))`, parametric Pell / Lucas pairs)
// ============================================================================

type rcParamRecDef struct {
	name      string
	paramName string
	stepVar   string
	base0     rcUniPoly // over x in Z[x]
	base1     rcUniPoly
	base0Expr string
	base1Expr string
	coeffA    rcUniPoly // f(x, n+2) = A(x)*f(x, n+1) + B(x)*f(x, n)
	coeffB    rcUniPoly
	stepExpr  string
	arm0Pat   string
	arm1Pat   string
}

func rcLexParamExprToUni(src string, paramName string) (rcUniPoly, bool) {
	toks, ok := rcLex(src)
	if !ok {
		return rcUniPoly{}, false
	}
	p := &rcParser{toks: toks, fnNames: map[string]rcValType{}, used: map[string]bool{paramName: true}}
	e, ok := p.parseExpr()
	if !ok || p.peek().kind != rcTokEOF {
		return rcUniPoly{}, false
	}
	return rcExprToUniPolyInt(e, paramName)
}

func rcExprToUniPolyInt(e rcExpr, vName string) (rcUniPoly, bool) {
	add := func(a, b rcUniPoly) rcUniPoly {
		n := max(len(a.coeffs), len(b.coeffs))
		out := make([]*big.Int, n)
		for i := 0; i < n; i++ {
			s := big.NewInt(0)
			if i < len(a.coeffs) {
				s.Add(s, a.coeffs[i])
			}
			if i < len(b.coeffs) {
				s.Add(s, b.coeffs[i])
			}
			out[i] = s
		}
		return rcUniPoly{coeffs: out}
	}
	sub := func(a, b rcUniPoly) rcUniPoly {
		neg := make([]*big.Int, len(b.coeffs))
		for i, c := range b.coeffs {
			neg[i] = new(big.Int).Neg(c)
		}
		return add(a, rcUniPoly{coeffs: neg})
	}
	mul := func(a, b rcUniPoly) rcUniPoly {
		if len(a.coeffs) == 0 || len(b.coeffs) == 0 {
			return rcUniPoly{}
		}
		out := make([]*big.Int, len(a.coeffs)+len(b.coeffs)-1)
		for i := range out {
			out[i] = big.NewInt(0)
		}
		for i, ca := range a.coeffs {
			for j, cb := range b.coeffs {
				out[i+j].Add(out[i+j], new(big.Int).Mul(ca, cb))
			}
		}
		return rcUniPoly{coeffs: out}
	}
	var conv func(ex rcExpr) (rcUniPoly, bool)
	conv = func(ex rcExpr) (rcUniPoly, bool) {
		switch node := ex.(type) {
		case rcIntLit:
			return rcUniPoly{coeffs: []*big.Int{new(big.Int).Set(node.Val)}}, true
		case rcVar:
			if node.Name == vName {
				return rcUniPoly{coeffs: []*big.Int{big.NewInt(0), big.NewInt(1)}}, true
			}
			return rcUniPoly{}, false
		case rcNeg:
			s, ok := conv(node.Sub)
			if !ok {
				return rcUniPoly{}, false
			}
			neg := make([]*big.Int, len(s.coeffs))
			for i, c := range s.coeffs {
				neg[i] = new(big.Int).Neg(c)
			}
			return rcUniPoly{coeffs: neg}, true
		case rcBin:
			switch node.Op {
			case "+":
				l, okL := conv(node.Left)
				r, okR := conv(node.Right)
				if !okL || !okR {
					return rcUniPoly{}, false
				}
				return add(l, r), true
			case "-":
				l, okL := conv(node.Left)
				r, okR := conv(node.Right)
				if !okL || !okR {
					return rcUniPoly{}, false
				}
				return sub(l, r), true
			case "*":
				l, okL := conv(node.Left)
				r, okR := conv(node.Right)
				if !okL || !okR {
					return rcUniPoly{}, false
				}
				return mul(l, r), true
			case "^":
				ev, okE := rcEvalConstInt(node.Right)
				if !okE || !ev.IsInt64() || ev.Int64() < 0 || ev.Int64() > 6 {
					return rcUniPoly{}, false
				}
				b, okB := conv(node.Left)
				if !okB {
					return rcUniPoly{}, false
				}
				res := rcUniPoly{coeffs: []*big.Int{big.NewInt(1)}}
				for i := int64(0); i < ev.Int64(); i++ {
					res = mul(res, b)
				}
				return res, true
			}
		}
		return rcUniPoly{}, false
	}
	return conv(e)
}

func rcUniPolyTrim(p rcUniPoly) rcUniPoly {
	n := len(p.coeffs)
	for n > 0 && (p.coeffs[n-1] == nil || p.coeffs[n-1].Sign() == 0) {
		n--
	}
	return rcUniPoly{coeffs: p.coeffs[:n]}
}

func rcUniPolyEq(a, b rcUniPoly) bool {
	ta, tb := rcUniPolyTrim(a), rcUniPolyTrim(b)
	if len(ta.coeffs) != len(tb.coeffs) {
		return false
	}
	for i := range ta.coeffs {
		if ta.coeffs[i].Cmp(tb.coeffs[i]) != 0 {
			return false
		}
	}
	return true
}

func rcUniPolyAdd(a, b rcUniPoly) rcUniPoly {
	n := max(len(a.coeffs), len(b.coeffs))
	out := make([]*big.Int, n)
	for i := 0; i < n; i++ {
		s := big.NewInt(0)
		if i < len(a.coeffs) && a.coeffs[i] != nil {
			s.Add(s, a.coeffs[i])
		}
		if i < len(b.coeffs) && b.coeffs[i] != nil {
			s.Add(s, b.coeffs[i])
		}
		out[i] = s
	}
	return rcUniPolyTrim(rcUniPoly{coeffs: out})
}

func rcUniPolySub(a, b rcUniPoly) rcUniPoly {
	neg := make([]*big.Int, len(b.coeffs))
	for i, c := range b.coeffs {
		if c != nil {
			neg[i] = new(big.Int).Neg(c)
		} else {
			neg[i] = big.NewInt(0)
		}
	}
	return rcUniPolyAdd(a, rcUniPoly{coeffs: neg})
}

func rcUniPolyMul(a, b rcUniPoly) rcUniPoly {
	ta, tb := rcUniPolyTrim(a), rcUniPolyTrim(b)
	if len(ta.coeffs) == 0 || len(tb.coeffs) == 0 {
		return rcUniPoly{}
	}
	out := make([]*big.Int, len(ta.coeffs)+len(tb.coeffs)-1)
	for i := range out {
		out[i] = big.NewInt(0)
	}
	for i, ca := range ta.coeffs {
		for j, cb := range tb.coeffs {
			out[i+j].Add(out[i+j], new(big.Int).Mul(ca, cb))
		}
	}
	return rcUniPolyTrim(rcUniPoly{coeffs: out})
}

func rcUniPolyDivExact(num, den rcUniPoly) (rcUniPoly, bool) {
	tn, td := rcUniPolyTrim(num), rcUniPolyTrim(den)
	if len(td.coeffs) == 0 {
		return rcUniPoly{}, false
	}
	if len(tn.coeffs) == 0 {
		return rcUniPoly{}, true
	}
	if len(tn.coeffs) < len(td.coeffs) {
		return rcUniPoly{}, false
	}
	rem := make([]*big.Int, len(tn.coeffs))
	for i, c := range tn.coeffs {
		rem[i] = new(big.Int).Set(c)
	}
	q := make([]*big.Int, len(tn.coeffs)-len(td.coeffs)+1)
	lead := td.coeffs[len(td.coeffs)-1]
	for i := len(q) - 1; i >= 0; i-- {
		top := rem[i+len(td.coeffs)-1]
		quo, r := new(big.Int).QuoRem(top, lead, new(big.Int))
		if r.Sign() != 0 {
			return rcUniPoly{}, false
		}
		q[i] = quo
		for j := 0; j < len(td.coeffs); j++ {
			rem[i+j].Sub(rem[i+j], new(big.Int).Mul(quo, td.coeffs[j]))
		}
	}
	for _, r := range rem {
		if r.Sign() != 0 {
			return rcUniPoly{}, false
		}
	}
	return rcUniPolyTrim(rcUniPoly{coeffs: q}), true
}

func rcUniPolyToRatPoly(p rcUniPoly, vars []string, xIdx int) *ratPoly {
	out := newRatPoly(vars)
	for d, c := range p.coeffs {
		if c == nil || c.Sign() == 0 {
			continue
		}
		exps := make([]int, len(vars))
		exps[xIdx] = d
		out.addExp(exps, new(big.Rat).SetInt(c))
	}
	return out
}

func rcSynthParametricPairInvariant(stmt string) (string, bool) {
	if !strings.Contains(stmt, "let rec") || (!strings.Contains(stmt, "Int → Nat → Int") && !strings.Contains(stmt, "Int -> Nat -> Int")) {
		return "", false
	}
	// Split on ';' or newlines preserving structure of two `let rec` definitions + trailing `∀` goal.
	flat := strings.ReplaceAll(stmt, "\r\n", "\n")
	flat = strings.ReplaceAll(flat, "\n", " ")
	idx1 := strings.Index(flat, "let rec ")
	if idx1 < 0 {
		return "", false
	}
	idx2 := strings.Index(flat[idx1+8:], "let rec ")
	if idx2 < 0 {
		return "", false
	}
	idx2 += idx1 + 8
	idxGoal := strings.Index(flat[idx2:], "∀")
	if idxGoal < 0 {
		idxGoal = strings.Index(flat[idx2:], "forall ")
	}
	if idxGoal < 0 {
		return "", false
	}
	idxGoal += idx2

	parseParamDef := func(chunk string) (rcParamRecDef, bool) {
		chunk = strings.TrimSpace(strings.TrimSuffix(strings.TrimSpace(chunk), ";"))
		rest := strings.TrimPrefix(chunk, "let rec ")
		colonIdx := strings.Index(rest, ":")
		if colonIdx < 0 {
			return rcParamRecDef{}, false
		}
		fnName := strings.TrimSpace(rest[:colonIdx])
		afterColon := strings.TrimSpace(rest[colonIdx+1:])
		if strings.HasPrefix(afterColon, "Int → Nat → Int") {
			afterColon = strings.TrimPrefix(afterColon, "Int → Nat → Int")
		} else if strings.HasPrefix(afterColon, "Int -> Nat -> Int") {
			afterColon = strings.TrimPrefix(afterColon, "Int -> Nat -> Int")
		} else {
			return rcParamRecDef{}, false
		}
		arms := strings.Split(afterColon, "|")
		var def rcParamRecDef
		def.name = fnName
		got0, got1, got2 := false, false, false
		for _, arm := range arms {
			arm = strings.TrimSpace(arm)
			if arm == "" {
				continue
			}
			arrowIdx := strings.Index(arm, "=>")
			if arrowIdx < 0 {
				return rcParamRecDef{}, false
			}
			pat := strings.TrimSpace(arm[:arrowIdx])
			rhs := strings.TrimSpace(arm[arrowIdx+2:])
			commaIdx := strings.Index(pat, ",")
			if commaIdx < 0 {
				return rcParamRecDef{}, false
			}
			pVar := strings.TrimSpace(pat[:commaIdx])
			nPat := strings.TrimSpace(pat[commaIdx+1:])
			switch {
			case nPat == "0":
				if pVar != "_" {
					if def.paramName == "" {
						def.paramName = pVar
					} else if def.paramName != pVar {
						return rcParamRecDef{}, false
					}
				}
				pn := pVar
				if pn == "_" {
					pn = "_x_unused"
				}
				u, ok := rcLexParamExprToUni(rhs, pn)
				if !ok {
					return rcParamRecDef{}, false
				}
				def.base0, def.base0Expr, def.arm0Pat, got0 = u, rhs, pVar, true
			case nPat == "1":
				if pVar != "_" {
					if def.paramName == "" {
						def.paramName = pVar
					} else if def.paramName != pVar {
						return rcParamRecDef{}, false
					}
				}
				pn := pVar
				if pn == "_" {
					pn = "_x_unused"
				}
				u, ok := rcLexParamExprToUni(rhs, pn)
				if !ok {
					return rcParamRecDef{}, false
				}
				def.base1, def.base1Expr, def.arm1Pat, got1 = u, rhs, pVar, true
			case strings.Contains(nPat, "+") && strings.HasSuffix(nPat, "2"):
				if pVar == "_" {
					return rcParamRecDef{}, false
				}
				if def.paramName == "" {
					def.paramName = pVar
				} else if def.paramName != pVar {
					return rcParamRecDef{}, false
				}
				sv := strings.TrimSpace(strings.TrimSuffix(strings.TrimSpace(nPat[:strings.LastIndex(nPat, "+")]), "+"))
				def.stepVar, def.stepExpr, got2 = sv, rhs, true
			default:
				return rcParamRecDef{}, false
			}
		}
		if !got0 || !got1 || !got2 {
			return rcParamRecDef{}, false
		}
		// Parse stepExpr into coeffA(x) * f(x, n+1) + coeffB(x) * f(x, n).
		toks, ok := rcLex(def.stepExpr)
		if !ok {
			return rcParamRecDef{}, false
		}
		p := &rcParser{toks: toks, fnNames: map[string]rcValType{fnName: rcTypeInt}, fnArity: map[string]int{fnName: 2}, used: map[string]bool{def.paramName: true, def.stepVar: true}}
		se, ok := p.parseExpr()
		if !ok || p.peek().kind != rcTokEOF {
			return rcParamRecDef{}, false
		}
		// Walk linear combination of f(x, n+1) and f(x, n) with polynomial coeffs in x.
		cA := rcUniPoly{}
		cB := rcUniPoly{}
		var extractLin func(ex rcExpr, sign int) bool
		extractLin = func(ex rcExpr, sign int) bool {
			switch node := ex.(type) {
			case rcNeg:
				return extractLin(node.Sub, -sign)
			case rcBin:
				if node.Op == "+" {
					return extractLin(node.Left, sign) && extractLin(node.Right, sign)
				}
				if node.Op == "-" {
					return extractLin(node.Left, sign) && extractLin(node.Right, -sign)
				}
				if node.Op == "*" {
					// Check if one side is f x (n+1) or f x n and the other is a poly in x!
					matchFn := func(e rcExpr) (int, bool) {
						cl, okC := e.(rcCall)
						if !okC || cl.Fn != fnName || len(cl.Args) != 2 {
							return 0, false
						}
						if pv, okP := cl.Args[0].(rcVar); !okP || pv.Name != def.paramName {
							return 0, false
						}
						a, b, okL := rcExtractLinearVar(cl.Args[1], def.stepVar)
						if !okL || a != 1 || (b != 0 && b != 1) {
							return 0, false
						}
						return b, true
					}
					if idx, okF := matchFn(node.Right); okF {
						poly, okP := rcExprToUniPolyInt(node.Left, def.paramName)
						if !okP {
							return false
						}
						if sign < 0 {
							poly = rcUniPolySub(rcUniPoly{}, poly)
						}
						if idx == 1 {
							cA = rcUniPolyAdd(cA, poly)
						} else {
							cB = rcUniPolyAdd(cB, poly)
						}
						return true
					}
					if idx, okF := matchFn(node.Left); okF {
						poly, okP := rcExprToUniPolyInt(node.Right, def.paramName)
						if !okP {
							return false
						}
						if sign < 0 {
							poly = rcUniPolySub(rcUniPoly{}, poly)
						}
						if idx == 1 {
							cA = rcUniPolyAdd(cA, poly)
						} else {
							cB = rcUniPolyAdd(cB, poly)
						}
						return true
					}
				}
			case rcCall:
				if node.Fn == fnName && len(node.Args) == 2 {
					if pv, okP := node.Args[0].(rcVar); okP && pv.Name == def.paramName {
						if a, b, okL := rcExtractLinearVar(node.Args[1], def.stepVar); okL && a == 1 && (b == 0 || b == 1) {
							one := rcUniPoly{coeffs: []*big.Int{big.NewInt(int64(sign))}}
							if b == 1 {
								cA = rcUniPolyAdd(cA, one)
							} else {
								cB = rcUniPolyAdd(cB, one)
							}
							return true
						}
					}
				}
			}
			return false
		}
		if !extractLin(se, 1) {
			return rcParamRecDef{}, false
		}
		def.coeffA, def.coeffB = cA, cB
		return def, true
	}

	defF, okF := parseParamDef(flat[idx1:idx2])
	defG, okG := parseParamDef(flat[idx2:idxGoal])
	if !okF || !okG || defF.name == defG.name {
		return "", false
	}
	if !rcUniPolyEq(defF.coeffA, defG.coeffA) || !rcUniPolyEq(defF.coeffB, defG.coeffB) {
		return "", false
	}

	// Solve for 2x2 shift matrix M(x) = [[alpha, beta], [gamma, delta]] over Z[x]:
	//   [f1, g1] = [f0, g0] * M^T, [f2, g2] = [f1, g1] * M^T
	f0, f1 := defF.base0, defF.base1
	g0, g1 := defG.base0, defG.base1
	A, B := defF.coeffA, defF.coeffB
	f2 := rcUniPolyAdd(rcUniPolyMul(A, f1), rcUniPolyMul(B, f0))
	g2 := rcUniPolyAdd(rcUniPolyMul(A, g1), rcUniPolyMul(B, g0))
	det0 := rcUniPolySub(rcUniPolyMul(f0, g1), rcUniPolyMul(f1, g0))
	if len(det0.coeffs) == 0 {
		return "", false
	}
	alpha, okA := rcUniPolyDivExact(rcUniPolySub(rcUniPolyMul(f1, g1), rcUniPolyMul(g0, f2)), det0)
	beta, okB := rcUniPolyDivExact(rcUniPolySub(rcUniPolyMul(f0, f2), rcUniPolyMul(f1, f1)), det0)
	gamma, okC := rcUniPolyDivExact(rcUniPolySub(rcUniPolyMul(g1, g1), rcUniPolyMul(g0, g2)), det0)
	delta, okD := rcUniPolyDivExact(rcUniPolySub(rcUniPolyMul(f0, g2), rcUniPolyMul(f1, g1)), det0)
	if !okA || !okB || !okC || !okD {
		return "", false
	}
	// Verify Cayley-Hamilton: tr(M) = A and det(M) = -B!
	if !rcUniPolyEq(rcUniPolyAdd(alpha, delta), A) {
		return "", false
	}
	detM := rcUniPolySub(rcUniPolyMul(alpha, delta), rcUniPolyMul(beta, gamma))
	if !rcUniPolyEq(detM, rcUniPolySub(rcUniPoly{}, B)) {
		return "", false
	}

	// Parse trailing goal `∀ (x : Int) (n : Nat), LHS = RHS`.
	goalStr := strings.TrimSpace(flat[idxGoal:])
	toksG, okTG := rcLex(goalStr)
	if !okTG {
		return "", false
	}
	pg := &rcParser{
		toks:    toksG,
		fnNames: map[string]rcValType{defF.name: rcTypeInt, defG.name: rcTypeInt},
		fnArity: map[string]int{defF.name: 2, defG.name: 2},
		used:    map[string]bool{},
	}
	if pg.next().kind != rcTokForall {
		return "", false
	}
	binders, okBG := pg.parseBinders()
	if !okBG || len(binders) != 2 {
		return "", false
	}
	var xVar, nVar string
	for _, b := range binders {
		pg.used[b.Name] = true
		if b.Kind == rcBindInt {
			xVar = b.Name
		} else if b.Kind == rcBindNat {
			nVar = b.Name
		} else {
			return "", false
		}
	}
	if xVar == "" || nVar == "" {
		return "", false
	}
	goalProp, okGP := pg.parseProp()
	if !okGP || pg.peek().kind != rcTokEOF {
		return "", false
	}
	cmp, okCmp := goalProp.(rcCmpProp)
	if !okCmp || cmp.Op != "=" {
		return "", false
	}

	// Convert LHS - RHS into multivariate ratPoly over [x, u, v] where u = F x n, v = G x n.
	mVars := []string{xVar, "_rc_u", "_rc_v"}
	convMV := func(e rcExpr) (*ratPoly, bool) {
		var conv func(ex rcExpr) (*ratPoly, bool)
		conv = func(ex rcExpr) (*ratPoly, bool) {
			switch node := ex.(type) {
			case rcIntLit:
				return newRatPolyConst(mVars, new(big.Rat).SetInt(node.Val)), true
			case rcVar:
				if node.Name == xVar {
					p := newRatPoly(mVars)
					p.setExp([]int{1, 0, 0}, big.NewRat(1, 1))
					return p, true
				}
				return nil, false
			case rcNeg:
				s, ok := conv(node.Sub)
				if !ok {
					return nil, false
				}
				return s.neg(), true
			case rcCall:
				if len(node.Args) == 2 {
					if pv, okP := node.Args[0].(rcVar); okP && pv.Name == xVar {
						if nv, okN := node.Args[1].(rcVar); okN && nv.Name == nVar {
							if node.Fn == defF.name {
								p := newRatPoly(mVars)
								p.setExp([]int{0, 1, 0}, big.NewRat(1, 1))
								return p, true
							}
							if node.Fn == defG.name {
								p := newRatPoly(mVars)
								p.setExp([]int{0, 0, 1}, big.NewRat(1, 1))
								return p, true
							}
						}
					}
				}
				return nil, false
			case rcBin:
				switch node.Op {
				case "+":
					l, okL := conv(node.Left)
					r, okR := conv(node.Right)
					if !okL || !okR {
						return nil, false
					}
					return l.add(r), true
				case "-":
					l, okL := conv(node.Left)
					r, okR := conv(node.Right)
					if !okL || !okR {
						return nil, false
					}
					return l.sub(r), true
				case "*":
					l, okL := conv(node.Left)
					r, okR := conv(node.Right)
					if !okL || !okR {
						return nil, false
					}
					return l.mul(r), true
				case "^":
					ev, okE := rcEvalConstInt(node.Right)
					if !okE || !ev.IsInt64() || ev.Int64() < 0 || ev.Int64() > 6 {
						return nil, false
					}
					b, okB := conv(node.Left)
					if !okB {
						return nil, false
					}
					res := newRatPolyConst(mVars, big.NewRat(1, 1))
					for i := int64(0); i < ev.Int64(); i++ {
						res = res.mul(b)
					}
					return res, true
				}
			}
			return nil, false
		}
		return conv(e)
	}
	pL, okPL := convMV(cmp.Left)
	pR, okPR := convMV(cmp.Right)
	if !okPL || !okPR {
		return "", false
	}
	diff := pL.sub(pR)
	// Verify base case (x, f0(x), g0(x)) gives diff == 0 identically in Z[x].
	xRP := rcUniPolyToRatPoly(rcUniPoly{coeffs: []*big.Int{big.NewInt(0), big.NewInt(1)}}, mVars, 0)
	f0RP := rcUniPolyToRatPoly(f0, mVars, 0)
	g0RP := rcUniPolyToRatPoly(g0, mVars, 0)
	baseDiff := substituteRatPoly(diff, mVars, []*ratPoly{xRP, f0RP, g0RP})
	if len(baseDiff.terms) != 0 {
		return "", false
	}
	// Verify invariance: diff(x, alpha*u + beta*v, gamma*u + delta*v) == diff(x, u, v) (up to constant diff = 0).
	uRP := newRatPoly(mVars)
	uRP.setExp([]int{0, 1, 0}, big.NewRat(1, 1))
	vRP := newRatPoly(mVars)
	vRP.setExp([]int{0, 0, 1}, big.NewRat(1, 1))
	nextU := rcUniPolyToRatPoly(alpha, mVars, 0).mul(uRP).add(rcUniPolyToRatPoly(beta, mVars, 0).mul(vRP))
	nextV := rcUniPolyToRatPoly(gamma, mVars, 0).mul(uRP).add(rcUniPolyToRatPoly(delta, mVars, 0).mul(vRP))
	stepDiff := substituteRatPoly(diff, mVars, []*ratPoly{xRP, nextU, nextV})
	if len(stepDiff.sub(diff).terms) != 0 {
		return "", false
	}

	// Render pure-core Lean 4 proof!
	aStr := rcFormatUniPolyInt(alpha.coeffs, xVar)
	bStr := rcFormatUniPolyInt(beta.coeffs, xVar)
	cStr := rcFormatUniPolyInt(gamma.coeffs, xVar)
	dStr := rcFormatUniPolyInt(delta.coeffs, xVar)
	lhsStr := rcFormatExprClean(cmp.Left)
	rhsStr := rcFormatExprClean(cmp.Right)

	// Reorder intro vars to match exact binder order of goal!
	bOrder := fmt.Sprintf("(%s : %s) (%s : %s)", binders[0].Name, binders[0].Kind.String(), binders[1].Name, binders[1].Kind.String())
	introVars := fmt.Sprintf("%s %s", binders[0].Name, binders[1].Name)

	var sb strings.Builder
	fmt.Fprintf(&sb, "have _rc_pmain : ∀ (%s %s : Int → Nat → Int),\n", defF.name, defG.name)
	fmt.Fprintf(&sb, "  (∀ %s : Int, %s %s 0 = %s) → (∀ %s : Int, %s %s 1 = %s) →\n", xVar, defF.name, xVar, defF.base0Expr, xVar, defF.name, xVar, defF.base1Expr)
	fmt.Fprintf(&sb, "  (∀ (%s : Int) (%s : Nat), %s %s (%s + 2) = %s) →\n", defF.paramName, defF.stepVar, defF.name, defF.paramName, defF.stepVar, defF.stepExpr)
	fmt.Fprintf(&sb, "  (∀ %s : Int, %s %s 0 = %s) → (∀ %s : Int, %s %s 1 = %s) →\n", xVar, defG.name, xVar, defG.base0Expr, xVar, defG.name, xVar, defG.base1Expr)
	fmt.Fprintf(&sb, "  (∀ (%s : Int) (%s : Nat), %s %s (%s + 2) = %s) →\n", defG.paramName, defG.stepVar, defG.name, defG.paramName, defG.stepVar, defG.stepExpr)
	fmt.Fprintf(&sb, "  ∀ %s, %s = %s := by\n", bOrder, lhsStr, rhsStr)
	fmt.Fprintf(&sb, "  intro %s %s _hb0F _hb1F _hsF _hb0G _hb1G _hsG %s\n", defF.name, defG.name, introVars)
	fmt.Fprintf(&sb, "  have _hshift : ∀ _k : Nat,\n")
	fmt.Fprintf(&sb, "    %s %s (_k + 1) = (%s) * %s %s _k + (%s) * %s %s _k ∧\n", defF.name, xVar, aStr, defF.name, xVar, bStr, defG.name, xVar)
	fmt.Fprintf(&sb, "    %s %s (_k + 1) = (%s) * %s %s _k + (%s) * %s %s _k := by\n", defG.name, xVar, cStr, defF.name, xVar, dStr, defG.name, xVar)
	sb.WriteString("    intro _k\n")
	sb.WriteString("    induction _k with\n")
	sb.WriteString("    | zero =>\n")
	fmt.Fprintf(&sb, "      have := _hb0F %s; have := _hb1F %s; have := _hb0G %s; have := _hb1G %s\n", xVar, xVar, xVar, xVar)
	sb.WriteString("      constructor <;> grind\n")
	sb.WriteString("    | succ _k _ih =>\n")
	fmt.Fprintf(&sb, "      have _hf2 := _hsF %s _k\n", xVar)
	fmt.Fprintf(&sb, "      have _hg2 := _hsG %s _k\n", xVar)
	sb.WriteString("      have _h1 := _ih.1; have _h2 := _ih.2\n")
	sb.WriteString("      constructor <;> grind\n")
	fmt.Fprintf(&sb, "  induction %s with\n", nVar)
	sb.WriteString("  | zero =>\n")
	fmt.Fprintf(&sb, "    have := _hb0F %s; have := _hb0G %s; grind\n", xVar, xVar)
	fmt.Fprintf(&sb, "  | succ %s _ih =>\n", nVar)
	fmt.Fprintf(&sb, "    have _h1 := (_hshift %s).1; have _h2 := (_hshift %s).2\n", nVar, nVar)
	sb.WriteString("    grind\n")
	sb.WriteString("apply _rc_pmain\n")
	sb.WriteString("· intro _; rfl\n")
	sb.WriteString("· intro _; rfl\n")
	sb.WriteString("· intro _ _; rfl\n")
	sb.WriteString("· intro _; rfl\n")
	sb.WriteString("· intro _; rfl\n")
	sb.WriteString("· intro _ _; rfl")
	return sb.String(), true
}

// ============================================================================
// Engine R5 — Coupled m-D Linear Map Quadratic-Form Scaling Invariant
// (`∀ f₁..f_m : Nat → Int, (∀ k, f_i (k+1) = ∑ M_ij f_j k) → ∀ n, Q(f n) = λ^n * Q(f 0)`)
// ============================================================================

func rcSynthCoupledQuadraticScaling(stmt string) (string, bool) {
	if (!strings.Contains(stmt, "Nat → Int") && !strings.Contains(stmt, "Nat -> Int")) || strings.Contains(stmt, "let rec") {
		return "", false
	}
	toks, ok := rcLex(stmt)
	if !ok {
		return "", false
	}
	p := &rcParser{toks: toks, fnNames: map[string]rcValType{}, used: map[string]bool{}}
	if p.next().kind != rcTokForall {
		return "", false
	}
	binders, okB := p.parseBinders()
	if !okB || len(binders) < 2 || len(binders) > 4 {
		return "", false
	}
	var fns []string
	fnSet := make(map[string]bool)
	for _, b := range binders {
		if b.Kind != rcBindNatToInt {
			return "", false
		}
		fns = append(fns, b.Name)
		fnSet[b.Name] = true
		p.fnNames[b.Name] = rcTypeInt
	}
	m := len(fns)

	// Parse implication chain of step hyps (and optional base hyps).
	var hyps []rcProp
	var cur rcProp
	cur, ok = p.parseProp()
	if !ok || p.peek().kind != rcTokEOF {
		return "", false
	}
	for {
		imp, isImp := cur.(rcImpProp)
		if !isImp {
			break
		}
		hyps = append(hyps, imp.Prem)
		cur = imp.Concl
	}
	// Goal must be `∀ n : Nat, LHS = RHS`.
	fp, okFP := cur.(rcForallProp)
	if !okFP || len(fp.Binders) != 1 || fp.Binders[0].Kind != rcBindNat {
		return "", false
	}
	nVar := fp.Binders[0].Name
	cmp, okC := fp.Body.(rcCmpProp)
	if !okC || cmp.Op != "=" {
		return "", false
	}

	// Extract step matrix M (m x m) from hypotheses `∀ k : Nat, f_i (k + 1) = linear(f_j k)`.
	stepHypIdx := make([]int, m)
	for i := range stepHypIdx {
		stepHypIdx[i] = -1
	}
	matrix := make([][]*big.Int, m)
	for i := range matrix {
		matrix[i] = make([]*big.Int, m)
		for j := range matrix[i] {
			matrix[i][j] = big.NewInt(0)
		}
	}
	fnIdx := make(map[string]int, m)
	for i, fn := range fns {
		fnIdx[fn] = i
	}
	for hi, h := range hyps {
		hf, isF := h.(rcForallProp)
		if !isF || len(hf.Binders) != 1 || hf.Binders[0].Kind != rcBindNat {
			return "", false
		}
		kVar := hf.Binders[0].Name
		hc, isC := hf.Body.(rcCmpProp)
		if !isC || hc.Op != "=" {
			return "", false
		}
		lc, okLC := hc.Left.(rcCall)
		if !okLC || !fnSet[lc.Fn] || len(lc.Args) != 1 {
			return "", false
		}
		a, b, okA := rcExtractLinearVar(lc.Args[0], kVar)
		if !okA || a != 1 || b != 1 {
			return "", false
		}
		row := fnIdx[lc.Fn]
		if stepHypIdx[row] >= 0 {
			return "", false
		}
		// Extract linear combination of f_j k.
		var walk func(ex rcExpr, scale *big.Int) bool
		walk = func(ex rcExpr, scale *big.Int) bool {
			switch node := ex.(type) {
			case rcNeg:
				return walk(node.Sub, new(big.Int).Neg(scale))
			case rcBin:
				if node.Op == "+" {
					return walk(node.Left, scale) && walk(node.Right, scale)
				}
				if node.Op == "-" {
					return walk(node.Left, scale) && walk(node.Right, new(big.Int).Neg(scale))
				}
				if node.Op == "*" {
					if cv, okCV := rcEvalConstInt(node.Left); okCV {
						return walk(node.Right, new(big.Int).Mul(scale, cv))
					}
					if cv, okCV := rcEvalConstInt(node.Right); okCV {
						return walk(node.Left, new(big.Int).Mul(scale, cv))
					}
				}
			case rcCall:
				if fnSet[node.Fn] && len(node.Args) == 1 {
					if kv, okKV := node.Args[0].(rcVar); okKV && kv.Name == kVar {
						col := fnIdx[node.Fn]
						matrix[row][col].Add(matrix[row][col], scale)
						return true
					}
				}
			}
			return false
		}
		if !walk(hc.Right, big.NewInt(1)) {
			return "", false
		}
		stepHypIdx[row] = hi
	}
	for i := range stepHypIdx {
		if stepHypIdx[i] < 0 {
			return "", false
		}
	}

	// Parse LHS as polynomial Q(f_1 n, ..., f_m n) and RHS as λ^n * Q(f_1 0, ..., f_m 0) (or Q(f 0)).
	qVars := make([]string, m)
	for i := 0; i < m; i++ {
		qVars[i] = fmt.Sprintf("_q%d", i)
	}
	exprToQPoly := func(e rcExpr, wantArg string) (*ratPoly, bool) {
		var conv func(ex rcExpr) (*ratPoly, bool)
		conv = func(ex rcExpr) (*ratPoly, bool) {
			switch node := ex.(type) {
			case rcIntLit:
				return newRatPolyConst(qVars, new(big.Rat).SetInt(node.Val)), true
			case rcNeg:
				s, ok := conv(node.Sub)
				if !ok {
					return nil, false
				}
				return s.neg(), true
			case rcCall:
				if fnSet[node.Fn] && len(node.Args) == 1 {
					if wantArg == "0" {
						if l, okL := rcEvalConstInt(node.Args[0]); okL && l.Sign() == 0 {
							out := newRatPoly(qVars)
							ex := make([]int, m)
							ex[fnIdx[node.Fn]] = 1
							out.setExp(ex, big.NewRat(1, 1))
							return out, true
						}
					} else if vr, okV := node.Args[0].(rcVar); okV && vr.Name == wantArg {
						out := newRatPoly(qVars)
						ex := make([]int, m)
						ex[fnIdx[node.Fn]] = 1
						out.setExp(ex, big.NewRat(1, 1))
						return out, true
					}
				}
				return nil, false
			case rcBin:
				switch node.Op {
				case "+":
					l, okL := conv(node.Left)
					r, okR := conv(node.Right)
					if !okL || !okR {
						return nil, false
					}
					return l.add(r), true
				case "-":
					l, okL := conv(node.Left)
					r, okR := conv(node.Right)
					if !okL || !okR {
						return nil, false
					}
					return l.sub(r), true
				case "*":
					l, okL := conv(node.Left)
					r, okR := conv(node.Right)
					if !okL || !okR {
						return nil, false
					}
					return l.mul(r), true
				case "^":
					ev, okE := rcEvalConstInt(node.Right)
					if !okE || !ev.IsInt64() || ev.Int64() < 0 || ev.Int64() > 6 {
						return nil, false
					}
					b, okB := conv(node.Left)
					if !okB {
						return nil, false
					}
					res := newRatPolyConst(qVars, big.NewRat(1, 1))
					for i := int64(0); i < ev.Int64(); i++ {
						res = res.mul(b)
					}
					return res, true
				}
			}
			return nil, false
		}
		return conv(e)
	}

	var qLHS, qRHS *ratPoly
	var lambda *big.Int
	hasLambdaPow := false
	flipped := false

	tryOrient := func(lhs, rhs rcExpr) bool {
		qL, okL := exprToQPoly(lhs, nVar)
		if !okL || qL.totalDegree() < 1 {
			return false
		}
		// Match rhs = λ^n * Q0 or Q0 * λ^n or Q0 (λ = 1).
		if rb, okB := rhs.(rcBin); okB && rb.Op == "*" {
			checkPow := func(pwE, qE rcExpr) bool {
				pb, okPB := pwE.(rcBin)
				if !okPB || pb.Op != "^" {
					return false
				}
				lv, okLV := rcEvalConstInt(pb.Left)
				ev, okEV := pb.Right.(rcVar)
				if !okLV || !okEV || ev.Name != nVar {
					return false
				}
				q0, ok0 := exprToQPoly(qE, "0")
				if !ok0 {
					return false
				}
				if len(qL.sub(q0).terms) != 0 {
					return false
				}
				qLHS, qRHS, lambda, hasLambdaPow = qL, q0, lv, true
				return true
			}
			if checkPow(rb.Left, rb.Right) || checkPow(rb.Right, rb.Left) {
				return true
			}
		}
		if q0, ok0 := exprToQPoly(rhs, "0"); ok0 && len(qL.sub(q0).terms) == 0 {
			qLHS, qRHS, lambda, hasLambdaPow = qL, q0, big.NewInt(1), false
			return true
		}
		return false
	}
	if !tryOrient(cmp.Left, cmp.Right) {
		if !tryOrient(cmp.Right, cmp.Left) {
			return "", false
		}
		flipped = true
	}
	_ = qRHS

	// Verify exact polynomial identity: Q(M * v) == λ * Q(v).
	subs := make([]*ratPoly, m)
	for i := 0; i < m; i++ {
		sp := newRatPoly(qVars)
		for j := 0; j < m; j++ {
			if matrix[i][j].Sign() == 0 {
				continue
			}
			ex := make([]int, m)
			ex[j] = 1
			sp.addExp(ex, new(big.Rat).SetInt(matrix[i][j]))
		}
		subs[i] = sp
	}
	qMV := substituteRatPoly(qLHS, qVars, subs)
	qScaled := qLHS.mul(newRatPolyConst(qVars, new(big.Rat).SetInt(lambda)))
	if len(qMV.sub(qScaled).terms) != 0 {
		return "", false
	}

	// Emit pure-core Lean 4 induction proof!
	hypNames := make([]string, len(hyps))
	for i := range hyps {
		hypNames[i] = fmt.Sprintf("_rc_h%d", i)
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s %s %s\n", strings.Join(fns, " "), strings.Join(hypNames, " "), nVar)
	fmt.Fprintf(&sb, "induction %s with\n", nVar)
	sb.WriteString("| zero => simp\n")
	fmt.Fprintf(&sb, "| succ %s _ih =>\n", nVar)
	var stepRw []string
	for i := 0; i < m; i++ {
		stepRw = append(stepRw, fmt.Sprintf("%s %s", hypNames[stepHypIdx[i]], nVar))
	}
	if hasLambdaPow {
		fmt.Fprintf(&sb, "  have _rc_pw : (%s : Int) ^ (%s + 1) = (%s : Int) * (%s : Int) ^ %s := by rw [Int.pow_succ]; grind\n",
			lambda.String(), nVar, lambda.String(), lambda.String(), nVar)
	}
	fmt.Fprintf(&sb, "  rw [%s]\n", strings.Join(stepRw, ", "))
	if hasLambdaPow {
		sb.WriteString("  rw [_rc_pw]\n")
	}
	_ = flipped
	sb.WriteString("  have _rc_ihi := _ih\n")
	sb.WriteString("  grind")
	return sb.String(), true
}

// ============================================================================
// Engine R6 — Coupled 2D Unimodular Matrix-Step Coprime Walk
// (`∀ p q : Nat → Nat, [p 0 = p0 → q 0 = q0 →] (∀ k, p(k+1)=a*p k+b*q k) →
//   (∀ k, q(k+1)=c*p k+d*q k) → ∀ n, Nat.gcd (p n) (q n) = g` with |a*d-b*c|=1)
// ============================================================================

func rcSynthCoupledUnimodularGCD(stmt string) (string, bool) {
	if !strings.Contains(stmt, "Nat.gcd") || (!strings.Contains(stmt, "Nat → Nat") && !strings.Contains(stmt, "Nat -> Nat")) || strings.Contains(stmt, "let rec") {
		return "", false
	}
	toks, ok := rcLex(stmt)
	if !ok {
		return "", false
	}
	p := &rcParser{toks: toks, fnNames: map[string]rcValType{}, used: map[string]bool{}}
	if p.next().kind != rcTokForall {
		return "", false
	}
	binders, okB := p.parseBinders()
	if !okB || len(binders) != 2 {
		return "", false
	}
	if binders[0].Kind != rcBindNatToNat || binders[1].Kind != rcBindNatToNat {
		return "", false
	}
	pFn, qFn := binders[0].Name, binders[1].Name
	p.fnNames[pFn], p.fnNames[qFn] = rcTypeNat, rcTypeNat
	cur, okP := p.parseProp()
	if !okP || p.peek().kind != rcTokEOF {
		return "", false
	}
	var hyps []rcProp
	for {
		imp, isI := cur.(rcImpProp)
		if !isI {
			break
		}
		hyps = append(hyps, imp.Prem)
		cur = imp.Concl
	}
	fp, okF := cur.(rcForallProp)
	if !okF || len(fp.Binders) != 1 || fp.Binders[0].Kind != rcBindNat {
		return "", false
	}
	nVar := fp.Binders[0].Name
	cmp, okC := fp.Body.(rcCmpProp)
	if !okC || cmp.Op != "=" {
		return "", false
	}

	var gcdCall rcCall
	var targetConst *big.Int
	targetIsBaseGCD := false
	flipped := false
	checkGoal := func(l, r rcExpr) bool {
		cl, okL := l.(rcCall)
		if !okL || cl.Fn != "Nat.gcd" || len(cl.Args) != 2 {
			return false
		}
		c0, ok0 := cl.Args[0].(rcCall)
		c1, ok1 := cl.Args[1].(rcCall)
		if !ok0 || !ok1 || len(c0.Args) != 1 || len(c1.Args) != 1 {
			return false
		}
		a0, okA0 := c0.Args[0].(rcVar)
		a1, okA1 := c1.Args[0].(rcVar)
		if !okA0 || !okA1 || a0.Name != nVar || a1.Name != nVar {
			return false
		}
		if !((c0.Fn == pFn && c1.Fn == qFn) || (c0.Fn == qFn && c1.Fn == pFn)) {
			return false
		}
		if cv, okCV := rcEvalConstInt(r); okCV && cv.Sign() >= 0 {
			gcdCall, targetConst = cl, cv
			return true
		}
		if cr, okR := r.(rcCall); okR && cr.Fn == "Nat.gcd" && len(cr.Args) == 2 {
			b0, okB0 := cr.Args[0].(rcCall)
			b1, okB1 := cr.Args[1].(rcCall)
			if okB0 && okB1 && len(b0.Args) == 1 && len(b1.Args) == 1 {
				z0, okZ0 := rcEvalConstInt(b0.Args[0])
				z1, okZ1 := rcEvalConstInt(b1.Args[0])
				if okZ0 && okZ1 && z0.Sign() == 0 && z1.Sign() == 0 &&
					((b0.Fn == pFn && b1.Fn == qFn) || (b0.Fn == qFn && b1.Fn == pFn)) {
					gcdCall, targetIsBaseGCD = cl, true
					return true
				}
			}
		}
		return false
	}
	if !checkGoal(cmp.Left, cmp.Right) {
		if !checkGoal(cmp.Right, cmp.Left) {
			return "", false
		}
		flipped = true
	}

	// Parse base hyps and 2x2 linear step hyps.
	baseVal := map[string]*big.Int{}
	baseHyp := map[string]int{}
	stepHyp := map[string]int{}
	mat := [2][2]*big.Int{{big.NewInt(0), big.NewInt(0)}, {big.NewInt(0), big.NewInt(0)}}
	fnIdx := map[string]int{pFn: 0, qFn: 1}
	for hi, h := range hyps {
		if hc, isC := h.(rcCmpProp); isC && hc.Op == "=" {
			matchBase := func(callE, valE rcExpr) bool {
				cl, okCL := callE.(rcCall)
				if !okCL || len(cl.Args) != 1 {
					return false
				}
				if _, okFn := fnIdx[cl.Fn]; !okFn {
					return false
				}
				zv, okZ := rcEvalConstInt(cl.Args[0])
				vv, okV := rcEvalConstInt(valE)
				if !okZ || !okV || zv.Sign() != 0 || vv.Sign() < 0 {
					return false
				}
				baseVal[cl.Fn] = vv
				baseHyp[cl.Fn] = hi
				return true
			}
			if !matchBase(hc.Left, hc.Right) && !matchBase(hc.Right, hc.Left) {
				return "", false
			}
			continue
		}
		hf, isF := h.(rcForallProp)
		if !isF || len(hf.Binders) != 1 || hf.Binders[0].Kind != rcBindNat {
			return "", false
		}
		kVar := hf.Binders[0].Name
		hc, isC := hf.Body.(rcCmpProp)
		if !isC || hc.Op != "=" {
			return "", false
		}
		lc, okLC := hc.Left.(rcCall)
		row, okRow := fnIdx[lc.Fn]
		if !okLC || !okRow || len(lc.Args) != 1 {
			return "", false
		}
		a, b, okA := rcExtractLinearVar(lc.Args[0], kVar)
		if !okA || a != 1 || b != 1 {
			return "", false
		}
		var walk func(ex rcExpr, scale *big.Int) bool
		walk = func(ex rcExpr, scale *big.Int) bool {
			switch node := ex.(type) {
			case rcBin:
				if node.Op == "+" {
					return walk(node.Left, scale) && walk(node.Right, scale)
				}
				if node.Op == "*" {
					if cv, okCV := rcEvalConstInt(node.Left); okCV && cv.Sign() >= 0 {
						return walk(node.Right, new(big.Int).Mul(scale, cv))
					}
					if cv, okCV := rcEvalConstInt(node.Right); okCV && cv.Sign() >= 0 {
						return walk(node.Left, new(big.Int).Mul(scale, cv))
					}
				}
			case rcCall:
				if col, okCol := fnIdx[node.Fn]; okCol && len(node.Args) == 1 {
					if kv, okKV := node.Args[0].(rcVar); okKV && kv.Name == kVar {
						mat[row][col].Add(mat[row][col], scale)
						return true
					}
				}
			}
			return false
		}
		if !walk(hc.Right, big.NewInt(1)) {
			return "", false
		}
		stepHyp[lc.Fn] = hi
	}
	if _, okP := stepHyp[pFn]; !okP {
		return "", false
	}
	if _, okQ := stepHyp[qFn]; !okQ {
		return "", false
	}

	// Verify unimodularity: a*d - b*c ∈ {1, -1}.
	a, b, c, d := mat[0][0], mat[0][1], mat[1][0], mat[1][1]
	det := new(big.Int).Sub(new(big.Int).Mul(a, d), new(big.Int).Mul(b, c))
	if det.Cmp(big.NewInt(1)) != 0 && det.Cmp(big.NewInt(-1)) != 0 {
		return "", false
	}
	if !targetIsBaseGCD {
		v0, ok0 := baseVal[pFn]
		v1, ok1 := baseVal[qFn]
		if !ok0 || !ok1 {
			return "", false
		}
		g0 := new(big.Int).GCD(nil, nil, v0, v1)
		if g0.Cmp(targetConst) != 0 {
			return "", false
		}
	}

	hypNames := make([]string, len(hyps))
	for i := range hyps {
		hypNames[i] = fmt.Sprintf("_rc_h%d", i)
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s %s %s %s\n", pFn, qFn, strings.Join(hypNames, " "), nVar)
	// Prove general unimodular step lemma over Nat via Int Bézout inverse.
	sb.WriteString("have _rc_uni : ∀ _u _v : Nat, Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v) = Nat.gcd _u _v := by\n")
	sb.WriteString("  intro _u _v\n")
	sb.WriteString("  apply Nat.dvd_antisymm\n")
	sb.WriteString("  · have _h1 : (Int.ofNat (Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v))) ∣ (" + a.String() + " * (_u : Int) + " + b.String() + " * (_v : Int)) := Int.ofNat_dvd.mpr (by simpa using Nat.gcd_dvd_left _ _)\n")
	sb.WriteString("    have _h2 : (Int.ofNat (Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v))) ∣ (" + c.String() + " * (_u : Int) + " + d.String() + " * (_v : Int)) := Int.ofNat_dvd.mpr (by simpa using Nat.gcd_dvd_right _ _)\n")
	// d*(a*u+b*v) - b*(c*u+d*v) = det*u, -c*(a*u+b*v) + a*(c*u+d*v) = det*v
	sb.WriteString("    have _hu_det : (Int.ofNat (Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v))) ∣ ((" + det.String() + " : Int) * (_u : Int)) := by\n")
	sb.WriteString("      have _hl := Int.dvd_sub (Int.dvd_mul_of_dvd_right _h1 : _ ∣ (" + d.String() + " : Int) * (" + a.String() + " * (_u : Int) + " + b.String() + " * (_v : Int))) (Int.dvd_mul_of_dvd_right _h2 : _ ∣ (" + b.String() + " : Int) * (" + c.String() + " * (_u : Int) + " + d.String() + " * (_v : Int)))\n")
	sb.WriteString("      have _heq : (" + d.String() + " : Int) * (" + a.String() + " * (_u : Int) + " + b.String() + " * (_v : Int)) - (" + b.String() + " : Int) * (" + c.String() + " * (_u : Int) + " + d.String() + " * (_v : Int)) = (" + det.String() + " : Int) * (_u : Int) := by grind\n")
	sb.WriteString("      rwa [_heq] at _hl\n")
	sb.WriteString("    have _hv_det : (Int.ofNat (Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v))) ∣ ((" + det.String() + " : Int) * (_v : Int)) := by\n")
	sb.WriteString("      have _hl := Int.dvd_sub (Int.dvd_mul_of_dvd_right _h2 : _ ∣ (" + a.String() + " : Int) * (" + c.String() + " * (_u : Int) + " + d.String() + " * (_v : Int))) (Int.dvd_mul_of_dvd_right _h1 : _ ∣ (" + c.String() + " : Int) * (" + a.String() + " * (_u : Int) + " + b.String() + " * (_v : Int)))\n")
	sb.WriteString("      have _heq : (" + a.String() + " : Int) * (" + c.String() + " * (_u : Int) + " + d.String() + " * (_v : Int)) - (" + c.String() + " : Int) * (" + a.String() + " * (_u : Int) + " + b.String() + " * (_v : Int)) = (" + det.String() + " : Int) * (_v : Int) := by grind\n")
	sb.WriteString("      rwa [_heq] at _hl\n")
	if det.Cmp(big.NewInt(1)) == 0 {
		sb.WriteString("    exact Nat.dvd_gcd (Int.ofNat_dvd.mp (by simpa using _hu_det)) (Int.ofNat_dvd.mp (by simpa using _hv_det))\n")
	} else {
		sb.WriteString("    have _hu : (Int.ofNat (Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v))) ∣ (_u : Int) := by simpa using Int.dvd_neg.mpr _hu_det\n")
		sb.WriteString("    have _hv : (Int.ofNat (Nat.gcd (" + a.String() + " * _u + " + b.String() + " * _v) (" + c.String() + " * _u + " + d.String() + " * _v))) ∣ (_v : Int) := by simpa using Int.dvd_neg.mpr _hv_det\n")
		sb.WriteString("    exact Nat.dvd_gcd (Int.ofNat_dvd.mp _hu) (Int.ofNat_dvd.mp _hv)\n")
	}
	sb.WriteString("  · have _h1 := Nat.gcd_dvd_left _u _v; have _h2 := Nat.gcd_dvd_right _u _v\n")
	sb.WriteString("    exact Nat.dvd_gcd (Nat.dvd_add (Nat.dvd_trans _h1 (Nat.dvd_mul_left _ _)) (Nat.dvd_trans _h2 (Nat.dvd_mul_left _ _))) (Nat.dvd_add (Nat.dvd_trans _h1 (Nat.dvd_mul_left _ _)) (Nat.dvd_trans _h2 (Nat.dvd_mul_left _ _)))\n")
	fmt.Fprintf(&sb, "have _rc_inv : ∀ _k : Nat, Nat.gcd (%s _k) (%s _k) = Nat.gcd (%s 0) (%s 0) := by\n", pFn, qFn, pFn, qFn)
	sb.WriteString("  intro _k; induction _k with\n")
	sb.WriteString("  | zero => rfl\n")
	sb.WriteString("  | succ _k _ih =>\n")
	fmt.Fprintf(&sb, "    have _hsp := %s _k; have _hsq := %s _k\n", hypNames[stepHyp[pFn]], hypNames[stepHyp[qFn]])
	fmt.Fprintf(&sb, "    have _he1 : %s (_k + 1) = %s * %s _k + %s * %s _k := by omega\n", pFn, a.String(), pFn, b.String(), qFn)
	fmt.Fprintf(&sb, "    have _he2 : %s (_k + 1) = %s * %s _k + %s * %s _k := by omega\n", qFn, c.String(), pFn, d.String(), qFn)
	sb.WriteString("    rw [_he1, _he2, _rc_uni, _ih]\n")
	_ = flipped
	_ = gcdCall
	if targetIsBaseGCD {
		sb.WriteString("first | (rw [Nat.gcd_comm]; exact _rc_inv " + nVar + ") | exact _rc_inv " + nVar + " | (symm; first | exact _rc_inv " + nVar + " | (rw [Nat.gcd_comm]; exact _rc_inv " + nVar + "))")
	} else {
		bp, bq := hypNames[baseHyp[pFn]], hypNames[baseHyp[qFn]]
		sb.WriteString(fmt.Sprintf("have _h0 : Nat.gcd (%s 0) (%s 0) = %s := by rw [%s, %s]; decide\n", pFn, qFn, targetConst.String(), bp, bq))
		sb.WriteString(fmt.Sprintf("have _hfin : Nat.gcd (%s %s) (%s %s) = %s := (_rc_inv %s).trans _h0\n", pFn, nVar, qFn, nVar, targetConst.String(), nVar))
		sb.WriteString("first | exact _hfin | (rw [Nat.gcd_comm]; exact _hfin) | exact _hfin.symm | (symm; rw [Nat.gcd_comm]; exact _hfin)")
	}
	return sb.String(), true
}

// ============================================================================
// Engine R7 — `let rec` Modular Residue Cycle + Diophantine Obstruction Gap
// (`let rec w : Nat → Int ...; ∀ n x₁..x_k, (w n - P(x))^(2*e) ≥ 1`)
// ============================================================================

func rcSynthModObstructionGap(stmt string) (string, bool) {
	if !strings.Contains(stmt, "let rec") || !strings.Contains(stmt, "Int") || !strings.Contains(stmt, "^") {
		return "", false
	}
	toks, ok := rcLex(stmt)
	if !ok {
		return "", false
	}
	p := &rcParser{toks: toks, used: map[string]bool{}, fnNames: map[string]rcValType{}}
	d, okD := p.parseLetRecDef()
	if !okD {
		return "", false
	}
	if p.peek().kind == rcTokSemi {
		p.next()
	}
	if d.RetType != rcTypeInt || d.Order < 1 || d.Order > 3 {
		return "", false
	}
	rcClassifyRecDef(d)
	if !d.IsLinear {
		return "", false
	}
	// Evaluate base values for rcFindModCycle.
	d.Base = make([]*big.Int, d.Order)
	recVals := map[string][]*big.Int{}
	for i := 0; i < d.Order; i++ {
		v, okV := rcEvalExpr(d.BaseExprs[i], nil, recVals, map[string]*rcRecDef{d.Name: d}, rcTypeInt)
		if !okV {
			return "", false
		}
		d.Base[i] = v
	}
	rawBody, okRB := p.parseProp()
	if !okRB || p.peek().kind != rcTokEOF {
		return "", false
	}
	// Parse full `rawBody` as `∀ (n : Nat) (x₁ ... x_k : Int), (LHS) ^ (2*e) ≥ 1` (or `1 ≤ ...`).
	var allBinders []rcBinder
	cur := rawBody
	for {
		fp, isF := cur.(rcForallProp)
		if !isF {
			break
		}
		allBinders = append(allBinders, fp.Binders...)
		cur = fp.Body
	}
	var nVar string
	var xVars []string
	xSet := make(map[string]bool)
	for _, b := range allBinders {
		if b.Kind == rcBindNat && nVar == "" {
			nVar = b.Name
		} else if b.Kind == rcBindInt {
			xVars = append(xVars, b.Name)
			xSet[b.Name] = true
		} else {
			return "", false
		}
	}
	if nVar == "" || len(xVars) == 0 || len(xVars) > 3 {
		return "", false
	}
	cmp, okC := cur.(rcCmpProp)
	if !okC {
		return "", false
	}
	var powExpr rcExpr
	switch cmp.Op {
	case "≥":
		if r, okR := rcEvalConstInt(cmp.Right); okR && r.Cmp(big.NewInt(1)) == 0 {
			powExpr = cmp.Left
		}
	case "≤":
		if l, okL := rcEvalConstInt(cmp.Left); okL && l.Cmp(big.NewInt(1)) == 0 {
			powExpr = cmp.Right
		}
	}
	if powExpr == nil {
		return "", false
	}
	pb, okPB := powExpr.(rcBin)
	if !okPB || pb.Op != "^" {
		return "", false
	}
	expV, okEV := rcEvalConstInt(pb.Right)
	if !okEV || !expV.IsInt64() || expV.Int64() < 2 || expV.Int64()%2 != 0 || expV.Int64() > 8 {
		return "", false
	}
	evenExp := expV.Int64()
	baseExpr := pb.Left

	// Check baseExpr is linear `± (d n - P(x))` by extracting coeff of `d n` (must be ±1) and polynomial P(x).
	xOnly := make([]string, len(xVars))
	copy(xOnly, xVars)
	var mVars = append([]string{nVar + "_fn"}, xOnly...)
	var toPoly func(ex rcExpr) (*ratPoly, bool)
	toPoly = func(ex rcExpr) (*ratPoly, bool) {
		switch node := ex.(type) {
		case rcIntLit:
			return newRatPolyConst(mVars, new(big.Rat).SetInt(node.Val)), true
		case rcVar:
			for i, xv := range xVars {
				if node.Name == xv {
					p := newRatPoly(mVars)
					e := make([]int, len(mVars))
					e[i+1] = 1
					p.setExp(e, big.NewRat(1, 1))
					return p, true
				}
			}
			return nil, false
		case rcNeg:
			s, ok := toPoly(node.Sub)
			if !ok {
				return nil, false
			}
			return s.neg(), true
		case rcCall:
			if node.Fn == d.Name && len(node.Args) == 1 {
				if nv, okN := node.Args[0].(rcVar); okN && nv.Name == nVar {
					p := newRatPoly(mVars)
					e := make([]int, len(mVars))
					e[0] = 1
					p.setExp(e, big.NewRat(1, 1))
					return p, true
				}
			}
			return nil, false
		case rcBin:
			switch node.Op {
			case "+":
				l, okL := toPoly(node.Left)
				r, okR := toPoly(node.Right)
				if !okL || !okR {
					return nil, false
				}
				return l.add(r), true
			case "-":
				l, okL := toPoly(node.Left)
				r, okR := toPoly(node.Right)
				if !okL || !okR {
					return nil, false
				}
				return l.sub(r), true
			case "*":
				l, okL := toPoly(node.Left)
				r, okR := toPoly(node.Right)
				if !okL || !okR {
					return nil, false
				}
				return l.mul(r), true
			case "^":
				ev, okE := rcEvalConstInt(node.Right)
				if !okE || !ev.IsInt64() || ev.Int64() < 0 || ev.Int64() > 6 {
					return nil, false
				}
				b, okB := toPoly(node.Left)
				if !okB {
					return nil, false
				}
				res := newRatPolyConst(mVars, big.NewRat(1, 1))
				for i := int64(0); i < ev.Int64(); i++ {
					res = res.mul(b)
				}
				return res, true
			}
		}
		return nil, false
	}
	diffP, okDP := toPoly(baseExpr)
	if !okDP {
		return "", false
	}
	// Ensure `fn` appears linearly with coeff +1 or -1 and no higher power or cross term.
	eFn := make([]int, len(mVars))
	eFn[0] = 1
	cFn := diffP.terms[monoKey(eFn)]
	if cFn == nil || (cFn.Cmp(big.NewRat(1, 1)) != 0 && cFn.Cmp(big.NewRat(-1, 1)) != 0) {
		return "", false
	}
	for k := range diffP.terms {
		ex := parseMonoKey(k, len(mVars))
		if ex[0] > 1 || (ex[0] == 1 && func() bool {
			for i := 1; i < len(ex); i++ {
				if ex[i] != 0 {
					return true
				}
			}
			return false
		}()) {
			return "", false
		}
	}

	// Search small moduli for a modular obstruction between d.Name n % M and baseExpr % M.
	modCands := []int{3, 4, 5, 7, 8, 9, 11, 12, 16}
	for _, M := range modCands {
		space := 1
		for range xVars {
			space *= M
		}
		if space > 1024 {
			continue
		}
		t0, period, residues, okC := rcFindModCycle(d, nil, d.Order, M)
		if !okC || t0 > 4 || period < 1 || period > 8 {
			continue
		}
		// Collect reachable residues of d.Name n mod M.
		resSet := make(map[int]bool)
		var resList []int
		for i := 0; i < t0+period; i++ {
			r := rcLookupCycleMod(i, t0, period, residues)
			if !resSet[r] {
				resSet[r] = true
				resList = append(resList, r)
			}
		}
		sort.Ints(resList)
		// Only handle constant residue (len == 1) or tiny periodic set (<= 3).
		if len(resList) > 3 {
			continue
		}
		// Check over all tuples (x_1..x_k) in [0..M-1]^k that diffP(r, x) % M != 0 for every r ∈ resList.
		m64 := int64(M)
		okObs := true
		vals := make([]int64, len(mVars))
		var evalDiffMod func(k string) int64
		evalDiffMod = func(k string) int64 {
			ex := parseMonoKey(k, len(mVars))
			c := diffP.terms[k]
			if c == nil || !c.IsInt() {
				okObs = false
				return 0
			}
			acc := ((c.Num().Int64() % m64) + m64) % m64
			for i, e := range ex {
				for j := 0; j < e; j++ {
					acc = (acc * vals[i]) % m64
				}
			}
			return acc
		}
		var dfs func(pos int)
		dfs = func(pos int) {
			if !okObs {
				return
			}
			if pos == len(xVars) {
				sum := int64(0)
				for k := range diffP.terms {
					sum = (sum + evalDiffMod(k)) % m64
				}
				if sum == 0 {
					okObs = false
				}
				return
			}
			for r := int64(0); r < m64; r++ {
				vals[pos+1] = r
				dfs(pos + 1)
			}
		}
		for _, r := range resList {
			vals[0] = int64(r)
			dfs(0)
			if !okObs {
				break
			}
		}
		if !okObs {
			continue
		}

		// Found valid modular obstruction at modulus M! Emit self-contained Lean proof!
		var sb strings.Builder
		resDisj := func(expr string) string {
			parts := make([]string, len(resList))
			for i, r := range resList {
				parts[i] = fmt.Sprintf("%s %% %d = %d", expr, M, r)
			}
			return strings.Join(parts, " ∨ ")
		}

		// 1. Prove recurrence residue invariant via `have _rc_main`.
		fmt.Fprintf(&sb, "have _rc_rmain : ∀ (%s : Nat → Int),\n", d.Name)
		for i := 0; i < d.Order; i++ {
			fmt.Fprintf(&sb, "  %s %d = %s → ", d.Name, i, rcFormatExprClean(d.BaseExprs[i]))
		}
		fmt.Fprintf(&sb, "(∀ %s : Nat, %s (%s + %d) = %s) →\n", d.StepVar, d.Name, d.StepVar, d.Order, rcFormatExprClean(d.StepExpr))
		fmt.Fprintf(&sb, "  ∀ _n : Nat, %s := by\n", resDisj(d.Name+" _n"))
		sb.WriteString(fmt.Sprintf("  intro %s ", d.Name))
		for i := 0; i < d.Order; i++ {
			fmt.Fprintf(&sb, "_hb%d ", i)
		}
		sb.WriteString("_hs _n\n")
		// Prove d-tuple state invariant by induction on _n.
		if len(resList) == 1 {
			r0 := resList[0]
			var conj []string
			for j := 0; j < d.Order; j++ {
				conj = append(conj, fmt.Sprintf("%s (_k + %d) %% %d = %d", d.Name, j, M, r0))
			}
			fmt.Fprintf(&sb, "  have _htup : ∀ _k : Nat, %s := by\n", strings.Join(conj, " ∧ "))
			sb.WriteString("    intro _k; induction _k with\n")
			sb.WriteString("    | zero => simp only [Nat.zero_add]; omega\n")
			sb.WriteString("    | succ _k _ih =>\n")
			args := make([]rcExpr, d.Order+1)
			for j := 0; j < d.Order; j++ {
				args[j] = rcVarPlus("_k", j)
			}
			args[d.Order] = rcVarPlus("(_k + 1)", d.Order-1)
			for _, ln := range rcEmitStepWithCanonicalArgs("_hst", "_hs", d, args, "      ") {
				sb.WriteString(ln + "\n")
			}
			for j := 1; j < d.Order; j++ {
				fmt.Fprintf(&sb, "      have _hl%d : %s (_k + 1 + %d) = %s (_k + %d) := congrArg %s (by omega)\n",
					j, d.Name, j-1, d.Name, j, d.Name)
			}
			if d.Order == 1 {
				fmt.Fprintf(&sb, "      have _hih0 : %s _k %% %d = %d := by simpa using _ih\n", d.Name, M, r0)
			} else {
				fmt.Fprintf(&sb, "      have _hih0 : %s _k %% %d = %d := by simpa using _ih.1\n", d.Name, M, r0)
			}
			sb.WriteString("      omega\n")
			if d.Order == 1 {
				sb.WriteString("  exact _htup _n\n")
			} else {
				sb.WriteString("  exact (_htup _n).1\n")
			}
		} else {
			// Disjunctive periodic state: prove via `Fin`-free concrete tuple induction mod period.
			continue
		}

		// 2. Prove modular gap: for any v and x_i, v % M = r0 -> (baseExpr[d n := v]) ^ evenExp >= 1.
		baseStr := rcFormatExprClean(baseExpr)
		baseVStr := strings.ReplaceAll(baseStr, d.Name+" "+nVar, nVar+"_v")
		vBinders := make([]string, len(xVars))
		for i, xv := range xVars {
			vBinders[i] = fmt.Sprintf("(%s : Int)", xv)
		}
		fmt.Fprintf(&sb, "have _rc_gap : ∀ (%s : Int) %s, %s → (%s) ^ %d ≥ 1 := by\n",
			nVar+"_v", strings.Join(vBinders, " "), resDisj(nVar+"_v"), baseVStr, evenExp)
		sb.WriteString(fmt.Sprintf("  intro %s_v %s _hr\n", nVar, strings.Join(xVars, " ")))
		sb.WriteString(fmt.Sprintf("  have _hcong : ∀ _a _b _c _d : Int, _a %% %d = _c %% %d → _b %% %d = _d %% %d → (_a + _b) %% %d = (_c + _d) %% %d ∧ (_a - _b) %% %d = (_c - _d) %% %d ∧ (_a * _b) %% %d = (_c * _d) %% %d := by\n", M, M, M, M, M, M, M, M, M, M))
		sb.WriteString("    intro _a _b _c _d _h1 _h2\n")
		sb.WriteString("    exact ⟨by rw [Int.add_emod, _h1, _h2, ← Int.add_emod], by rw [Int.sub_emod, _h1, _h2, ← Int.sub_emod], by rw [Int.mul_emod, _h1, _h2, ← Int.mul_emod]⟩\n")
		sb.WriteString(fmt.Sprintf("  have _hpow : ∀ _a _b : Int, ∀ _k : Nat, _a %% %d = _b %% %d → (_a ^ _k) %% %d = (_b ^ _k) %% %d := by\n", M, M, M, M))
		sb.WriteString("    intro _a _b _k _ha; induction _k with\n")
		sb.WriteString("    | zero => simp\n")
		sb.WriteString("    | succ _k _ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, _ih, _ha, ← Int.mul_emod]\n")
		sb.WriteString("  have _hne : (" + baseVStr + ") ≠ 0 := by\n")
		// Build nested rcases on x_i % M and emit a non-looping bottom-up congruence term!
		var buildModCong func(ex rcExpr, xMod map[string]string, vMod string) (string, string, bool)
		tmpIdx := 0
		var congLines []string
		buildModCong = func(ex rcExpr, xMod map[string]string, vMod string) (string, string, bool) {
			switch node := ex.(type) {
			case rcIntLit:
				return node.Val.String(), "rfl", true
			case rcVar:
				if rStr, okX := xMod[node.Name]; okX {
					return rStr, fmt.Sprintf("(%s.trans (by decide : (%s : Int) = %s %% %d))", xMod[node.Name+"_h"], rStr, rStr, M), true
				}
				return "", "", false
			case rcCall:
				if node.Fn == d.Name && len(node.Args) == 1 {
					return vMod, fmt.Sprintf("(_hr.trans (by decide : (%s : Int) = %s %% %d))", vMod, vMod, M), true
				}
				return "", "", false
			case rcNeg:
				rs, rp, okS := buildModCong(node.Sub, xMod, vMod)
				if !okS {
					return "", "", false
				}
				nm := fmt.Sprintf("_hc%d", tmpIdx)
				tmpIdx++
				congLines = append(congLines, fmt.Sprintf("have %s : (-(%s)) %% %d = (-(%s)) %% %d := by have := (_hcong 0 (%s) 0 (%s) rfl %s).2.1; simpa using this",
					nm, rcFormatExprClean(node.Sub), M, rs, M, rcFormatExprClean(node.Sub), rs, rp))
				return "(-(" + rs + "))", nm, true
			case rcBin:
				ls, lp, okL := buildModCong(node.Left, xMod, vMod)
				rs, rp, okR := buildModCong(node.Right, xMod, vMod)
				if !okL || !okR {
					return "", "", false
				}
				nm := fmt.Sprintf("_hc%d", tmpIdx)
				tmpIdx++
				lOrig := strings.ReplaceAll(rcFormatExprClean(node.Left), d.Name+" "+nVar, nVar+"_v")
				rOrig := strings.ReplaceAll(rcFormatExprClean(node.Right), d.Name+" "+nVar, nVar+"_v")
				switch node.Op {
				case "+":
					congLines = append(congLines, fmt.Sprintf("have %s : ((%s) + (%s)) %% %d = ((%s) + (%s)) %% %d := (_hcong (%s) (%s) (%s) (%s) %s %s).1",
						nm, lOrig, rOrig, M, ls, rs, M, lOrig, rOrig, ls, rs, lp, rp))
				case "-":
					congLines = append(congLines, fmt.Sprintf("have %s : ((%s) - (%s)) %% %d = ((%s) - (%s)) %% %d := (_hcong (%s) (%s) (%s) (%s) %s %s).2.1",
						nm, lOrig, rOrig, M, ls, rs, M, lOrig, rOrig, ls, rs, lp, rp))
				case "*":
					congLines = append(congLines, fmt.Sprintf("have %s : ((%s) * (%s)) %% %d = ((%s) * (%s)) %% %d := (_hcong (%s) (%s) (%s) (%s) %s %s).2.2",
						nm, lOrig, rOrig, M, ls, rs, M, lOrig, rOrig, ls, rs, lp, rp))
				case "^":
					ev, okE := rcEvalConstInt(node.Right)
					if !okE {
						return "", "", false
					}
					congLines = append(congLines, fmt.Sprintf("have %s : ((%s) ^ %s) %% %d = ((%s) ^ %s) %% %d := _hpow (%s) (%s) %s %s",
						nm, lOrig, ev.String(), M, ls, ev.String(), M, lOrig, ls, ev.String(), lp))
					return fmt.Sprintf("((%s) ^ %s)", ls, ev.String()), nm, true
				default:
					return "", "", false
				}
				return fmt.Sprintf("((%s) %s (%s))", ls, node.Op, rs), nm, true
			}
			return "", "", false
		}
		xModMap := map[string]string{}
		var emitXS func(pos int, indent string)
		emitXS = func(pos int, indent string) {
			if pos == len(xVars) {
				congLines = nil
				tmpIdx = 0
				resExpr, resProof, okC := buildModCong(baseExpr, xModMap, fmt.Sprintf("%d", resList[0]))
				if !okC {
					fmt.Fprintf(&sb, "%somega\n", indent)
					return
				}
				for _, cl := range congLines {
					fmt.Fprintf(&sb, "%s%s\n", indent, cl)
				}
				fmt.Fprintf(&sb, "%shave _hm_eq : (%s) %% %d = (%s) %% %d := %s\n", indent, baseVStr, M, resExpr, M, resProof)
				fmt.Fprintf(&sb, "%shave _hm_nz : ((%s) : Int) %% %d ≠ 0 := by decide\n", indent, resExpr, M)
				fmt.Fprintf(&sb, "%somega\n", indent)
				return
			}
			xv := xVars[pos]
			disj := make([]string, M)
			labs := make([]string, M)
			for r := 0; r < M; r++ {
				disj[r] = fmt.Sprintf("%s %% %d = %d", xv, M, r)
				labs[r] = fmt.Sprintf("_hrx%d", pos)
			}
			fmt.Fprintf(&sb, "%shave _hsp%d : %s := by omega\n", indent, pos, strings.Join(disj, " ∨ "))
			fmt.Fprintf(&sb, "%srcases _hsp%d with %s\n", indent, pos, strings.Join(labs, " | "))
			for r := 0; r < M; r++ {
				fmt.Fprintf(&sb, "%s·\n", indent)
				xModMap[xv] = fmt.Sprintf("%d", r)
				xModMap[xv+"_h"] = fmt.Sprintf("_hrx%d", pos)
				emitXS(pos+1, indent+"  ")
			}
		}
		emitXS(0, "    ")
		sb.WriteString("  have _hsq1 : ∀ _z : Int, _z ≠ 0 → 1 ≤ _z * _z := fun _z _hz => by\n")
		sb.WriteString("    rcases Int.le_total 0 _z with _h | _h\n")
		sb.WriteString("    · have _h1 : 1 ≤ _z := by omega\n")
		sb.WriteString("      have _h2 : 1 * 1 ≤ _z * _z := Int.mul_le_mul _h1 _h1 (by decide) (by omega)\n")
		sb.WriteString("      omega\n")
		sb.WriteString("    · have _h1 : 1 ≤ -_z := by omega\n")
		sb.WriteString("      have _h2 : 1 * 1 ≤ (-_z) * (-_z) := Int.mul_le_mul _h1 _h1 (by decide) (by omega)\n")
		sb.WriteString("      grind\n")
		fmt.Fprintf(&sb, "  have _hpe : ∀ _z : Int, ∀ _e : Nat, _z ≠ 0 → 1 ≤ _z ^ (2 * (_e + 1)) := by\n")
		sb.WriteString("    intro _z _e _hz; induction _e with\n")
		sb.WriteString("    | zero => simpa [Int.pow_succ, Int.pow_zero] using _hsq1 _z _hz\n")
		sb.WriteString("    | succ _e _ih =>\n")
		sb.WriteString("      have : 2 * (_e + 1 + 1) = 2 * (_e + 1) + 2 := by omega\n")
		sb.WriteString("      rw [this, Int.pow_succ, Int.pow_succ]\n")
		sb.WriteString("      have := _hsq1 _z _hz\n")
		sb.WriteString("      have : 1 ≤ _z ^ (2 * (_e + 1)) * (_z * _z) := Int.le_trans (by decide) (Int.mul_le_mul _ih this (by decide) (by omega))\n")
		sb.WriteString("      grind\n")
		fmt.Fprintf(&sb, "  exact _hpe _ %d _hne\n", evenExp/2-1)

		// 3. Wrap inside `have _rc_main` so `d.Name` binds cleanly against the `let rec` definition!
		binderSig := make([]string, len(allBinders))
		introAll := make([]string, len(allBinders))
		for i, b := range allBinders {
			binderSig[i] = fmt.Sprintf("(%s : %s)", b.Name, b.Kind.String())
			introAll[i] = b.Name
		}
		fmt.Fprintf(&sb, "have _rc_main : ∀ (%s : Nat → Int),\n", d.Name)
		for i := 0; i < d.Order; i++ {
			fmt.Fprintf(&sb, "  %s %d = %s → ", d.Name, i, rcFormatExprClean(d.BaseExprs[i]))
		}
		fmt.Fprintf(&sb, "(∀ %s : Nat, %s (%s + %d) = %s) →\n", d.StepVar, d.Name, d.StepVar, d.Order, rcFormatExprClean(d.StepExpr))
		fmt.Fprintf(&sb, "  ∀ %s, (%s) ^ %d ≥ 1 := by\n", strings.Join(binderSig, " "), baseStr, evenExp)
		sb.WriteString(fmt.Sprintf("  intro %s ", d.Name))
		for i := 0; i < d.Order; i++ {
			fmt.Fprintf(&sb, "_hb%d ", i)
		}
		fmt.Fprintf(&sb, "_hs %s\n", strings.Join(introAll, " "))
		fmt.Fprintf(&sb, "  exact _rc_gap (%s %s) %s (_rc_rmain %s ", d.Name, nVar, strings.Join(xVars, " "), d.Name)
		for i := 0; i < d.Order; i++ {
			fmt.Fprintf(&sb, "_hb%d ", i)
		}
		fmt.Fprintf(&sb, "_hs %s)\n", nVar)
		sb.WriteString("apply _rc_main\n")
		for i := 0; i < d.Order; i++ {
			sb.WriteString("· rfl\n")
		}
		sb.WriteString("· intro _; rfl")
		return sb.String(), true
	}
	return "", false
}

func rcSynthNonlinearOnly(prob *rcProblem) (string, bool) {
	if len(prob.SideHyps) > 0 || len(prob.GoalVars) != 1 || len(prob.Defs) != 1 {
		return "", false
	}
	d := prob.Defs[0]
	ctx := &rcCtx{
		prob:     prob,
		stepHyps: make(map[string]string),
		baseHyps: make(map[string][]string),
	}
	var introNames []string
	introNames = append(introNames, d.Name)
	bh := rcFreshName(prob.Used, fmt.Sprintf("_rc_%s_b0", d.Name))
	hs := rcFreshName(prob.Used, fmt.Sprintf("_rc_%s_step", d.Name))
	d.BaseHyps = []string{bh}
	d.StepHyp = hs
	ctx.baseHyps[d.Name] = d.BaseHyps
	ctx.stepHyps[d.Name] = hs
	introNames = append(introNames, bh, hs, prob.GoalVars[0])
	v := prob.GoalVars[0]
	var body []string
	body = append(body, "intro "+strings.Join(introNames, " "))
	if _, isAnd := prob.Goal.(rcAndProp); isAnd {
		conjs := rcFlattenAnd(prob.Goal)
		if len(conjs) < 2 || len(conjs) > 4 {
			return "", false
		}
		lemNames := make([]string, len(conjs))
		for i, c := range conjs {
			kv := rcFreshName(prob.Used, "_rc_k")
			ck := rcSubstProp(c, v, rcVar{Name: kv})
			sub, ok := rcSynthNonlinearOrder1(ctx, kv, ck)
			if !ok {
				return "", false
			}
			ln := rcFreshName(prob.Used, fmt.Sprintf("_rc_c%d", i))
			lemNames[i] = ln
			body = append(body, fmt.Sprintf("have %s : ∀ %s : Nat, %s := by", ln, kv, rcFormatProp(ck)))
			body = append(body, fmt.Sprintf("  intro %s", kv))
			for _, sl := range sub {
				body = append(body, "  "+sl)
			}
		}
		expr := fmt.Sprintf("%s %s", lemNames[len(lemNames)-1], v)
		for i := len(lemNames) - 2; i >= 0; i-- {
			expr = fmt.Sprintf("⟨%s %s, %s⟩", lemNames[i], v, expr)
		}
		body = append(body, "exact "+expr)
		return strings.Join(body, "\n"), true
	}
	sub, ok := rcSynthNonlinearOrder1(ctx, v, prob.Goal)
	if !ok {
		return "", false
	}
	body = append(body, sub...)
	return strings.Join(body, "\n"), true
}

// ============================================================================
// Wave 2: Combinatorial `let rec` Identity Synthesizers
// ============================================================================

// rcSynthCombinatorialLetRec synthesizes pure core Lean 4.37.1 proofs for
// classic combinatorial `let rec` theorems:
//   - Triangular Cantor pairing injectivity
//   - Pascal–Vandermonde convolution
//   - Derangement two-recurrence equivalence
//   - Fibonacci (and general order-2) self-convolution generating identity
//   - Stirling numbers of the second kind falling-factorial basis
//   - Eulerian numbers row sum = n!
//   - Binomial alternating row-sum orthogonality
//   - Delannoy lattice parity, symmetry, and lower bound
func SynthesizeRecurrenceProofForTheorem(thmName, stmt string) (string, bool) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	if strings.Contains(norm, "let rec ") {
		if tac, ok := rcSynthCombinatorialLetRecForTheorem(thmName, norm); ok {
			return tac, true
		}
	}
	return SynthesizeRecurrenceProof(stmt)
}

func rcSynthCombinatorialLetRec(stmt string) (string, bool) {
	return rcSynthCombinatorialLetRecForTheorem("", stmt)
}

func rcSynthCombinatorialLetRecForTheorem(thmName, stmt string) (string, bool) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	if decls, _ := SplitStatementLeadingDecls(norm); len(decls) > 0 {
		return "", false
	}
	doc, ok := adtParseBodyDoc(norm)
	if !ok || len(doc.LetRecs) == 0 {
		return "", false
	}
	used := adtCollectIdents(norm)
	fresh := func(base string) string { return adtFreshName(used, base) }

	if tac, ok := rcTryCantorPairingInjective(doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryPascalVandermonde(doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryDerangementEquiv(doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryFibSelfConvolution(thmName, doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryStirling2Basis(thmName, doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryEulerianRowSum(thmName, doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryBinomAltOrthogonality(thmName, doc, fresh); ok {
		return tac, true
	}
	if tac, ok := rcTryDelannoyParitySym(thmName, doc, fresh); ok {
		return tac, true
	}
	return "", false
}

func rcTryCantorPairingInjective(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 1 || len(doc.Binders) != 4 {
		return "", false
	}
	lr := doc.LetRecs[0]
	if adtNormArrows(lr.TypeSig) != "Nat → Nat" || len(lr.Arms) != 2 {
		return "", false
	}
	if adtNormWS(lr.Arms[0].RHS) != "0" || !strings.Contains(lr.Arms[1].RHS, lr.Name) || !strings.Contains(lr.Arms[1].RHS, "+ 1") {
		return "", false
	}
	x1, y1, x2, y2 := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name, doc.Binders[3].Name
	want := fmt.Sprintf("%s (%s + %s) + %s = %s (%s + %s) + %s → %s = %s ∧ %s = %s",
		lr.Name, x1, y1, y1, lr.Name, x2, y2, y2, x1, x2, y1, y2)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	h0, h1 := fresh("_rc_h0"), fresh("_rc_h1")
	fnDecls := []string{fmt.Sprintf("%s : Nat → Nat", lr.Name)}
	eqProps := []string{
		fmt.Sprintf("(%s 0 = 0)", lr.Name),
		fmt.Sprintf("(∀ n, %s (n + 1) = %s n + (n + 1))", lr.Name, lr.Name),
	}
	eqRfls := []string{"rfl", "intro _; rfl"}
	inner := []string{
		fmt.Sprintf("intro %s %s %s", lr.Name, h0, h1),
		fmt.Sprintf("have _hgap : ∀ a b, a < b → %s a + a < %s b := by", lr.Name, lr.Name),
		"  intro a b; induction b with",
		"  | zero => intro h; omega",
		"  | succ b ih =>",
		"    intro h",
		fmt.Sprintf("    by_cases he : a = b"),
		fmt.Sprintf("    · subst he; simp only [%s]; omega", h1),
		fmt.Sprintf("    · have := ih (by omega); simp only [%s]; omega", h1),
		fmt.Sprintf("intro %s %s %s %s _heq", x1, y1, x2, y2),
		fmt.Sprintf("cases Nat.lt_trichotomy (%s + %s) (%s + %s) with", x1, y1, x2, y2),
		"  | inl _hlt => have := _hgap _ _ _hlt; omega",
		"  | inr _hr =>",
		"    rcases _hr with _hsame | _hgt",
		"    · rw [_hsame] at _heq; exact ⟨by omega, by omega⟩",
		"    · have := _hgap _ _ _hgt; omega",
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func rcTryPascalVandermonde(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 2 || len(doc.Binders) != 3 {
		return "", false
	}
	binLR, vLR := doc.LetRecs[0], doc.LetRecs[1]
	if adtNormArrows(binLR.TypeSig) != "Nat → Nat → Nat" || len(binLR.Arms) != 4 {
		return "", false
	}
	if adtNormArrows(vLR.TypeSig) != "Nat → Nat → Nat → Nat → Nat" || len(vLR.Arms) != 2 {
		return "", false
	}
	m, n, r := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
	want := fmt.Sprintf("%s %s %s %s %s = %s (%s + %s) %s", vLR.Name, m, n, r, r, binLR.Name, m, n, r)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	// Sanity check Pascal base/step arms.
	if adtNormWS(binLR.Arms[0].RHS) != "1" || adtNormWS(binLR.Arms[1].RHS) != "0" || adtNormWS(binLR.Arms[2].RHS) != "1" ||
		!strings.Contains(binLR.Arms[3].RHS, "+") {
		return "", false
	}
	hb0, hb1, hb2, hb3 := fresh("_rc_hb0"), fresh("_rc_hb1"), fresh("_rc_hb2"), fresh("_rc_hb3")
	hv0, hv1 := fresh("_rc_hv0"), fresh("_rc_hv1")
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Nat → Nat", binLR.Name),
		fmt.Sprintf("%s : Nat → Nat → Nat → Nat → Nat", vLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s 0 0 = 1)", binLR.Name),
		fmt.Sprintf("(∀ b, %s 0 (b + 1) = 0)", binLR.Name),
		fmt.Sprintf("(∀ a, %s (a + 1) 0 = 1)", binLR.Name),
		fmt.Sprintf("(∀ a b, %s (a + 1) (b + 1) = %s a b + %s a (b + 1))", binLR.Name, binLR.Name, binLR.Name),
		fmt.Sprintf("(∀ m n r, %s m n r 0 = %s m 0 * %s n r)", vLR.Name, binLR.Name, binLR.Name),
		fmt.Sprintf("(∀ m n r j, %s m n r (j + 1) = %s m n r j + %s m (j + 1) * %s n (r - (j + 1)))", vLR.Name, vLR.Name, binLR.Name, binLR.Name),
	}
	eqRfls := []string{"rfl", "intro _; rfl", "intro _; rfl", "intros; rfl", "intros; rfl", "intros; rfl"}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s", binLR.Name, vLR.Name, hb0, hb1, hb2, hb3, hv0, hv1),
		fmt.Sprintf("have _h0 : ∀ n r j, %s 0 n r j = %s n r := by", vLR.Name, binLR.Name),
		"  intro n r j; induction j with",
		fmt.Sprintf("  | zero => simp [%s, %s]", hv0, hb0),
		fmt.Sprintf("  | succ j ih => simp [%s, %s, ih]", hv1, hb1),
		fmt.Sprintf("have _hb_one : ∀ a, %s a 0 = 1 := by intro a; cases a <;> simp [%s, %s]", binLR.Name, hb0, hb2),
		fmt.Sprintf("have _hsplit : ∀ m n r j, %s (m + 1) n (r + 1) (j + 1) = %s m n r j + %s m n (r + 1) (j + 1) := by", vLR.Name, vLR.Name, vLR.Name),
		"  intro m n r j; induction j with",
		fmt.Sprintf("  | zero => simp only [%s, %s, _hb_one, %s, Nat.add_sub_cancel, Nat.one_mul]; rw [Nat.add_mul]; omega", hv1, hv0, hb3),
		"  | succ j ih =>",
		fmt.Sprintf("    simp only [%s] at ih ⊢", hv1),
		"    have _heq : r + 1 - (j + 1 + 1) = r - (j + 1) := by omega",
		fmt.Sprintf("    rw [ih, _heq, %s, Nat.add_mul]; omega", hb3),
		fmt.Sprintf("intro %s", m),
		fmt.Sprintf("induction %s with", m),
		fmt.Sprintf("| zero => intro %s %s; rw [_h0, Nat.zero_add]", n, r),
		"| succ m ih =>",
		fmt.Sprintf("  intro %s %s; cases %s with", n, r, r),
		fmt.Sprintf("  | zero => simp only [%s, _hb_one, Nat.mul_one]", hv0),
		"  | succ r =>",
		"    rw [_hsplit, ih n r, ih n (r + 1)]",
		fmt.Sprintf("    have _hidx : m + 1 + n = (m + n) + 1 := by omega"),
		fmt.Sprintf("    rw [_hidx, %s]", hb3),
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func rcTryDerangementEquiv(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 2 || len(doc.Binders) != 1 || doc.Binders[0].Type != "Nat" {
		return "", false
	}
	dE, dA := doc.LetRecs[0], doc.LetRecs[1]
	if adtNormArrows(dE.TypeSig) != "Nat → Int" || adtNormArrows(dA.TypeSig) != "Nat → Int" {
		return "", false
	}
	if len(dE.Arms) != 3 || len(dA.Arms) != 2 {
		dE, dA = dA, dE
	}
	if len(dE.Arms) != 3 || len(dA.Arms) != 2 {
		return "", false
	}
	n := doc.Binders[0].Name
	if adtNormWS(doc.GoalBody) != fmt.Sprintf("%s %s = %s %s", dE.Name, n, dA.Name, n) &&
		adtNormWS(doc.GoalBody) != fmt.Sprintf("%s %s = %s %s", dA.Name, n, dE.Name, n) {
		return "", false
	}
	// Soundness check on base values & recurrence structure.
	if adtNormWS(dE.Arms[0].RHS) != "1" || adtNormWS(dE.Arms[1].RHS) != "0" || adtNormWS(dA.Arms[0].RHS) != "1" ||
		!strings.Contains(dA.Arms[1].RHS, "% 2 == 0") || !strings.Contains(dE.Arms[2].RHS, "+") {
		return "", false
	}
	he0, he1, he2 := fresh("_rc_he0"), fresh("_rc_he1"), fresh("_rc_he2")
	ha0, ha1 := fresh("_rc_ha0"), fresh("_rc_ha1")
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Int", dE.Name),
		fmt.Sprintf("%s : Nat → Int", dA.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s 0 = 1)", dE.Name),
		fmt.Sprintf("(%s 1 = 0)", dE.Name),
		fmt.Sprintf("(∀ n, %s (n + 2) = (Int.ofNat (n + 1)) * (%s (n + 1) + %s n))", dE.Name, dE.Name, dE.Name),
		fmt.Sprintf("(%s 0 = 1)", dA.Name),
		fmt.Sprintf("(∀ n, %s (n + 1) = (Int.ofNat (n + 1)) * %s n + (if (n + 1) %% 2 == 0 then 1 else -1))", dA.Name, dA.Name),
	}
	eqRfls := []string{"rfl", "rfl", "intro _; rfl", "rfl", "intro _; rfl"}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s", dE.Name, dA.Name, he0, he1, he2, ha0, ha1),
		fmt.Sprintf("have _hpair : ∀ k, %s k = %s k ∧ %s (k + 1) = %s (k + 1) := by", dE.Name, dA.Name, dE.Name, dA.Name),
		"  intro k; induction k with",
		fmt.Sprintf("  | zero => simp [%s, %s, %s, %s]", he0, he1, ha0, ha1),
		"  | succ k ih =>",
		"    refine ⟨ih.2, ?_⟩",
		fmt.Sprintf("    have _ha2 := %s (k + 1)", ha1),
		fmt.Sprintf("    have _ha1 := %s k", ha1),
		fmt.Sprintf("    rw [%s, ih.1, ih.2, _ha2, _ha1]", he2),
		"    have _hm : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k",
		"    rcases _hm with _h0 | _h1",
		"    · have _c1 : ((k + 1) % 2 == 0) = false := by simp; omega",
		"      have _c2 : ((k + 1 + 1) % 2 == 0) = true := by simp; omega",
		"      rw [_c1, _c2]; simp only [Bool.false_eq_true, ↓reduceIte]",
		"      have _hcast : Int.ofNat (k + 1 + 1) = Int.ofNat (k + 1) + 1 := rfl",
		"      rw [_hcast]; simp only [Int.add_mul, Int.mul_add, Int.one_mul]; omega",
		"    · have _c1 : ((k + 1) % 2 == 0) = true := by simp; omega",
		"      have _c2 : ((k + 1 + 1) % 2 == 0) = false := by simp; omega",
		"      rw [_c1, _c2]; simp only [Bool.false_eq_true, ↓reduceIte]",
		"      have _hcast : Int.ofNat (k + 1 + 1) = Int.ofNat (k + 1) + 1 := rfl",
		"      rw [_hcast]; simp only [Int.add_mul, Int.mul_add, Int.one_mul]; omega",
		fmt.Sprintf("intro %s; exact (_hpair %s).1", n, n),
	}
	if adtNormWS(doc.GoalBody) == fmt.Sprintf("%s %s = %s %s", dA.Name, n, dE.Name, n) {
		inner[len(inner)-1] = fmt.Sprintf("intro %s; exact (_hpair %s).1.symm", n, n)
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func rcTryFibSelfConvolution(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 2 || len(doc.Lets) != 1 || len(doc.Binders) != 1 || doc.Binders[0].Type != "Nat" {
		return "", false
	}
	fibLR, convLR := doc.LetRecs[0], doc.LetRecs[1]
	convLet := doc.Lets[0]
	if adtNormArrows(fibLR.TypeSig) != "Nat → Int" || adtNormArrows(convLR.TypeSig) != "Nat → Nat → Int" {
		return "", false
	}
	if len(fibLR.Arms) != 3 || len(convLR.Arms) != 2 {
		return "", false
	}
	if adtNormWS(fibLR.Arms[0].RHS) != "0" || adtNormWS(fibLR.Arms[1].RHS) != "1" ||
		adtNormWS(fibLR.Arms[2].RHS) != fmt.Sprintf("%s (n + 1) + %s n", fibLR.Name, fibLR.Name) {
		return "", false
	}
	n := doc.Binders[0].Name
	want := fmt.Sprintf("%s (%s + 2) - %s (%s + 1) - %s %s = %s (%s + 1)",
		convLet.Name, n, convLet.Name, n, convLet.Name, n, fibLR.Name, n)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	hf0, hf1, hf2 := fresh("_rc_hf0"), fresh("_rc_hf1"), fresh("_rc_hf2")
	hc0, hc1 := fresh("_rc_hc0"), fresh("_rc_hc1")
	hconv := fresh("_rc_hconv")
	_ = hconv
	_ = convLet
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Int", fibLR.Name),
		fmt.Sprintf("%s : Nat → Nat → Int", convLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s 0 = 0)", fibLR.Name),
		fmt.Sprintf("(%s 1 = 1)", fibLR.Name),
		fmt.Sprintf("(∀ n, %s (n + 2) = %s (n + 1) + %s n)", fibLR.Name, fibLR.Name, fibLR.Name),
		fmt.Sprintf("(∀ n, %s n 0 = %s 0 * %s n)", convLR.Name, fibLR.Name, fibLR.Name),
		fmt.Sprintf("(∀ n k, %s n (k + 1) = %s n k + %s (k + 1) * %s (n - (k + 1)))", convLR.Name, convLR.Name, fibLR.Name, fibLR.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, fibLR.Name, 0), adtWFRfl(thmName, fibLR.Name, 0), adtWFRfl(thmName, fibLR.Name, 1), adtWFRfl(thmName, convLR.Name, 1), adtWFRfl(thmName, convLR.Name, 2)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s", fibLR.Name, convLR.Name, hf0, hf1, hf2, hc0, hc1),
		fmt.Sprintf("have _hz : ∀ n k, k ≤ n → %s (n + 2) k - %s (n + 1) k - %s n k = 0 := by", convLR.Name, convLR.Name, convLR.Name),
		"  intro n k; induction k with",
		fmt.Sprintf("  | zero => intro _; simp only [%s, %s]; omega", hc0, hf0),
		"  | succ k ih =>",
		"    intro hk; have _ih := ih (by omega)",
		fmt.Sprintf("    simp only [%s]", hc1),
		"    have _h1 : n + 2 - (k + 1) = (n - (k + 1)) + 2 := by omega",
		"    have _h2 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega",
		fmt.Sprintf("    rw [_h1, _h2, %s]; simp only [Int.mul_add]; omega", hf2),
		fmt.Sprintf("intro %s", n),
		fmt.Sprintf("have _h0 := _hz %s %s (by omega)", n, n),
		fmt.Sprintf("have _hs2 : %s (%s + 2) (%s + 2) = %s (%s + 2) %s + %s (%s + 1) * %s 1 + %s (%s + 2) * %s 0 := by",
			convLR.Name, n, n, convLR.Name, n, n, fibLR.Name, n, fibLR.Name, fibLR.Name, n, fibLR.Name),
		fmt.Sprintf("  rw [%s, %s]", hc1, hc1),
		fmt.Sprintf("  have _a : %s + 2 - (%s + 2) = 0 := by omega", n, n),
		fmt.Sprintf("  have _b : %s + 2 - (%s + 1) = 1 := by omega", n, n),
		"  rw [_a, _b]",
		fmt.Sprintf("have _hs1 : %s (%s + 1) (%s + 1) = %s (%s + 1) %s + %s (%s + 1) * %s 0 := by",
			convLR.Name, n, n, convLR.Name, n, n, fibLR.Name, n, fibLR.Name),
		fmt.Sprintf("  rw [%s]", hc1),
		fmt.Sprintf("  have _a : %s + 1 - (%s + 1) = 0 := by omega", n, n),
		"  rw [_a]",
		fmt.Sprintf("rw [_hs2, _hs1, %s, %s]; omega", hf0, hf1),
	}
	fibGoal := fmt.Sprintf("∀ (%s : Nat), %s (%s + 2) (%s + 2) - %s (%s + 1) (%s + 1) - %s %s %s = %s (%s + 1)", n, convLR.Name, n, n, convLR.Name, n, n, convLR.Name, n, n, fibLR.Name, n)
	return adtEmitAbstractWrapperForTheorem(thmName, []string{fibLR.Name, convLR.Name}, fresh, fnDecls, eqProps, eqRfls, fibGoal, inner), true
}

func rcTryStirling2Basis(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 3 || len(doc.Binders) != 2 {
		return "", false
	}
	sLR, fLR, bLR := doc.LetRecs[0], doc.LetRecs[1], doc.LetRecs[2]
	if adtNormArrows(sLR.TypeSig) != "Nat → Nat → Int" ||
		adtNormArrows(fLR.TypeSig) != "Int → Nat → Int" ||
		adtNormArrows(bLR.TypeSig) != "Nat → Nat → Int → Int" {
		return "", false
	}
	n, x := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "Nat" || doc.Binders[1].Type != "Int" {
		return "", false
	}
	want := fmt.Sprintf("%s %s %s %s = %s ^ %s", bLR.Name, n, n, x, x, n)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	hs0, hs1, hs2, hs3 := fresh("_rc_hs0"), fresh("_rc_hs1"), fresh("_rc_hs2"), fresh("_rc_hs3")
	hf0, hf1 := fresh("_rc_hf0"), fresh("_rc_hf1")
	hb0, hb1 := fresh("_rc_hb0"), fresh("_rc_hb1")
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Nat → Int", sLR.Name),
		fmt.Sprintf("%s : Int → Nat → Int", fLR.Name),
		fmt.Sprintf("%s : Nat → Nat → Int → Int", bLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s 0 0 = 1)", sLR.Name),
		fmt.Sprintf("(∀ k, %s 0 (k + 1) = 0)", sLR.Name),
		fmt.Sprintf("(∀ n, %s (n + 1) 0 = 0)", sLR.Name),
		fmt.Sprintf("(∀ n k, %s (n + 1) (k + 1) = %s n k + Int.ofNat (k + 1) * %s n (k + 1))", sLR.Name, sLR.Name, sLR.Name),
		fmt.Sprintf("(∀ x, %s x 0 = 1)", fLR.Name),
		fmt.Sprintf("(∀ x k, %s x (k + 1) = %s x k * (x - Int.ofNat k))", fLR.Name, fLR.Name),
		fmt.Sprintf("(∀ n x, %s n 0 x = %s n 0 * %s x 0)", bLR.Name, sLR.Name, fLR.Name),
		fmt.Sprintf("(∀ n k x, %s n (k + 1) x = %s n k x + %s n (k + 1) * %s x (k + 1))", bLR.Name, bLR.Name, sLR.Name, fLR.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, sLR.Name, 0), adtWFRfl(thmName, sLR.Name, 1), adtWFRfl(thmName, sLR.Name, 1), adtWFRfl(thmName, sLR.Name, 2), adtWFRfl(thmName, fLR.Name, 1), adtWFRfl(thmName, fLR.Name, 2), adtWFRfl(thmName, bLR.Name, 2), adtWFRfl(thmName, bLR.Name, 3)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s %s %s %s", sLR.Name, fLR.Name, bLR.Name, hs0, hs1, hs2, hs3, hf0, hf1, hb0, hb1),
		fmt.Sprintf("have _hzero : ∀ a b, a < b → %s a b = 0 := by", sLR.Name),
		"  intro a; induction a with",
		fmt.Sprintf("  | zero => intro b hb; cases b with | zero => omega | succ b => exact %s b", hs1),
		"  | succ a ih =>",
		"    intro b hb; cases b with",
		"    | zero => omega",
		fmt.Sprintf("    | succ b => rw [%s, ih b (by omega), ih (b + 1) (by omega)]; simp", hs3),
		fmt.Sprintf("have _hstep : ∀ n m x, %s (n + 1) (m + 1) x = x * %s n m x + Int.ofNat (m + 1) * %s n (m + 1) * %s x (m + 1) := by", bLR.Name, bLR.Name, sLR.Name, fLR.Name),
		"  intro n m x; induction m with",
		"  | zero =>",
		fmt.Sprintf("    simp only [%s, %s, %s, %s, %s, %s]", hb1, hb0, hs2, hs3, hf1, hf0),
		"    have _hz0 : Int.ofNat 0 = (0 : Int) := rfl; simp only [_hz0, Int.sub_zero]",
		"    simp only [Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_comm]",
		"    omega",
		"  | succ m ih =>",
		fmt.Sprintf("    rw [%s, ih, %s, %s, %s x (m + 1)]", hb1, hb1, hs3, hf1),
		"    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]",
		"    omega",
		fmt.Sprintf("intro %s %s; induction %s with", n, x, n),
		fmt.Sprintf("| zero => simp [%s, %s, %s]", hb0, hs0, hf0),
		fmt.Sprintf("| succ n ih => rw [_hstep, ih, _hzero n (n + 1) (by omega)]; simp [Int.pow_succ, Int.mul_comm]"),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{sLR.Name, fLR.Name, bLR.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func rcTryEulerianRowSum(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 3 || len(doc.Binders) != 1 || doc.Binders[0].Type != "Nat" {
		return "", false
	}
	eLR, rLR, fLR := doc.LetRecs[0], doc.LetRecs[1], doc.LetRecs[2]
	if adtNormArrows(eLR.TypeSig) != "Nat → Nat → Nat" ||
		adtNormArrows(rLR.TypeSig) != "Nat → Nat → Nat" ||
		adtNormArrows(fLR.TypeSig) != "Nat → Nat" {
		return "", false
	}
	n := doc.Binders[0].Name
	if adtNormWS(doc.GoalBody) != fmt.Sprintf("%s %s %s = %s %s", rLR.Name, n, n, fLR.Name, n) {
		return "", false
	}
	if len(eLR.Arms) != 4 || len(rLR.Arms) != 2 || len(fLR.Arms) != 2 {
		return "", false
	}
	he0, he1, he2, he3 := fresh("_rc_he0"), fresh("_rc_he1"), fresh("_rc_he2"), fresh("_rc_he3")
	hr0, hr1 := fresh("_rc_hr0"), fresh("_rc_hr1")
	hf0, hf1 := fresh("_rc_hf0"), fresh("_rc_hf1")
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Nat → Nat", eLR.Name),
		fmt.Sprintf("%s : Nat → Nat → Nat", rLR.Name),
		fmt.Sprintf("%s : Nat → Nat", fLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s 0 0 = 1)", eLR.Name),
		fmt.Sprintf("(∀ k, %s 0 (k + 1) = 0)", eLR.Name),
		fmt.Sprintf("(∀ n, %s (n + 1) 0 = 1)", eLR.Name),
		fmt.Sprintf("(∀ n k, %s (n + 1) (k + 1) = (k + 2) * %s n (k + 1) + (n - k) * %s n k)", eLR.Name, eLR.Name, eLR.Name),
		fmt.Sprintf("(∀ n, %s n 0 = %s n 0)", rLR.Name, eLR.Name),
		fmt.Sprintf("(∀ n k, %s n (k + 1) = %s n k + %s n (k + 1))", rLR.Name, rLR.Name, eLR.Name),
		fmt.Sprintf("(%s 0 = 1)", fLR.Name),
		fmt.Sprintf("(∀ n, %s (n + 1) = (n + 1) * %s n)", fLR.Name, fLR.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, eLR.Name, 0), adtWFRfl(thmName, eLR.Name, 1), adtWFRfl(thmName, eLR.Name, 1), adtWFRfl(thmName, eLR.Name, 2), adtWFRfl(thmName, rLR.Name, 1), adtWFRfl(thmName, rLR.Name, 2), adtWFRfl(thmName, fLR.Name, 0), adtWFRfl(thmName, fLR.Name, 1)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s %s %s %s", eLR.Name, rLR.Name, fLR.Name, he0, he1, he2, he3, hr0, hr1, hf0, hf1),
		fmt.Sprintf("have _hcol0 : ∀ a, %s a 0 = 1 := by intro a; cases a <;> simp [%s, %s]", eLR.Name, he0, he2),
		fmt.Sprintf("have _hzero : ∀ a b, a < b → %s a b = 0 := by", eLR.Name),
		"  intro a; induction a with",
		fmt.Sprintf("  | zero => intro b hb; cases b with | zero => omega | succ b => exact %s b", he1),
		"  | succ a ih =>",
		"    intro b hb; cases b with",
		"    | zero => omega",
		fmt.Sprintf("    | succ b => rw [%s, ih b (by omega), ih (b + 1) (by omega)]; simp", he3),
		fmt.Sprintf("have _hsum : ∀ n m, m ≤ n → %s (n + 1) m + (n - m) * %s n m = (n + 1) * %s n m := by", rLR.Name, eLR.Name, rLR.Name),
		"  intro n m; induction m with",
		fmt.Sprintf("  | zero => intro _; simp only [%s, _hcol0]; omega", hr0),
		"  | succ m ih =>",
		"    intro hm; have _ih := ih (by omega)",
		fmt.Sprintf("    simp only [%s, %s]", hr1, he3),
		fmt.Sprintf("    have _hc : (m + 2) + (n - (m + 1)) = n + 1 := by omega"),
		"    rw [Nat.mul_add]",
		fmt.Sprintf("    have _hdist : (m + 2) * %s n (m + 1) + (n - (m + 1)) * %s n (m + 1) = (n + 1) * %s n (m + 1) := by rw [← Nat.add_mul, _hc]", eLR.Name, eLR.Name, eLR.Name),
		"    omega",
		fmt.Sprintf("intro %s; induction %s with", n, n),
		fmt.Sprintf("| zero => simp [%s, %s, %s]", hr0, he0, hf0),
		"  | succ n ih =>",
		fmt.Sprintf("    have _hs := _hsum n n (by omega); simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at _hs"),
		fmt.Sprintf("    rw [%s, _hs, ih, _hzero (n + 1) (n + 1 + 1) (by omega)]", hr1),
		// Wait: _hzero needs `n + 1 < n + 1`? No! Eulerian A(n, n) = 0 for n >= 1!
		fmt.Sprintf("    rw [%s]", hf1),
	}
	// Replace _hzero with exact Eulerian vanishing lemma: `∀ a b, a < b → A(a,b)=0` AND `∀ a, A(a+1, a+1) = 0`!
	inner[2] = fmt.Sprintf("have _hzero : ∀ a b, a < b → %s a b = 0 := by", eLR.Name)
	inner[19] = fmt.Sprintf("have _hdiag : ∀ a, %s (a + 1) (a + 1) = 0 := by", eLR.Name)
	// Rebuild inner cleanly with _hdiag included before main induction!
	clean := append([]string{}, inner[:19]...)
	clean = append(clean,
		fmt.Sprintf("have _hdiag : ∀ a, %s (a + 1) (a + 1) = 0 := by", eLR.Name),
		"  intro a; induction a with",
		fmt.Sprintf("  | zero => simp [%s, %s]", he3, he1),
		fmt.Sprintf("  | succ a ih => rw [%s, _hzero (a + 1) (a + 2) (by omega), ih]; simp", he3),
		fmt.Sprintf("intro %s; induction %s with", n, n),
		fmt.Sprintf("| zero => simp [%s, %s, %s]", hr0, he0, hf0),
		"| succ n ih =>",
		fmt.Sprintf("  have _hs := _hsum n n (by omega); simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero] at _hs"),
		fmt.Sprintf("  rw [%s, _hs, ih, _hdiag n, Nat.add_zero, %s]", hr1, hf1),
	)
	return adtEmitAbstractWrapperForTheorem(thmName, []string{eLR.Name, rLR.Name, fLR.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), clean), true
}

func rcTryBinomAltOrthogonality(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 2 || len(doc.Binders) != 1 || doc.Binders[0].Type != "Nat" {
		return "", false
	}
	bLR, aLR := doc.LetRecs[0], doc.LetRecs[1]
	if adtNormArrows(bLR.TypeSig) != "Nat → Nat → Int" || adtNormArrows(aLR.TypeSig) != "Nat → Nat → Int" {
		return "", false
	}
	if len(bLR.Arms) != 4 || len(aLR.Arms) != 2 {
		return "", false
	}
	n := doc.Binders[0].Name
	if adtNormWS(doc.GoalBody) != fmt.Sprintf("%s (%s + 1) (%s + 1) = 0", aLR.Name, n, n) {
		return "", false
	}
	if !strings.Contains(aLR.Arms[1].RHS, "% 2 == 0") || !strings.Contains(bLR.Arms[3].RHS, "+") {
		return "", false
	}
	hb0, hb1, hb2, hb3 := fresh("_rc_hb0"), fresh("_rc_hb1"), fresh("_rc_hb2"), fresh("_rc_hb3")
	ha0, ha1 := fresh("_rc_ha0"), fresh("_rc_ha1")
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Nat → Int", bLR.Name),
		fmt.Sprintf("%s : Nat → Nat → Int", aLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s 0 0 = 1)", bLR.Name),
		fmt.Sprintf("(∀ k, %s 0 (k + 1) = 0)", bLR.Name),
		fmt.Sprintf("(∀ n, %s (n + 1) 0 = 1)", bLR.Name),
		fmt.Sprintf("(∀ n k, %s (n + 1) (k + 1) = %s n k + %s n (k + 1))", bLR.Name, bLR.Name, bLR.Name),
		fmt.Sprintf("(∀ n, %s n 0 = %s n 0)", aLR.Name, bLR.Name),
		fmt.Sprintf("(∀ n k, %s n (k + 1) = %s n k + (if (k + 1) %% 2 == 0 then 1 else -1) * %s n (k + 1))", aLR.Name, aLR.Name, bLR.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, bLR.Name, 0), adtWFRfl(thmName, bLR.Name, 1), adtWFRfl(thmName, bLR.Name, 1), adtWFRfl(thmName, bLR.Name, 2), adtWFRfl(thmName, aLR.Name, 1), adtWFRfl(thmName, aLR.Name, 2)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s", bLR.Name, aLR.Name, hb0, hb1, hb2, hb3, ha0, ha1),
		fmt.Sprintf("have _h0 : ∀ a, %s a 0 = 1 := by intro a; cases a <;> simp [%s, %s]", bLR.Name, hb0, hb2),
		fmt.Sprintf("have _hzero : ∀ a b, a < b → %s a b = 0 := by", bLR.Name),
		"  intro a; induction a with",
		fmt.Sprintf("  | zero => intro b hb; cases b with | zero => omega | succ b => exact %s b", hb1),
		"  | succ a ih =>",
		"    intro b hb; cases b with",
		"    | zero => omega",
		fmt.Sprintf("    | succ b => rw [%s, ih b (by omega), ih (b + 1) (by omega)]; simp", hb3),
		fmt.Sprintf("have _htele : ∀ n k, %s (n + 1) k = (if k %% 2 == 0 then 1 else -1) * %s n k := by", aLR.Name, bLR.Name),
		"  intro n k; induction k with",
		fmt.Sprintf("  | zero => simp [%s, _h0]", ha0),
		"  | succ k ih =>",
		fmt.Sprintf("    rw [%s, ih, %s]", ha1, hb3),
		"    have _hm : k % 2 = 0 ∨ k % 2 = 1 := Nat.mod_two_eq_zero_or_one k",
		"    rcases _hm with _hm0 | _hm1",
		"    · have _c1 : (k % 2 == 0) = true := by simp [_hm0]",
		"      have _c2 : ((k + 1) % 2 == 0) = false := by simp; omega",
		"      rw [_c1, _c2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega",
		"    · have _c1 : (k % 2 == 0) = false := by simp [_hm1]",
		"      have _c2 : ((k + 1) % 2 == 0) = true := by simp; omega",
		"      rw [_c1, _c2]; simp only [Bool.false_eq_true, ↓reduceIte]; omega",
		fmt.Sprintf("intro %s; rw [_htele, _hzero %s (%s + 1) (by omega)]; simp", n, n, n),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{bLR.Name, aLR.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func rcTryDelannoyParitySym(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 1 || len(doc.Binders) != 2 {
		return "", false
	}
	lr := doc.LetRecs[0]
	if adtNormArrows(lr.TypeSig) != "Nat → Nat → Nat" || len(lr.Arms) != 3 {
		return "", false
	}
	if adtNormWS(lr.Arms[0].RHS) != "1" || adtNormWS(lr.Arms[1].RHS) != "1" ||
		!strings.Contains(lr.Arms[2].RHS, "+") {
		return "", false
	}
	m, n := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "Nat" || doc.Binders[1].Type != "Nat" {
		return "", false
	}
	conjs := adtSplitTopConj(doc.GoalBody)
	if len(conjs) != 3 ||
		adtNormWS(conjs[0]) != fmt.Sprintf("%s %s %s %% 2 = 1", lr.Name, m, n) ||
		adtNormWS(conjs[1]) != fmt.Sprintf("%s %s %s = %s %s %s", lr.Name, m, n, lr.Name, n, m) ||
		adtNormWS(conjs[2]) != fmt.Sprintf("%s %s %s ≥ %s * %s + 1", lr.Name, m, n, m, n) {
		return "", false
	}
	h0, h1, h2 := fresh("_rc_h0"), fresh("_rc_h1"), fresh("_rc_h2")
	fnDecls := []string{fmt.Sprintf("%s : Nat → Nat → Nat", lr.Name)}
	eqProps := []string{
		fmt.Sprintf("(∀ n, %s 0 n = 1)", lr.Name),
		fmt.Sprintf("(∀ m, %s (m + 1) 0 = 1)", lr.Name),
		fmt.Sprintf("(∀ m n, %s (m + 1) (n + 1) = %s m (n + 1) + %s (m + 1) n + %s m n)", lr.Name, lr.Name, lr.Name, lr.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, lr.Name, 1), adtWFRfl(thmName, lr.Name, 1), adtWFRfl(thmName, lr.Name, 2)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s", lr.Name, h0, h1, h2),
		fmt.Sprintf("have _hmain : ∀ s m n, m + n ≤ s → %s m n %% 2 = 1 ∧ %s m n = %s n m ∧ %s m n ≥ m * n + 1 := by", lr.Name, lr.Name, lr.Name, lr.Name),
		"  intro s; induction s with",
		"  | zero =>",
		"    intro m n hs",
		"    have _hm0 : m = 0 := by omega",
		"    have _hn0 : n = 0 := by omega",
		"    rw [_hm0, _hn0]",
		fmt.Sprintf("    simp [%s]", h0),
		"  | succ s ih =>",
		"    intro m n hs",
		"    cases m with",
		fmt.Sprintf("    | zero => cases n <;> simp [%s, %s]", h0, h1),
		"    | succ m =>",
		"      cases n with",
		fmt.Sprintf("      | zero => simp [%s, %s]", h0, h1),
		"      | succ n =>",
		"        rcases ih m (n + 1) (by omega) with ⟨_pa, _sa, _la⟩",
		"        rcases ih (m + 1) n (by omega) with ⟨_pb, _sb, _lb⟩",
		"        rcases ih m n (by omega) with ⟨_pc, _sc, _lc⟩",
		fmt.Sprintf("        rw [%s, %s]", h2, h2),
		"        refine ⟨by omega, by omega, ?_⟩",
		"        have _hm1 : (m + 1) * (n + 1) = m * n + m + n + 1 := by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega",
		"        have _hm2 : m * (n + 1) = m * n + m := by simp only [Nat.mul_add, Nat.mul_one]",
		"        have _hm3 : (m + 1) * n = m * n + n := by simp only [Nat.add_mul, Nat.one_mul]",
		"        omega",
		fmt.Sprintf("intro %s %s; exact _hmain (%s + %s) %s %s (by omega)", m, n, m, n, m, n),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{lr.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}
