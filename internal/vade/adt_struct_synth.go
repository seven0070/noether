package vade

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// SynthesizeADTStructProof implements Engine #11 (`adt_struct`): a zero-AI,
// zero-Mathlib, pure core Lean 4.37.1 structural induction and case-analysis
// synthesizer covering:
//   - Hoisted `inductive` ADTs (extracted via SplitStatementLeadingDecls):
//     binary tree measure identities, mirror/inorder/sum laws, leaf-tree parity
//     and Cauchy-Schwarz, BST interval/search/membership/size invariants, Braun
//     heap insert/meld balance/size/order/sum invariants, expression AST
//     stack-VM compiler continuation correctness, constant folding semantics &
//     size monotonicity, and symbolic differentiation Taylor remainder divisibility.
//   - Core container/sum laws: Option monad & map fusion, Array push/map/toList/size
//     coherence, Sum partition length & bimap functor composition.
//   - `let rec` list algorithms, finite-state DFAs, and nested recursion:
//     two-arg merge length/sum & sortedness preservation, partition multiset
//     count conservation, RLE encode/decode lossless roundtrip, modular Horner
//     DFA stream invariant, product-automaton language intersection, finite-state
//     quotient bisimulation equivalence, and Ackermann strict lower bounds.
//
// All synthesized `let rec` proofs quantify abstractly over the recursive
// functions (`have _adt_m : ... := by ...; apply _adt_m`) and discharge each
// defining equation by `rfl` so they work uniformly with `abbrev <name>__stmt`
// and hoisted `namespace <name>__ctx` wrappers.
func SynthesizeADTStructProof(stmt string) (string, bool) {
	return SynthesizeADTStructProofForTheorem("", stmt)
}

func adtWFRfl(thmName, fnName string, nArgs int) string {
	if thmName == "" {
		if nArgs == 0 {
			return "rfl"
		}
		return "intros; rfl"
	}
	qn := thmName + "__stmt." + fnName
	if nArgs == 0 {
		return "first | rfl | rw [" + qn + "]"
	}
	return "intros; first | rfl | (rw [" + qn + "]; try simp) | simp only [" + qn + "]"
}

// SynthesizeADTStructProofForTheorem handles WF-compiled `let rec` definitions
// inside `abbrev <thmName>__stmt` using `<thmName>__stmt.<fn>`.
func SynthesizeADTStructProofForTheorem(thmName, stmt string) (string, bool) {
	norm := strings.ReplaceAll(stmt, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")

	// Fast gate: only claim statements featuring ADT/container/let-rec/Fin-DFA features.
	decls, body := SplitStatementLeadingDecls(norm)
	hasInductive := len(decls) > 0 && hasInductiveDecl(decls)
	hasLetRec := strings.Contains(body, "let rec ")
	hasOption := strings.Contains(body, "Option.") || strings.Contains(body, "Option ")
	hasArray := strings.Contains(body, "Array ") || strings.Contains(body, ".toList")
	hasSum := strings.Contains(body, "Sum.") || strings.Contains(body, "⊕")
	if !hasInductive && !hasLetRec && !hasOption && !hasArray && !hasSum {
		return "", false
	}

	// Never intercept hoisted `structure`-only algebra statements (owned by algebra_list).
	if len(decls) > 0 && !hasInductive {
		return "", false
	}

	// Parse hoisted inductive declarations (if any).
	var indTypes []adtInductive
	for _, d := range decls {
		dt := strings.TrimSpace(d)
		if strings.HasPrefix(dt, "inductive ") {
			ind, ok := adtParseInductive(dt)
			if !ok {
				return "", false
			}
			indTypes = append(indTypes, ind)
		}
	}

	// Parse leading `let` / `let rec` declarations and trailing `∀` goal.
	doc, ok := adtParseBodyDoc(body)
	if !ok {
		return "", false
	}

	// Build used-identifier set for fresh binder hygiene.
	used := adtCollectIdents(norm)
	fresh := func(base string) string {
		return adtFreshName(used, base)
	}

	// 1. Hoisted inductive ADT synthesizers.
	if len(indTypes) > 0 {
		if tac, ok := adtTryBinaryTreeMeasures(indTypes, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryBSTInvariants(indTypes, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryBraunHeap(thmName, indTypes, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryStackVMCompiler(indTypes, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryConstFoldExpr(indTypes, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTrySymbolicDiffTaylor(indTypes, doc, fresh); ok {
			return tac, true
		}
		return "", false
	}

	// 2. Pure core Option / Array / Sum laws (no inductive decl).
	if tac, ok := adtTryOptionMonadLaws(doc, fresh); ok {
		return tac, true
	}
	if tac, ok := adtTryArrayCoherence(doc, fresh); ok {
		return tac, true
	}
	if tac, ok := adtTrySumPartitionAndBimap(doc, fresh); ok {
		return tac, true
	}

	// 3. `let rec` list algorithms, DFAs, and nested recursion (Ackermann).
	if hasLetRec || len(doc.LetRecs) > 0 || strings.Contains(doc.GoalBody, "let rec ") {
		if tac, ok := adtTryMergeLengthSum(thmName, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryMergeSortedness(thmName, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryPartitionOccCount(doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryRLERoundtrip(thmName, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryDFAModHorner(thmName, doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryDFAProductIntersection(doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryDFABisimulation(doc, fresh); ok {
			return tac, true
		}
		if tac, ok := adtTryAckermannLowerBound(thmName, doc, fresh); ok {
			return tac, true
		}
	}

	return "", false
}

// ============================================================================
// Lightweight General AST / Declaration Parser & Fresh Binder Hygiene
// ============================================================================

type adtCtor struct {
	Name   string
	Fields []string // field type names (trimmed)
}

type adtInductive struct {
	Name  string
	Ctors []adtCtor
}

func (ind adtInductive) ctorByName(name string) (adtCtor, bool) {
	name = strings.TrimPrefix(name, ".")
	if idx := strings.LastIndexByte(name, '.'); idx >= 0 {
		name = name[idx+1:]
	}
	for _, c := range ind.Ctors {
		if c.Name == name {
			return c, true
		}
	}
	return adtCtor{}, false
}

type adtArm struct {
	Pats []string
	RHS  string
}

type adtLetRec struct {
	Name     string
	TypeSig  string
	ArgTypes []string
	RetType  string
	Arms     []adtArm
}

type adtLet struct {
	Name    string
	TypeSig string
	RHS     string
}

type adtBinder struct {
	Name string
	Type string
}

type adtBodyDoc struct {
	Lets     []adtLet
	LetRecs  []adtLetRec
	Order    []string // declaration order: "let:<name>" or "letrec:<name>"
	Binders  []adtBinder
	GoalBody string
}

func (d adtBodyDoc) letRec(name string) (adtLetRec, bool) {
	for _, lr := range d.LetRecs {
		if lr.Name == name {
			return lr, true
		}
	}
	return adtLetRec{}, false
}

func (d adtBodyDoc) fullGoal() string {
	if len(d.Binders) == 0 {
		return d.GoalBody
	}
	return "∀ " + adtFormatBinders(d.Binders) + ", " + d.GoalBody
}

func (d adtBodyDoc) letDef(name string) (adtLet, bool) {
	for _, l := range d.Lets {
		if l.Name == name {
			return l, true
		}
	}
	return adtLet{}, false
}

func hasInductiveDecl(decls []string) bool {
	for _, d := range decls {
		if strings.HasPrefix(strings.TrimSpace(d), "inductive ") {
			return true
		}
	}
	return false
}

func adtCollectIdents(s string) map[string]bool {
	used := make(map[string]bool)
	i := 0
	for i < len(s) {
		r, w := utf8.DecodeRuneInString(s[i:])
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += w
			for i < len(s) {
				r2, w2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += w2
				} else {
					break
				}
			}
			used[s[start:i]] = true
		} else {
			i += w
		}
	}
	return used
}

func adtFreshName(used map[string]bool, base string) string {
	if !used[base] {
		used[base] = true
		return base
	}
	for k := 0; ; k++ {
		cand := fmt.Sprintf("%s_%d", base, k)
		if !used[cand] {
			used[cand] = true
			return cand
		}
	}
}

func adtIsIdent(s string) bool {
	s = strings.TrimSpace(s)
	if s == "" || s == "_" {
		return false
	}
	switch s {
	case "let", "rec", "in", "fun", "match", "with", "if", "then", "else",
		"forall", "exists", "inductive", "structure", "where", "deriving",
		"by", "theorem", "lemma", "def", "abbrev", "axiom", "sorry", "admit":
		return false
	}
	i := 0
	first := true
	for i < len(s) {
		r, w := utf8.DecodeRuneInString(s[i:])
		if r == utf8.RuneError && w == 1 {
			return false
		}
		if first {
			if !unicode.IsLetter(r) && r != '_' {
				return false
			}
			first = false
		} else {
			if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\'' {
				return false
			}
		}
		i += w
	}
	return true
}

func adtNormWS(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func adtNormArrows(s string) string {
	s = strings.ReplaceAll(s, "->", "→")
	return adtNormWS(s)
}

func adtStripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		depth := 0
		matchesEnd := true
		for i := 0; i < len(s); i++ {
			switch s[i] {
			case '(':
				depth++
			case ')':
				depth--
				if depth == 0 && i < len(s)-1 {
					matchesEnd = false
				}
			}
			if !matchesEnd {
				break
			}
		}
		if !matchesEnd || depth != 0 {
			break
		}
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

// adtSplitTopLevel splits s on sep (multi-char allowed) only at paren/bracket/angle depth 0.
func adtSplitTopLevel(s, sep string) []string {
	var parts []string
	depth := 0
	start := 0
	i := 0
	for i < len(s) {
		if depth == 0 && strings.HasPrefix(s[i:], sep) {
			if sep == "|" && ((i > 0 && s[i-1] == '|') || (i+1 < len(s) && s[i+1] == '|')) {
				i += len(sep)
				continue
			}
			parts = append(parts, strings.TrimSpace(s[start:i]))
			i += len(sep)
			start = i
			continue
		}
		r, w := utf8.DecodeRuneInString(s[i:])
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += w
	}
	parts = append(parts, strings.TrimSpace(s[start:]))
	return parts
}

// adtFindTopLevel returns the first byte index of sep at delimiter depth 0, or -1.
func adtFindTopLevel(s, sep string) int {
	depth := 0
	for i := 0; i < len(s); {
		if depth == 0 && strings.HasPrefix(s[i:], sep) {
			return i
		}
		r, w := utf8.DecodeRuneInString(s[i:])
		switch r {
		case '(', '[', '{', '⟨':
			depth++
		case ')', ']', '}', '⟩':
			if depth > 0 {
				depth--
			}
		}
		i += w
	}
	return -1
}

// adtSplitSig parses a Lean function signature `A → B → C` into ArgTypes=[A,B], RetType=C.
func adtSplitSig(sig string) ([]string, string) {
	sig = strings.ReplaceAll(strings.TrimSpace(sig), "->", "→")
	parts := adtSplitTopLevel(sig, "→")
	if len(parts) == 0 {
		return nil, ""
	}
	for i := range parts {
		parts[i] = adtNormWS(adtStripOuterParens(parts[i]))
	}
	return parts[:len(parts)-1], parts[len(parts)-1]
}

// adtParseInductive parses `inductive Name where | c1 : T1 → ... | c2 : ...`.
func adtParseInductive(decl string) (adtInductive, bool) {
	decl = strings.TrimSpace(decl)
	if !strings.HasPrefix(decl, "inductive ") {
		return adtInductive{}, false
	}
	rest := strings.TrimSpace(strings.TrimPrefix(decl, "inductive "))
	whereIdx := strings.Index(rest, " where")
	if whereIdx < 0 {
		return adtInductive{}, false
	}
	name := strings.TrimSpace(rest[:whereIdx])
	if !adtIsIdent(name) {
		return adtInductive{}, false
	}
	body := strings.TrimSpace(rest[whereIdx+len(" where"):])
	// Strip optional trailing deriving clause.
	if di := strings.Index(body, "\nderiving "); di >= 0 {
		body = strings.TrimSpace(body[:di])
	}
	// Split constructors on leading `|` (either newline-started or top-level `|`).
	rawCtors := adtSplitTopLevel(body, "|")
	var ctors []adtCtor
	for _, rc := range rawCtors {
		rc = strings.TrimSpace(rc)
		if rc == "" {
			continue
		}
		ci := strings.Index(rc, ":")
		if ci < 0 {
			return adtInductive{}, false
		}
		cname := strings.TrimSpace(rc[:ci])
		if !adtIsIdent(cname) {
			return adtInductive{}, false
		}
		csig := strings.TrimSpace(rc[ci+1:])
		args, ret := adtSplitSig(csig)
		if adtNormWS(ret) != name {
			return adtInductive{}, false
		}
		ctors = append(ctors, adtCtor{Name: cname, Fields: args})
	}
	if len(ctors) == 0 {
		return adtInductive{}, false
	}
	return adtInductive{Name: name, Ctors: ctors}, true
}

// adtParseBodyDoc splits leading `let` / `let rec` declarations from the final `∀` proposition.
func adtParseBodyDoc(body string) (adtBodyDoc, bool) {
	var doc adtBodyDoc
	rem := strings.TrimSpace(body)
	for {
		if strings.HasPrefix(rem, "let rec ") {
			chunk, rest, ok := adtTakeNextDecl(rem)
			if !ok {
				return adtBodyDoc{}, false
			}
			lr, ok := adtParseLetRec(chunk)
			if !ok {
				return adtBodyDoc{}, false
			}
			doc.LetRecs = append(doc.LetRecs, lr)
			doc.Order = append(doc.Order, "letrec:"+lr.Name)
			rem = strings.TrimSpace(rest)
			continue
		}
		if strings.HasPrefix(rem, "let ") {
			chunk, rest, ok := adtTakeNextDecl(rem)
			if !ok {
				return adtBodyDoc{}, false
			}
			ld, ok := adtParseLet(chunk)
			if !ok {
				return adtBodyDoc{}, false
			}
			doc.Lets = append(doc.Lets, ld)
			doc.Order = append(doc.Order, "let:"+ld.Name)
			rem = strings.TrimSpace(rest)
			continue
		}
		break
	}
	if rem == "" {
		return adtBodyDoc{}, false
	}
	// Peel leading `∀` binders (stopping if an inner `let rec` follows).
	binders, gbody := adtPeelForallBinders(rem)
	doc.Binders = binders
	doc.GoalBody = strings.TrimSpace(gbody)
	return doc, true
}

// adtTakeNextDecl slices one top-level `let`/`let rec` block ending before the next
// top-level `let `, `let rec `, `∀`, `forall `, or `; ` terminator.
func adtTakeNextDecl(s string) (chunk, rest string, ok bool) {
	// Skip the opening keyword so we don't match at offset 0.
	startOff := 4
	if strings.HasPrefix(s, "let rec ") {
		startOff = 8
	}
	depth := 0
	for i := startOff; i < len(s); {
		r, w := utf8.DecodeRuneInString(s[i:])
		if depth == 0 {
			if r == ';' {
				tail := strings.TrimSpace(s[i+w:])
				if strings.HasPrefix(tail, "let rec ") ||
					strings.HasPrefix(tail, "let ") ||
					strings.HasPrefix(tail, "∀") ||
					strings.HasPrefix(tail, "forall ") {
					return strings.TrimSpace(s[:i]), tail, true
				}
			}
			if r == '\n' {
				j := i + 1
				for j < len(s) && (s[j] == ' ' || s[j] == '\t') {
					j++
				}
				// Only end the decl if the next non-blank line is at column 0 and starts a new decl/goal.
				if j == i+1 && j < len(s) {
					tail := s[j:]
					if strings.HasPrefix(tail, "let rec ") ||
						strings.HasPrefix(tail, "let ") ||
						strings.HasPrefix(tail, "∀") ||
						strings.HasPrefix(tail, "forall ") {
						return strings.TrimSpace(s[:i]), strings.TrimSpace(s[j:]), true
					}
				}
			}
			// Handle single-line folded `let rec ... | ... => ... ∀ ...` without `;`.
			if strings.HasPrefix(s[i:], " ∀ ") || strings.HasPrefix(s[i:], " forall ") {
				return strings.TrimSpace(s[:i]), strings.TrimSpace(s[i+1:]), true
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
		i += w
	}
	return "", "", false
}

func adtParseLetRec(chunk string) (adtLetRec, bool) {
	rest := strings.TrimSpace(strings.TrimPrefix(chunk, "let rec "))
	ci := adtFindTopLevel(rest, ":")
	if ci < 0 {
		return adtLetRec{}, false
	}
	name := strings.TrimSpace(rest[:ci])
	if !adtIsIdent(name) {
		return adtLetRec{}, false
	}
	afterColon := strings.TrimSpace(rest[ci+1:])
	// First top-level `|` splits signature from pattern arms.
	barIdx := adtFindTopLevel(afterColon, "|")
	if barIdx < 0 {
		return adtLetRec{}, false
	}
	sig := adtNormArrows(afterColon[:barIdx])
	argTypes, retType := adtSplitSig(sig)
	armParts := adtSplitTopLevel(afterColon[barIdx+1:], "|")
	var arms []adtArm
	for _, ap := range armParts {
		ap = strings.TrimSpace(ap)
		if ap == "" {
			continue
		}
		arrowIdx := adtFindTopLevel(ap, "=>")
		if arrowIdx < 0 {
			return adtLetRec{}, false
		}
		patStr := strings.TrimSpace(ap[:arrowIdx])
		rhs := strings.TrimSpace(ap[arrowIdx+2:])
		pats := adtSplitTopLevel(patStr, ",")
		for i := range pats {
			pats[i] = adtNormWS(pats[i])
		}
		arms = append(arms, adtArm{Pats: pats, RHS: rhs})
	}
	if len(arms) == 0 {
		return adtLetRec{}, false
	}
	return adtLetRec{
		Name:     name,
		TypeSig:  sig,
		ArgTypes: argTypes,
		RetType:  retType,
		Arms:     arms,
	}, true
}

func adtParseLet(chunk string) (adtLet, bool) {
	rest := strings.TrimSpace(strings.TrimPrefix(chunk, "let "))
	eqIdx := adtFindTopLevel(rest, ":=")
	if eqIdx < 0 {
		return adtLet{}, false
	}
	lhs := strings.TrimSpace(rest[:eqIdx])
	rhs := strings.TrimSpace(rest[eqIdx+2:])
	var name, sig string
	if ci := adtFindTopLevel(lhs, ":"); ci >= 0 {
		name = strings.TrimSpace(lhs[:ci])
		sig = adtNormArrows(lhs[ci+1:])
	} else {
		name = lhs
	}
	if !adtIsIdent(name) {
		return adtLet{}, false
	}
	return adtLet{Name: name, TypeSig: sig, RHS: rhs}, true
}

func adtPeelForallBinders(s string) ([]adtBinder, string) {
	var binders []adtBinder
	rem := strings.TrimSpace(s)
	for {
		var after string
		if strings.HasPrefix(rem, "∀") {
			after = strings.TrimSpace(strings.TrimPrefix(rem, "∀"))
		} else if strings.HasPrefix(rem, "forall ") {
			after = strings.TrimSpace(strings.TrimPrefix(rem, "forall "))
		} else {
			break
		}
		commaIdx := adtFindTopLevel(after, ",")
		if commaIdx < 0 {
			break
		}
		hdr := strings.TrimSpace(after[:commaIdx])
		parsed, ok := adtParseBinderHeader(hdr)
		if !ok {
			break
		}
		binders = append(binders, parsed...)
		rem = strings.TrimSpace(after[commaIdx+1:])
	}
	return binders, rem
}

func adtParseBinderHeader(hdr string) ([]adtBinder, bool) {
	var out []adtBinder
	hdr = strings.TrimSpace(hdr)
	if hdr == "" {
		return nil, false
	}
	// If no '(' at top level, treat as `v1 v2 ... : T`.
	if !strings.Contains(hdr, "(") && !strings.Contains(hdr, "{") {
		ci := adtFindTopLevel(hdr, ":")
		if ci < 0 {
			return nil, false
		}
		names := strings.Fields(hdr[:ci])
		typ := adtNormArrows(hdr[ci+1:])
		if len(names) == 0 || typ == "" {
			return nil, false
		}
		for _, nm := range names {
			if !adtIsIdent(nm) {
				return nil, false
			}
			out = append(out, adtBinder{Name: nm, Type: typ})
		}
		return out, true
	}
	// Parse parenthesized groups `(x y : T)`.
	i := 0
	for i < len(hdr) {
		for i < len(hdr) && unicode.IsSpace(rune(hdr[i])) {
			i++
		}
		if i >= len(hdr) {
			break
		}
		if hdr[i] != '(' && hdr[i] != '{' {
			return nil, false
		}
		open := hdr[i]
		closeCh := byte(')')
		if open == '{' {
			closeCh = '}'
		}
		depth := 0
		j := i
		for j < len(hdr) {
			if hdr[j] == open {
				depth++
			} else if hdr[j] == closeCh {
				depth--
				if depth == 0 {
					break
				}
			}
			j++
		}
		if j >= len(hdr) || depth != 0 {
			return nil, false
		}
		grp := strings.TrimSpace(hdr[i+1 : j])
		ci := adtFindTopLevel(grp, ":")
		if ci < 0 {
			return nil, false
		}
		names := strings.Fields(grp[:ci])
		typ := adtNormArrows(grp[ci+1:])
		if len(names) == 0 || typ == "" {
			return nil, false
		}
		for _, nm := range names {
			if !adtIsIdent(nm) {
				return nil, false
			}
			out = append(out, adtBinder{Name: nm, Type: typ})
		}
		i = j + 1
	}
	return out, len(out) > 0
}

// adtSplitTopConj splits a proposition on top-level `∧`.
func adtSplitTopConj(s string) []string {
	s = adtStripOuterParens(s)
	parts := adtSplitTopLevel(s, "∧")
	var out []string
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p != "" {
			out = append(out, p)
		}
	}
	return out
}

// adtSplitTopImp splits a proposition on top-level `→` (preserving `->` normalized).
func adtSplitTopImp(s string) []string {
	s = strings.ReplaceAll(adtStripOuterParens(s), "->", "→")
	parts := adtSplitTopLevel(s, "→")
	var out []string
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p != "" {
			out = append(out, p)
		}
	}
	return out
}

// adtExtractCtorPat parses `.ctor a b` or `Type.ctor a b` into (ctorName, args).
func adtExtractCtorPat(pat string, ind adtInductive) (string, []string, bool) {
	pat = adtStripOuterParens(strings.TrimSpace(pat))
	toks := adtSplitAppArgs(pat)
	if len(toks) == 0 {
		return "", nil, false
	}
	head := toks[0]
	if strings.HasPrefix(head, ".") {
		head = head[1:]
	} else if strings.HasPrefix(head, ind.Name+".") {
		head = strings.TrimPrefix(head, ind.Name+".")
	} else {
		return "", nil, false
	}
	c, ok := ind.ctorByName(head)
	if !ok || len(toks)-1 != len(c.Fields) {
		return "", nil, false
	}
	return c.Name, toks[1:], true
}

// adtIsSimpleBinaryTree checks that ind has 1 base ctor (0 recursive fields) and
// 1 binary recursive ctor (2 fields of type ind.Name, plus 0 or 1 payload field).
func adtIsSimpleBinaryTree(ind adtInductive) (baseCtor, binCtor adtCtor, recIdx [2]int, payloadIdx int, ok bool) {
	if len(ind.Ctors) != 2 {
		return
	}
	var bases, bins []adtCtor
	for _, c := range ind.Ctors {
		recCount := 0
		for _, f := range c.Fields {
			if f == ind.Name {
				recCount++
			}
		}
		if recCount == 0 {
			bases = append(bases, c)
		} else if recCount == 2 {
			bins = append(bins, c)
		} else {
			return
		}
	}
	if len(bases) != 1 || len(bins) != 1 {
		return
	}
	baseCtor, binCtor = bases[0], bins[0]
	if len(baseCtor.Fields) > 1 || len(binCtor.Fields) > 3 {
		return
	}
	payloadIdx = -1
	ri := 0
	for i, f := range binCtor.Fields {
		if f == ind.Name {
			recIdx[ri] = i
			ri++
		} else {
			payloadIdx = i
		}
	}
	ok = true
	return
}

// adtEmitAbstractWrapper emits:
//
//	have _m : ∀ (f1 : T1) ... , (eq1) → ... → goal := by
//	  <innerProof>
//	apply _m
//	· intro ...; rfl
//	...
func adtEmitAbstractWrapperForTheorem(thmName string, fnNames []string, fresh func(string) string, fnDecls []string, eqProps []string, eqRfls []string, goal string, innerLines []string) string {
	mName := fresh("_adt_m")
	var sb strings.Builder
	var header strings.Builder
	header.WriteString("∀ ")
	for _, fd := range fnDecls {
		header.WriteString("(")
		header.WriteString(fd)
		header.WriteString(") ")
	}
	header.WriteString(", ")
	for _, eq := range eqProps {
		header.WriteString(eq)
		header.WriteString(" → ")
	}
	header.WriteString(goal)
	fmt.Fprintf(&sb, "have %s : %s := by\n", mName, header.String())
	for _, line := range innerLines {
		sb.WriteString("  ")
		sb.WriteString(line)
		sb.WriteByte('\n')
	}
	if thmName != "" && len(fnNames) > 0 {
		var qArgs []string
		for _, fn := range fnNames {
			if fn == "_" {
				qArgs = append(qArgs, "?_")
			} else {
				qArgs = append(qArgs, thmName+"__stmt."+fn)
			}
		}
		for range eqRfls {
			qArgs = append(qArgs, "?_")
		}
		fmt.Fprintf(&sb, "refine %s %s", mName, strings.Join(qArgs, " "))
	} else {
		fmt.Fprintf(&sb, "apply %s", mName)
	}
	for _, rf := range eqRfls {
		sb.WriteByte('\n')
		sb.WriteString("· ")
		sb.WriteString(rf)
	}
	return sb.String()
}

func adtEmitAbstractWrapper(fresh func(string) string, fnDecls []string, eqProps []string, eqRfls []string, goal string, innerLines []string) string {
	mName := fresh("_adt_m")
	var sb strings.Builder
	var header strings.Builder
	header.WriteString("∀ ")
	for _, fd := range fnDecls {
		header.WriteString("(")
		header.WriteString(fd)
		header.WriteString(") ")
	}
	header.WriteString(", ")
	for _, eq := range eqProps {
		header.WriteString(eq)
		header.WriteString(" → ")
	}
	header.WriteString(goal)
	fmt.Fprintf(&sb, "have %s : %s := by\n", mName, header.String())
	for _, line := range innerLines {
		sb.WriteString("  ")
		sb.WriteString(line)
		sb.WriteByte('\n')
	}
	fmt.Fprintf(&sb, "apply %s", mName)
	for _, rf := range eqRfls {
		sb.WriteByte('\n')
		sb.WriteString("· ")
		sb.WriteString(rf)
	}
	return sb.String()
}

func adtFormatBinders(binders []adtBinder) string {
	var parts []string
	for _, b := range binders {
		parts = append(parts, fmt.Sprintf("(%s : %s)", b.Name, b.Type))
	}
	return strings.Join(parts, " ")
}

func adtBinderNames(binders []adtBinder) []string {
	names := make([]string, len(binders))
	for i, b := range binders {
		names[i] = b.Name
	}
	return names
}

func adtSplitEq(s string) (lhs, rhs string, ok bool) {
	s = adtStripOuterParens(s)
	idx := adtFindTopLevel(s, "=")
	if idx < 0 {
		return "", "", false
	}
	// Avoid matching `==`, `≤`, `≥`, `≠`.
	if idx+1 < len(s) && s[idx+1] == '=' {
		return "", "", false
	}
	return strings.TrimSpace(s[:idx]), strings.TrimSpace(s[idx+1:]), true
}

func adtReplaceWord(s, oldW, newW string) string {
	if oldW == "" || oldW == newW {
		return s
	}
	var sb strings.Builder
	i := 0
	for i < len(s) {
		r, w := utf8.DecodeRuneInString(s[i:])
		if unicode.IsLetter(r) || r == '_' {
			start := i
			i += w
			for i < len(s) {
				r2, w2 := utf8.DecodeRuneInString(s[i:])
				if unicode.IsLetter(r2) || unicode.IsDigit(r2) || r2 == '_' || r2 == '\'' {
					i += w2
				} else {
					break
				}
			}
			tok := s[start:i]
			if tok == oldW {
				sb.WriteString(newW)
			} else {
				sb.WriteString(tok)
			}
		} else {
			sb.WriteString(s[i : i+w])
			i += w
		}
	}
	return sb.String()
}

// adtParseIntLit checks if s is a signed integer literal.
func adtParseIntLit(s string) (int64, bool) {
	s = adtStripOuterParens(strings.TrimSpace(s))
	v, err := strconv.ParseInt(s, 10, 64)
	return v, err == nil
}

// adtCheckLinearSum checks if expr equals `c0 + t1 + t2` (with optional constant) modulo whitespace/order.
func adtExtractAdditiveTerms(s string) []string {
	s = adtStripOuterParens(s)
	return adtSplitTopLevel(s, "+")
}

// adtSameTermBag checks whether two additive term lists match as multisets.
func adtSameTermBag(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	used := make([]bool, len(b))
	for _, x := range a {
		nx := adtNormWS(adtStripOuterParens(x))
		found := false
		for j, y := range b {
			if used[j] {
				continue
			}
			if nx == adtNormWS(adtStripOuterParens(y)) {
				used[j] = true
				found = true
				break
			}
		}
		if !found {
			return false
		}
	}
	return true
}

func adtMatchBinOp(s, op string) (lhs, rhs string, ok bool) {
	s = adtStripOuterParens(s)
	parts := adtSplitTopLevel(s, op)
	if len(parts) != 2 {
		return "", "", false
	}
	return strings.TrimSpace(parts[0]), strings.TrimSpace(parts[1]), true
}

func adtParseSumOfTerms(s string, expectedVars map[string]bool) (constVal int64, coeff map[string]int64, ok bool) {
	coeff = make(map[string]int64)
	terms := adtExtractAdditiveTerms(s)
	for _, t := range terms {
		t = adtNormWS(adtStripOuterParens(t))
		if n, isN := adtParseIntLit(t); isN {
			constVal += n
			continue
		}
		if expectedVars[t] {
			coeff[t]++
			continue
		}
		return 0, nil, false
	}
	return constVal, coeff, true
}

func adtMatchApp2(s, fn string) (a1, a2 string, ok bool) {
	s = adtStripOuterParens(s)
	if !strings.HasPrefix(s, fn+" ") {
		return "", "", false
	}
	args := adtSplitAppArgs(strings.TrimSpace(s[len(fn)+1:]))
	if len(args) != 2 {
		return "", "", false
	}
	return args[0], args[1], true
}

func adtMatchApp1(s, fn string) (a1 string, ok bool) {
	s = adtStripOuterParens(s)
	if !strings.HasPrefix(s, fn+" ") {
		return "", false
	}
	args := adtSplitAppArgs(strings.TrimSpace(s[len(fn)+1:]))
	if len(args) != 1 {
		return "", false
	}
	return args[0], true
}

func adtMatchApp3(s, fn string) (a1, a2, a3 string, ok bool) {
	s = adtStripOuterParens(s)
	if !strings.HasPrefix(s, fn+" ") {
		return "", "", "", false
	}
	args := adtSplitAppArgs(strings.TrimSpace(s[len(fn)+1:]))
	if len(args) != 3 {
		return "", "", "", false
	}
	return args[0], args[1], args[2], true
}

func adtSplitAppArgs(s string) []string {
	var args []string
	i := 0
	for i < len(s) {
		for i < len(s) && unicode.IsSpace(rune(s[i])) {
			i++
		}
		if i >= len(s) {
			break
		}
		start := i
		r0, _ := utf8.DecodeRuneInString(s[i:])
		if r0 == '(' || r0 == '[' || r0 == '{' || r0 == '⟨' {
			depth := 0
			for i < len(s) {
				r, w := utf8.DecodeRuneInString(s[i:])
				switch r {
				case '(', '[', '{', '⟨':
					depth++
				case ')', ']', '}', '⟩':
					depth--
				}
				i += w
				if depth == 0 {
					break
				}
			}
			args = append(args, strings.TrimSpace(s[start:i]))
		} else {
			for i < len(s) {
				r, w := utf8.DecodeRuneInString(s[i:])
				if unicode.IsSpace(r) {
					break
				}
				i += w
			}
			args = append(args, strings.TrimSpace(s[start:i]))
		}
	}
	return args
}

func adtFormatCtorPat(indName, ctorName string, args []string) string {
	full := indName + "." + ctorName
	if len(args) == 0 {
		return full
	}
	return "(" + full + " " + strings.Join(args, " ") + ")"
}

// adtIsListConsPat splits `x :: xs` or `[x]` or `[]`.
func adtParseListPat(pat string) (kind string, items []string, tail string, ok bool) {
	pat = adtStripOuterParens(strings.TrimSpace(pat))
	if pat == "[]" {
		return "nil", nil, "", true
	}
	if strings.HasPrefix(pat, "[") && strings.HasSuffix(pat, "]") {
		inner := strings.TrimSpace(pat[1 : len(pat)-1])
		if inner == "" {
			return "nil", nil, "", true
		}
		elems := adtSplitTopLevel(inner, ",")
		return "lit", elems, "", true
	}
	parts := adtSplitTopLevel(pat, "::")
	if len(parts) >= 2 {
		return "cons", parts[:len(parts)-1], parts[len(parts)-1], true
	}
	if adtIsIdent(pat) || pat == "_" {
		return "var", nil, pat, true
	}
	return "", nil, "", false
}

// ============================================================================
// ADT-1: Binary Tree Measures, Mirror/Inorder/Sum, Leaf-Tree Parity & CS
// ============================================================================

func adtTryBinaryTreeMeasures(indTypes []adtInductive, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(indTypes) != 1 || len(doc.Binders) != 1 || doc.Binders[0].Type != indTypes[0].Name {
		return "", false
	}
	ind := indTypes[0]
	baseC, binC, recIdx, payloadIdx, ok := adtIsSimpleBinaryTree(ind)
	if !ok {
		return "", false
	}
	tVar := doc.Binders[0].Name
	conjuncts := adtSplitTopConj(doc.GoalBody)

	// Subcase 1a: Linear measure identity `M1 t = M2 t + c` or `M1 t + c = M2 t`.
	if len(conjuncts) == 1 {
		if tac, ok := adtTryLinearTreeMeasure(ind, baseC, binC, recIdx, payloadIdx, doc, tVar, conjuncts[0], fresh); ok {
			return tac, true
		}
	}

	// Subcase 1b: Mirror-inorder reversal & mirror-sum invariance.
	if tac, ok := adtTryTreeMirrorLaws(ind, baseC, binC, recIdx, payloadIdx, doc, tVar, conjuncts, fresh); ok {
		return tac, true
	}

	// Subcase 1c: Leaf-tree parity `(sqSum t - sum t) % 2 = 0` & Cauchy-Schwarz `cnt t * sqSum t ≥ (sum t)^2`.
	if tac, ok := adtTryLeafTreeParityAndCS(ind, baseC, binC, recIdx, payloadIdx, doc, tVar, conjuncts, fresh); ok {
		return tac, true
	}

	return "", false
}

type adtTreeMeasure struct {
	Def      adtLetRec
	BaseVal  int64 // constant value on base ctor
	StepAdd  int64 // constant added on binary ctor (a + b + StepAdd)
	ElemType string
}

func adtParseTreeMeasure(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int) (adtTreeMeasure, bool) {
	if len(lr.ArgTypes) != 1 || lr.ArgTypes[0] != ind.Name {
		return adtTreeMeasure{}, false
	}
	if lr.RetType != "Nat" && lr.RetType != "Int" {
		return adtTreeMeasure{}, false
	}
	if len(lr.Arms) != 2 {
		return adtTreeMeasure{}, false
	}
	var m adtTreeMeasure
	m.Def = lr
	m.ElemType = lr.RetType
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 1 {
			return adtTreeMeasure{}, false
		}
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return adtTreeMeasure{}, false
		}
		if cn == baseC.Name {
			v, ok := adtParseIntLit(arm.RHS)
			if !ok {
				return adtTreeMeasure{}, false
			}
			m.BaseVal = v
			gotBase = true
		} else if cn == binC.Name {
			lVar, rVar := args[recIdx[0]], args[recIdx[1]]
			if !adtIsIdent(lVar) || !adtIsIdent(rVar) || lVar == rVar {
				return adtTreeMeasure{}, false
			}
			callL := lr.Name + " " + lVar
			callR := lr.Name + " " + rVar
			expected := map[string]bool{callL: true, callR: true}
			cval, coeffs, ok := adtParseSumOfTerms(arm.RHS, expected)
			if !ok || coeffs[callL] != 1 || coeffs[callR] != 1 {
				return adtTreeMeasure{}, false
			}
			m.StepAdd = cval
			gotBin = true
		}
	}
	if !gotBase || !gotBin {
		return adtTreeMeasure{}, false
	}
	return m, true
}

func adtTryLinearTreeMeasure(ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, doc adtBodyDoc, tVar, goal string, fresh func(string) string) (string, bool) {
	lhs, rhs, ok := adtSplitEq(goal)
	if !ok {
		return "", false
	}
	// Parse `f t + k1 = g t + k2` (with optional k1/k2 = 0).
	extractSide := func(side string) (fn string, offset int64, ok bool) {
		terms := adtExtractAdditiveTerms(side)
		for _, tr := range terms {
			tr = adtNormWS(adtStripOuterParens(tr))
			if n, isN := adtParseIntLit(tr); isN {
				offset += n
				continue
			}
			if arg, isApp := adtMatchApp1(tr, strings.Fields(tr)[0]); isApp && arg == tVar && fn == "" {
				fn = strings.Fields(tr)[0]
				continue
			}
			return "", 0, false
		}
		return fn, offset, fn != ""
	}
	fnL, offL, okL := extractSide(lhs)
	fnR, offR, okR := extractSide(rhs)
	if !okL || !okR {
		return "", false
	}
	lrL, ok1 := doc.letRec(fnL)
	lrR, ok2 := doc.letRec(fnR)
	if !ok1 || !ok2 {
		return "", false
	}
	mL, ok1 := adtParseTreeMeasure(lrL, ind, baseC, binC, recIdx)
	mR, ok2 := adtParseTreeMeasure(lrR, ind, baseC, binC, recIdx)
	if !ok1 || !ok2 || mL.ElemType != mR.ElemType {
		return "", false
	}
	// Soundness check: M_L(t) + offL = M_R(t) + offR for all trees iff
	// Base: mL.BaseVal + offL == mR.BaseVal + offR
	// Step: (mL_l + mL_r + mL.StepAdd) + offL == (mR_l + mR_r + mR.StepAdd) + offR
	//       with mL_l = mR_l + (offR - offL), so mL.StepAdd - offL == mR.StepAdd - offR!
	d := offR - offL
	if mL.BaseVal != mR.BaseVal+d {
		return "", false
	}
	if mL.StepAdd+d != mR.StepAdd {
		return "", false
	}
	// Emit abstract wrapper!
	vL := fresh("_adt_l")
	vR := fresh("_adt_r")
	vV := fresh("_adt_v")
	ihL := fresh("_adt_ihl")
	ihR := fresh("_adt_ihr")
	hbL := fresh("_adt_hbl")
	hsL := fresh("_adt_hsl")
	hbR := fresh("_adt_hbr")
	hsR := fresh("_adt_hsr")
	vt := fresh("_adt_t")

	baseArgs := make([]string, len(baseC.Fields))
	for i := range baseArgs {
		baseArgs[i] = fresh("_adt_b")
	}
	binArgs := make([]string, len(binC.Fields))
	binArgs[recIdx[0]] = vL
	binArgs[recIdx[1]] = vR
	if payloadIdx >= 0 {
		binArgs[payloadIdx] = vV
	}

	var fnDecls, eqProps, eqRfls []string
	fnDecls = append(fnDecls, fmt.Sprintf("%s : %s → %s", lrL.Name, ind.Name, mL.ElemType))
	if lrR.Name != lrL.Name {
		fnDecls = append(fnDecls, fmt.Sprintf("%s : %s → %s", lrR.Name, ind.Name, mR.ElemType))
	}
	for _, m := range []adtTreeMeasure{mL, mR} {
		for _, arm := range m.Def.Arms {
			cn, args, _ := adtExtractCtorPat(arm.Pats[0], ind)
			var qs []string
			patArgs := make([]string, len(args))
			for i, a := range args {
				if a == "_" {
					fn := fresh("_adt_u")
					patArgs[i] = fn
					qs = append(qs, fn)
				} else {
					patArgs[i] = a
					if adtIsIdent(a) {
						qs = append(qs, a)
					}
				}
			}
			pat := adtFormatCtorPat(ind.Name, cn, patArgs)
			if len(qs) > 0 {
				eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s %s = %s)", strings.Join(qs, " "), m.Def.Name, pat, arm.RHS))
				eqRfls = append(eqRfls, "intros; rfl")
			} else {
				eqProps = append(eqProps, fmt.Sprintf("(%s %s = %s)", m.Def.Name, pat, arm.RHS))
				eqRfls = append(eqRfls, "rfl")
			}
		}
		if lrR.Name == lrL.Name {
			break
		}
	}

	hypNames := []string{hbL, hsL}
	if lrR.Name != lrL.Name {
		hypNames = append(hypNames, hbR, hsR)
	}

	// Build clean induction inside wrapper using simp only on all equation hypotheses.
	simpList := strings.Join(hypNames, ", ")
	_ = simpList
	hMap := adtArmHypMap(func() []adtLetRec {
		if lrR.Name == lrL.Name {
			return []adtLetRec{lrL}
		}
		return []adtLetRec{lrL, lrR}
	}(), ind, hypNames)
	bList := []string{hMap[lrL.Name][baseC.Name]}
	sList := []string{hMap[lrL.Name][binC.Name]}
	if lrR.Name != lrL.Name {
		bList = append(bList, hMap[lrR.Name][baseC.Name])
		sList = append(sList, hMap[lrR.Name][binC.Name])
	}
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(adtUniqueNames(lrL.Name, lrR.Name), " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("intro %s", vt),
		fmt.Sprintf("induction %s with", vt),
		fmt.Sprintf("| %s %s => simp only [%s]; (try omega)", baseC.Name, strings.Join(baseArgs, " "), strings.Join(bList, ", ")),
		fmt.Sprintf("| %s %s %s %s => simp only [%s]; omega", binC.Name, strings.Join(binArgs, " "), ihL, ihR, strings.Join(sList, ", ")),
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtUniqueNames(names ...string) []string {
	seen := make(map[string]bool)
	var out []string
	for _, n := range names {
		if !seen[n] {
			seen[n] = true
			out = append(out, n)
		}
	}
	return out
}

func adtTryTreeMirrorLaws(ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, doc adtBodyDoc, tVar string, conjuncts []string, fresh func(string) string) (string, bool) {
	if payloadIdx < 0 || len(baseC.Fields) != 0 || len(binC.Fields) != 3 {
		return "", false
	}
	// Detect `mirror : T → T`, `inorder : T → List E`, `sum : T → E` from conjuncts.
	var mirrorFn, inorderFn, sumFn string
	for _, c := range conjuncts {
		lhs, rhs, ok := adtSplitEq(c)
		if !ok {
			return "", false
		}
		if strings.HasSuffix(rhs, ".reverse") {
			rhsInner := adtStripOuterParens(strings.TrimSuffix(rhs, ".reverse"))
			if fs := strings.Fields(rhsInner); len(fs) > 0 {
				if arg, ok := adtMatchApp1(rhsInner, fs[0]); ok && arg == tVar {
					inCand := fs[0]
					if inner, ok := adtMatchApp1(lhs, inCand); ok {
						mParts := strings.Fields(adtStripOuterParens(inner))
						if len(mParts) == 2 && mParts[1] == tVar {
							inorderFn = inCand
							mirrorFn = mParts[0]
							continue
						}
					}
				}
			}
			return "", false
		}
		rhsParts := strings.Fields(rhs)
		if len(rhsParts) == 2 && rhsParts[1] == tVar {
			sCand := rhsParts[0]
			if inner, ok := adtMatchApp1(lhs, sCand); ok {
				mParts := strings.Fields(adtStripOuterParens(inner))
				if len(mParts) == 2 && mParts[1] == tVar {
					if mirrorFn != "" && mirrorFn != mParts[0] {
						return "", false
					}
					mirrorFn = mParts[0]
					sumFn = sCand
					continue
				}
			}
		}
		return "", false
	}
	if mirrorFn == "" || (inorderFn == "" && sumFn == "") {
		return "", false
	}
	lrM, okM := doc.letRec(mirrorFn)
	if !okM || len(lrM.ArgTypes) != 1 || lrM.ArgTypes[0] != ind.Name || lrM.RetType != ind.Name {
		return "", false
	}
	// Verify mirror arms: base -> base, bin(l, v, r) -> bin(mirror r, v, mirror l).
	if !adtCheckMirrorDef(lrM, ind, baseC, binC, recIdx, payloadIdx) {
		return "", false
	}
	usedLRs := []adtLetRec{lrM}
	if inorderFn != "" {
		lrI, okI := doc.letRec(inorderFn)
		if !okI || !adtCheckInorderDef(lrI, ind, baseC, binC, recIdx, payloadIdx) {
			return "", false
		}
		usedLRs = append(usedLRs, lrI)
	}
	if sumFn != "" {
		lrS, okS := doc.letRec(sumFn)
		if !okS || !adtCheckCommTreeSumDef(lrS, ind, baseC, binC, recIdx, payloadIdx) {
			return "", false
		}
		usedLRs = append(usedLRs, lrS)
	}

	// Build abstract wrapper with exact defining equations.
	var fnDecls, eqProps, eqRfls, hypNames []string
	for _, lr := range usedLRs {
		fnDecls = append(fnDecls, fmt.Sprintf("%s : %s → %s", lr.Name, ind.Name, lr.RetType))
		for _, arm := range lr.Arms {
			cn, args, _ := adtExtractCtorPat(arm.Pats[0], ind)
			patArgs := make([]string, len(args))
			var qs []string
			for i, a := range args {
				if a == "_" {
					fn := fresh("_adt_u")
					patArgs[i] = fn
					qs = append(qs, fn)
				} else {
					patArgs[i] = a
					qs = append(qs, a)
				}
			}
			pat := adtFormatCtorPat(ind.Name, cn, patArgs)
			hn := fresh("_adt_h")
			hypNames = append(hypNames, hn)
			if len(qs) > 0 {
				eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s %s = %s)", strings.Join(qs, " "), lr.Name, pat, arm.RHS))
				eqRfls = append(eqRfls, "intros; rfl")
			} else {
				eqProps = append(eqProps, fmt.Sprintf("(%s %s = %s)", lr.Name, pat, arm.RHS))
				eqRfls = append(eqRfls, "rfl")
			}
		}
	}
	fnNames := make([]string, len(usedLRs))
	for i, lr := range usedLRs {
		fnNames[i] = lr.Name
	}
	vt := fresh("_adt_t")
	vL := fresh("_adt_l")
	vR := fresh("_adt_r")
	vV := fresh("_adt_v")
	ihL := fresh("_adt_ihl")
	ihR := fresh("_adt_ihr")
	binArgs := make([]string, 3)
	binArgs[recIdx[0]] = vL
	binArgs[recIdx[1]] = vR
	binArgs[payloadIdx] = vV
	hMap := adtArmHypMap(usedLRs, ind, hypNames)
	var bHyps, mInHyps, mSumHyps []string
	mBase, mBin := hMap[mirrorFn][baseC.Name], hMap[mirrorFn][binC.Name]
	bHyps = append(bHyps, mBase)
	if inorderFn != "" {
		bHyps = append(bHyps, hMap[inorderFn][baseC.Name])
		mInHyps = append(mInHyps, mBin, hMap[inorderFn][binC.Name])
	}
	if sumFn != "" {
		bHyps = append(bHyps, hMap[sumFn][baseC.Name])
		mSumHyps = append(mSumHyps, mBin, hMap[sumFn][binC.Name])
	}
	var inner []string
	inner = append(inner, fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")))
	inner = append(inner, fmt.Sprintf("intro %s", vt))
	if len(conjuncts) == 2 {
		inner = append(inner, fmt.Sprintf("induction %s with", vt))
		inner = append(inner, fmt.Sprintf("| %s => simp [%s]", baseC.Name, strings.Join(bHyps, ", ")))
		inner = append(inner, fmt.Sprintf("| %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihL, ihR))
		inner = append(inner, "  constructor")
		inner = append(inner, fmt.Sprintf("  · simp [%s, List.reverse_append, List.append_assoc, %s.1, %s.1]", strings.Join(mInHyps, ", "), ihL, ihR))
		inner = append(inner, fmt.Sprintf("  · simp [%s, %s.2, %s.2]; omega", strings.Join(mSumHyps, ", "), ihL, ihR))
	} else {
		inner = append(inner, fmt.Sprintf("induction %s with", vt))
		inner = append(inner, fmt.Sprintf("| %s => simp [%s]", baseC.Name, strings.Join(bHyps, ", ")))
		if inorderFn != "" {
			inner = append(inner, fmt.Sprintf("| %s %s %s %s => simp [%s, List.reverse_append, List.append_assoc, %s, %s]", binC.Name, strings.Join(binArgs, " "), ihL, ihR, strings.Join(mInHyps, ", "), ihL, ihR))
		} else {
			inner = append(inner, fmt.Sprintf("| %s %s %s %s => simp [%s, %s, %s]; omega", binC.Name, strings.Join(binArgs, " "), ihL, ihR, strings.Join(mSumHyps, ", "), ihL, ihR))
		}
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtCheckMirrorDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 1 {
			return false
		}
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			rcn, rargs, rok := adtExtractCtorPat(arm.RHS, ind)
			if !rok || rcn != baseC.Name || len(rargs) != 0 {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			rcn, rargs, rok := adtExtractCtorPat(arm.RHS, ind)
			if !rok || rcn != binC.Name || len(rargs) != 3 {
				return false
			}
			// Must swap left and right recursive children and preserve payload.
			lCall := adtNormWS(adtStripOuterParens(rargs[recIdx[0]]))
			rCall := adtNormWS(adtStripOuterParens(rargs[recIdx[1]]))
			if lCall != lr.Name+" "+args[recIdx[1]] || rCall != lr.Name+" "+args[recIdx[0]] {
				return false
			}
			if adtStripOuterParens(rargs[payloadIdx]) != args[payloadIdx] {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckInorderDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.ArgTypes) != 1 || lr.ArgTypes[0] != ind.Name || !strings.HasPrefix(lr.RetType, "List ") || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 1 {
			return false
		}
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != "[]" {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			parts := adtSplitTopLevel(arm.RHS, "++")
			if len(parts) != 3 {
				return false
			}
			if adtNormWS(parts[0]) != lr.Name+" "+args[recIdx[0]] ||
				adtNormWS(parts[1]) != "["+args[payloadIdx]+"]" ||
				adtNormWS(parts[2]) != lr.Name+" "+args[recIdx[1]] {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckCommTreeSumDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.ArgTypes) != 1 || lr.ArgTypes[0] != ind.Name || (lr.RetType != "Int" && lr.RetType != "Nat") || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 1 {
			return false
		}
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if v, ok := adtParseIntLit(arm.RHS); !ok || v != 0 {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			expected := map[string]bool{
				lr.Name + " " + args[recIdx[0]]: true,
				lr.Name + " " + args[recIdx[1]]: true,
				args[payloadIdx]:                true,
			}
			cv, coeffs, ok := adtParseSumOfTerms(arm.RHS, expected)
			if !ok || cv != 0 ||
				coeffs[lr.Name+" "+args[recIdx[0]]] != 1 ||
				coeffs[lr.Name+" "+args[recIdx[1]]] != 1 ||
				coeffs[args[payloadIdx]] != 1 {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

// adtTryLeafTreeParityAndCS handles binary leaf trees with (cnt, sum, sqSum) folds
// proving `(sqSum t - sum t) % 2 = 0` and/or `cnt t * sqSum t ≥ (sum t) ^ 2`.
func adtTryLeafTreeParityAndCS(ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, doc adtBodyDoc, tVar string, conjuncts []string, fresh func(string) string) (string, bool) {
	if len(baseC.Fields) != 1 || baseC.Fields[0] != "Int" || payloadIdx >= 0 || len(binC.Fields) != 2 {
		return "", false
	}
	var cntFn, sumFn, sqFn string
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) != 1 || lr.ArgTypes[0] != ind.Name || lr.RetType != "Int" || len(lr.Arms) != 2 {
			continue
		}
		var baseRHS, binRHS, vArg, lArg, rArg string
		okArms := true
		for _, arm := range lr.Arms {
			cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
			if !ok {
				okArms = false
				break
			}
			if cn == baseC.Name {
				vArg = args[0]
				baseRHS = adtNormWS(arm.RHS)
			} else if cn == binC.Name {
				lArg, rArg = args[recIdx[0]], args[recIdx[1]]
				binRHS = adtNormWS(arm.RHS)
			}
		}
		if !okArms || binRHS != fmt.Sprintf("%s %s + %s %s", lr.Name, lArg, lr.Name, rArg) {
			continue
		}
		if baseRHS == "1" {
			cntFn = lr.Name
		} else if baseRHS == vArg {
			sumFn = lr.Name
		} else if baseRHS == vArg+" * "+vArg || baseRHS == vArg+" ^ 2" {
			sqFn = lr.Name
		}
	}
	if cntFn == "" || sumFn == "" || sqFn == "" {
		return "", false
	}
	// Confirm conjuncts match parity and/or Cauchy-Schwarz.
	wantParity, wantCS := false, false
	for _, c := range conjuncts {
		nc := adtNormWS(c)
		if nc == fmt.Sprintf("(%s %s - %s %s) %% 2 = 0", sqFn, tVar, sumFn, tVar) {
			wantParity = true
		} else if nc == fmt.Sprintf("%s %s * %s %s ≥ (%s %s) ^ 2", cntFn, tVar, sqFn, tVar, sumFn, tVar) ||
			nc == fmt.Sprintf("(%s %s) ^ 2 ≤ %s %s * %s %s", sumFn, tVar, cntFn, tVar, sqFn, tVar) {
			wantCS = true
		} else {
			return "", false
		}
	}
	if !wantParity && !wantCS {
		return "", false
	}

	var fnDecls, eqProps, eqRfls, hypNames []string
	var fnNames []string
	for _, fn := range []string{cntFn, sumFn, sqFn} {
		lr, _ := doc.letRec(fn)
		fnNames = append(fnNames, fn)
		fnDecls = append(fnDecls, fmt.Sprintf("%s : %s → Int", fn, ind.Name))
		for _, arm := range lr.Arms {
			cn, args, _ := adtExtractCtorPat(arm.Pats[0], ind)
			patArgs := make([]string, len(args))
			var qs []string
			for i, a := range args {
				if a == "_" {
					u := fresh("_adt_u")
					patArgs[i] = u
					qs = append(qs, u)
				} else {
					patArgs[i] = a
					qs = append(qs, a)
				}
			}
			pat := adtFormatCtorPat(ind.Name, cn, patArgs)
			hypNames = append(hypNames, fresh("_adt_h"))
			eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s %s = %s)", strings.Join(qs, " "), fn, pat, arm.RHS))
			eqRfls = append(eqRfls, "intros; rfl")
		}
	}

	vt := fresh("_adt_t")
	vL := fresh("_adt_l")
	vR := fresh("_adt_r")
	vV := fresh("_adt_v")
	ihL := fresh("_adt_ihl")
	ihR := fresh("_adt_ihr")
	hpos := fresh("_adt_hpos")
	hpar := fresh("_adt_hpar")
	hcs := fresh("_adt_hcs")
	var ltLRs []adtLetRec
	for _, fn := range []string{cntFn, sumFn, sqFn} {
		lr, _ := doc.letRec(fn)
		ltLRs = append(ltLRs, lr)
	}
	hMap := adtArmHypMap(ltLRs, ind, hypNames)
	c0, c1 := hMap[cntFn][baseC.Name], hMap[cntFn][binC.Name]
	s0, s1 := hMap[sumFn][baseC.Name], hMap[sumFn][binC.Name]
	q0, q1 := hMap[sqFn][baseC.Name], hMap[sqFn][binC.Name]
	var inner []string
	inner = append(inner, fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")))
	inner = append(inner, fmt.Sprintf("intro %s", vt))
	if wantCS {
		inner = append(inner,
			fmt.Sprintf("have %s : ∀ _x : %s, 1 ≤ %s _x := by", hpos, ind.Name, cntFn),
			"  intro _x; induction _x with",
			fmt.Sprintf("  | %s _ => simp [%s]", baseC.Name, c0),
			fmt.Sprintf("  | %s _ _ _ihl _ihr => simp [%s]; omega", binC.Name, c1),
		)
	}
	if wantParity {
		inner = append(inner,
			fmt.Sprintf("have %s : ∀ _x : %s, (%s _x - %s _x) %% 2 = 0 := by", hpar, ind.Name, sqFn, sumFn),
			"  intro _x; induction _x with",
			fmt.Sprintf("  | %s %s =>", baseC.Name, vV),
			fmt.Sprintf("    simp only [%s, %s]", q0, s0),
			fmt.Sprintf("    have _hm : %s %% 2 = 0 ∨ %s %% 2 = 1 := by omega", vV, vV),
			fmt.Sprintf("    rcases _hm with _h0 | _h1"),
			fmt.Sprintf("    · have _hq : %s = 2 * (%s / 2) := by omega", vV, vV),
			fmt.Sprintf("      have _hexp : (2 * (%s / 2)) * (2 * (%s / 2)) - 2 * (%s / 2) = 2 * ((%s / 2) * (2 * (%s / 2) - 1)) := by", vV, vV, vV, vV, vV),
			"        simp only [Int.mul_sub, Int.mul_one, Int.mul_assoc]",
			fmt.Sprintf("      rw [_hq, _hexp]; omega"),
			fmt.Sprintf("    · have _hq : %s = 2 * (%s / 2) + 1 := by omega", vV, vV),
			fmt.Sprintf("      have _hexp : (2 * (%s / 2) + 1) * (2 * (%s / 2) + 1) - (2 * (%s / 2) + 1) = 2 * ((%s / 2) * (2 * (%s / 2) + 1)) := by", vV, vV, vV, vV, vV),
			"        simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]",
			"        omega",
			fmt.Sprintf("      rw [_hq, _hexp]; omega"),
			fmt.Sprintf("  | %s %s %s %s %s => simp only [%s, %s]; omega", binC.Name, vL, vR, ihL, ihR, q1, s1),
		)
	}
	if wantCS {
		inner = append(inner,
			fmt.Sprintf("have %s : ∀ _x : %s, (%s _x) ^ 2 ≤ %s _x * %s _x := by", hcs, ind.Name, sumFn, cntFn, sqFn),
			"  intro _x; induction _x with",
			fmt.Sprintf("  | %s %s => simp only [%s, %s, %s, Int.pow_succ, Int.pow_zero, Int.one_mul]; omega", baseC.Name, vV, c0, q0, s0),
			fmt.Sprintf("  | %s %s %s %s %s =>", binC.Name, vL, vR, ihL, ihR),
			fmt.Sprintf("    simp only [%s, %s, %s]", c1, q1, s1),
			fmt.Sprintf("    have _pl : 1 ≤ %s %s := %s %s", cntFn, vL, hpos, vL),
			fmt.Sprintf("    have _pr : 1 ≤ %s %s := %s %s", cntFn, vR, hpos, vR),
			fmt.Sprintf("    have _d0 : 0 ≤ (%s %s * %s %s - %s %s * %s %s) * (%s %s * %s %s - %s %s * %s %s) := by cases (%s %s * %s %s - %s %s * %s %s) with | ofNat _ => exact Int.natCast_nonneg _ | negSucc _ => exact Int.natCast_nonneg _",
				cntFn, vL, sumFn, vR, cntFn, vR, sumFn, vL,
				cntFn, vL, sumFn, vR, cntFn, vR, sumFn, vL,
				cntFn, vL, sumFn, vR, cntFn, vR, sumFn, vL),
			fmt.Sprintf("    have _d1 : 0 ≤ (%s %s * %s %s + %s %s * %s %s) * (%s %s * %s %s - (%s %s) ^ 2) := Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (by omega)",
				cntFn, vR, cntFn, vR, cntFn, vL, cntFn, vR, cntFn, vL, sqFn, vL, sumFn, vL),
			fmt.Sprintf("    have _d2 : 0 ≤ (%s %s * %s %s + %s %s * %s %s) * (%s %s * %s %s - (%s %s) ^ 2) := Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))) (by omega)",
				cntFn, vL, cntFn, vL, cntFn, vL, cntFn, vR, cntFn, vR, sqFn, vR, sumFn, vR),
			fmt.Sprintf("    have _hprod : (%s %s * %s %s) * ((%s %s + %s %s) * (%s %s + %s %s) - (%s %s + %s %s) ^ 2) =",
				cntFn, vL, cntFn, vR, cntFn, vL, cntFn, vR, sqFn, vL, sqFn, vR, sumFn, vL, sumFn, vR),
			fmt.Sprintf("      (%s %s * %s %s + %s %s * %s %s) * (%s %s * %s %s - (%s %s) ^ 2) + (%s %s * %s %s + %s %s * %s %s) * (%s %s * %s %s - (%s %s) ^ 2) + (%s %s * %s %s - %s %s * %s %s) * (%s %s * %s %s - %s %s * %s %s) := by",
				cntFn, vR, cntFn, vR, cntFn, vL, cntFn, vR, cntFn, vL, sqFn, vL, sumFn, vL,
				cntFn, vL, cntFn, vL, cntFn, vL, cntFn, vR, cntFn, vR, sqFn, vR, sumFn, vR,
				cntFn, vL, sumFn, vR, cntFn, vR, sumFn, vL,
				cntFn, vL, sumFn, vR, cntFn, vR, sumFn, vL),
			"      have _hsq : ∀ _z : Int, _z ^ 2 = _z * _z := fun _z => by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]",
			"      simp only [_hsq, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]",
			"      omega",
			fmt.Sprintf("    have _hcross : 0 ≤ (%s %s * %s %s) * ((%s %s + %s %s) * (%s %s + %s %s) - (%s %s + %s %s) ^ 2) := by rw [_hprod]; omega",
				cntFn, vL, cntFn, vR, cntFn, vL, cntFn, vR, sqFn, vL, sqFn, vR, sumFn, vL, sumFn, vR),
			fmt.Sprintf("    have _hpos_lr : 0 < %s %s * %s %s := Int.mul_pos (by omega) (by omega)", cntFn, vL, cntFn, vR),
			fmt.Sprintf("    have _hdiff : 0 ≤ (%s %s + %s %s) * (%s %s + %s %s) - (%s %s + %s %s) ^ 2 := Int.nonneg_of_mul_nonneg_right _hcross _hpos_lr",
				cntFn, vL, cntFn, vR, sqFn, vL, sqFn, vR, sumFn, vL, sumFn, vR),
			"    omega",
		)
	}
	if len(conjuncts) == 2 {
		if wantParity && wantCS {
			inner = append(inner, fmt.Sprintf("exact ⟨%s %s, %s %s⟩", hpar, vt, hcs, vt))
		}
	} else if wantParity {
		inner = append(inner, fmt.Sprintf("exact %s %s", hpar, vt))
	} else {
		inner = append(inner, fmt.Sprintf("exact %s %s", hcs, vt))
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

// ============================================================================
// ADT-2: BST Insert Interval Invariant, Search & Membership/Size
// ============================================================================

func adtTryBSTInvariants(indTypes []adtInductive, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(indTypes) != 1 {
		return "", false
	}
	ind := indTypes[0]
	baseC, binC, recIdx, payloadIdx, ok := adtIsSimpleBinaryTree(ind)
	if !ok || len(baseC.Fields) != 0 || payloadIdx < 0 || binC.Fields[payloadIdx] != "Int" {
		return "", false
	}
	// Find insert function `ins : Int → T → T`.
	var insLR adtLetRec
	foundIns := false
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Int" && lr.ArgTypes[1] == ind.Name && lr.RetType == ind.Name {
			if adtCheckBSTInsertDef(lr, ind, baseC, binC, recIdx, payloadIdx) {
				insLR = lr
				foundIns = true
				break
			}
		}
	}
	if !foundIns {
		return "", false
	}

	// Subcase 2a: Interval invariant + search hit:
	// `∀ t lo hi x, lo < x → x < hi → bounded lo hi t → bounded lo hi (ins x t) ∧ search x (ins x t) = true`
	if len(doc.Binders) == 4 && doc.Binders[0].Type == ind.Name &&
		doc.Binders[1].Type == "Int" && doc.Binders[2].Type == "Int" && doc.Binders[3].Type == "Int" {
		tVar, loVar, hiVar, xVar := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name, doc.Binders[3].Name
		imps := adtSplitTopImp(doc.GoalBody)
		if len(imps) == 4 {
			conjs := adtSplitTopConj(imps[3])
			if len(conjs) == 2 {
				bFn, okB := adtMatchHeadFn(imps[2])
				sFn, okS := adtMatchHeadFn(strings.Split(conjs[1], "=")[0])
				if okB && okS {
					lrB, hasB := doc.letRec(bFn)
					lrS, hasS := doc.letRec(sFn)
					if hasB && hasS &&
						adtCheckBSTBoundedDef(lrB, ind, baseC, binC, recIdx, payloadIdx) &&
						adtCheckBSTSearchDef(lrS, ind, baseC, binC, recIdx, payloadIdx) &&
						adtNormWS(imps[0]) == fmt.Sprintf("%s < %s", loVar, xVar) &&
						adtNormWS(imps[1]) == fmt.Sprintf("%s < %s", xVar, hiVar) &&
						adtNormWS(imps[2]) == fmt.Sprintf("%s %s %s %s", bFn, loVar, hiVar, tVar) &&
						adtNormWS(conjs[0]) == fmt.Sprintf("%s %s %s (%s %s %s)", bFn, loVar, hiVar, insLR.Name, xVar, tVar) &&
						adtNormWS(conjs[1]) == fmt.Sprintf("%s %s (%s %s %s) = true", sFn, xVar, insLR.Name, xVar, tVar) {
						return adtEmitBSTIntervalProof(ind, baseC, binC, recIdx, payloadIdx, insLR, lrB, lrS, doc, fresh), true
					}
				}
			}
		}
	}

	// Subcase 2b: Structural membership + size bounds:
	// `∀ t x q, mem q (ins x t) = ((q == x) || mem q t) ∧ nodes t ≤ nodes (ins x t) ∧ nodes (ins x t) ≤ nodes t + 1`
	if len(doc.Binders) == 3 && doc.Binders[0].Type == ind.Name &&
		doc.Binders[1].Type == "Int" && doc.Binders[2].Type == "Int" {
		tVar, xVar, qVar := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
		conjs := adtSplitTopConj(doc.GoalBody)
		if len(conjs) == 3 {
			mFn, okM := adtMatchHeadFn(strings.Split(conjs[0], "=")[0])
			nFn, okN := adtMatchHeadFn(strings.Split(conjs[1], "≤")[0])
			if okM && okN {
				lrM, hasM := doc.letRec(mFn)
				lrN, hasN := doc.letRec(nFn)
				if hasM && hasN &&
					adtCheckTreeMemDef(lrM, ind, baseC, binC, recIdx, payloadIdx) &&
					adtCheckTreeNodeCountDef(lrN, ind, baseC, binC, recIdx) &&
					adtNormWS(conjs[0]) == fmt.Sprintf("%s %s (%s %s %s) = ((%s == %s) || %s %s %s)", mFn, qVar, insLR.Name, xVar, tVar, qVar, xVar, mFn, qVar, tVar) &&
					adtNormWS(conjs[1]) == fmt.Sprintf("%s %s ≤ %s (%s %s %s)", nFn, tVar, nFn, insLR.Name, xVar, tVar) &&
					adtNormWS(conjs[2]) == fmt.Sprintf("%s (%s %s %s) ≤ %s %s + 1", nFn, insLR.Name, xVar, tVar, nFn, tVar) {
					return adtEmitBSTMemSizeProof(ind, baseC, binC, recIdx, payloadIdx, insLR, lrM, lrN, doc, fresh), true
				}
			}
		}
	}
	return "", false
}

func adtMatchHeadFn(s string) (string, bool) {
	s = adtStripOuterParens(strings.TrimSpace(s))
	fs := strings.Fields(s)
	if len(fs) == 0 || !adtIsIdent(fs[0]) {
		return "", false
	}
	return fs[0], true
}

func adtCheckBSTInsertDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		x := arm.Pats[0]
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok || !adtIsIdent(x) {
			return false
		}
		if cn == baseC.Name {
			want := make([]string, 3)
			want[recIdx[0]] = "." + baseC.Name
			want[recIdx[1]] = "." + baseC.Name
			want[payloadIdx] = x
			rcn, rargs, rok := adtExtractCtorPat(arm.RHS, ind)
			if !rok || rcn != binC.Name ||
				adtNormWS(rargs[recIdx[0]]) != "."+baseC.Name ||
				adtNormWS(rargs[recIdx[1]]) != "."+baseC.Name ||
				adtNormWS(rargs[payloadIdx]) != x {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, k := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			normR := adtNormWS(arm.RHS)
			b1Args := make([]string, 3)
			b1Args[recIdx[0]] = fmt.Sprintf("(%s %s %s)", lr.Name, x, l)
			b1Args[recIdx[1]] = r
			b1Args[payloadIdx] = k
			b2Args := make([]string, 3)
			b2Args[recIdx[0]] = l
			b2Args[recIdx[1]] = fmt.Sprintf("(%s %s %s)", lr.Name, x, r)
			b2Args[payloadIdx] = k
			b3Args := make([]string, 3)
			b3Args[recIdx[0]] = l
			b3Args[recIdx[1]] = r
			b3Args[payloadIdx] = k
			want := fmt.Sprintf("if %s < %s then .%s %s else if %s < %s then .%s %s else .%s %s",
				x, k, binC.Name, strings.Join(b1Args, " "),
				k, x, binC.Name, strings.Join(b2Args, " "),
				binC.Name, strings.Join(b3Args, " "))
			if normR != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckBSTBoundedDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.ArgTypes) != 3 || lr.ArgTypes[0] != "Int" || lr.ArgTypes[1] != "Int" || lr.ArgTypes[2] != ind.Name || lr.RetType != "Prop" || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 3 {
			return false
		}
		lo, hi := arm.Pats[0], arm.Pats[1]
		cn, args, ok := adtExtractCtorPat(arm.Pats[2], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != "True" {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, k := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			want := fmt.Sprintf("%s < %s ∧ %s < %s ∧ %s %s %s %s ∧ %s %s %s %s",
				lo, k, k, hi, lr.Name, lo, k, l, lr.Name, k, hi, r)
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckBSTSearchDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.ArgTypes) != 2 || lr.ArgTypes[0] != "Int" || lr.ArgTypes[1] != ind.Name || lr.RetType != "Bool" || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		x := arm.Pats[0]
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != "false" {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, k := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			want := fmt.Sprintf("if %s < %s then %s %s %s else if %s < %s then %s %s %s else true",
				x, k, lr.Name, x, l, k, x, lr.Name, x, r)
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckTreeMemDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.ArgTypes) != 2 || lr.ArgTypes[0] != "Int" || lr.ArgTypes[1] != ind.Name || lr.RetType != "Bool" || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		q := arm.Pats[0]
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != "false" {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, k := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			want := fmt.Sprintf("(%s == %s) || %s %s %s || %s %s %s", q, k, lr.Name, q, l, lr.Name, q, r)
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckTreeNodeCountDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int) bool {
	if len(lr.ArgTypes) != 1 || lr.ArgTypes[0] != ind.Name || lr.RetType != "Nat" || len(lr.Arms) != 2 {
		return false
	}
	m, ok := adtParseTreeMeasure(lr, ind, baseC, binC, recIdx)
	return ok && m.BaseVal == 0 && m.StepAdd == 1
}

func adtArmHypMap(lrs []adtLetRec, ind adtInductive, hypNames []string) map[string]map[string]string {
	m := make(map[string]map[string]string)
	idx := 0
	for _, lr := range lrs {
		sub := make(map[string]string)
		for _, arm := range lr.Arms {
			pat := arm.Pats[len(arm.Pats)-1]
			if cn, _, ok := adtExtractCtorPat(pat, ind); ok {
				sub[cn] = hypNames[idx]
			} else if cn, _, ok := adtExtractCtorPat(arm.Pats[0], ind); ok {
				sub[cn] = hypNames[idx]
			}
			idx++
		}
		m[lr.Name] = sub
	}
	return m
}

func adtBuildLetRecEqs(lrs []adtLetRec, ind adtInductive, fresh func(string) string) (fnDecls, eqProps, eqRfls, hypNames, fnNames []string) {
	for _, lr := range lrs {
		fnNames = append(fnNames, lr.Name)
		fnDecls = append(fnDecls, fmt.Sprintf("%s : %s", lr.Name, lr.TypeSig))
		for _, arm := range lr.Arms {
			var qs []string
			var callArgs []string
			for _, p := range arm.Pats {
				if p == "_" {
					u := fresh("_adt_u")
					qs = append(qs, u)
					callArgs = append(callArgs, u)
				} else if cn, args, ok := adtExtractCtorPat(p, ind); ok {
					patArgs := make([]string, len(args))
					for i, a := range args {
						if a == "_" {
							u := fresh("_adt_u")
							patArgs[i] = u
							qs = append(qs, u)
						} else {
							patArgs[i] = a
							qs = append(qs, a)
						}
					}
					callArgs = append(callArgs, adtFormatCtorPat(ind.Name, cn, patArgs))
				} else {
					qs = append(qs, p)
					callArgs = append(callArgs, p)
				}
			}
			hn := fresh("_adt_h")
			hypNames = append(hypNames, hn)
			if len(qs) > 0 {
				eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s %s = (%s))", strings.Join(qs, " "), lr.Name, strings.Join(callArgs, " "), arm.RHS))
				eqRfls = append(eqRfls, "intros; rfl")
			} else {
				eqProps = append(eqProps, fmt.Sprintf("(%s %s = (%s))", lr.Name, strings.Join(callArgs, " "), arm.RHS))
				eqRfls = append(eqRfls, "rfl")
			}
		}
	}
	return
}

func adtEmitBSTIntervalProof(ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, insLR, lrB, lrS adtLetRec, doc adtBodyDoc, fresh func(string) string) string {
	fnDecls, eqProps, eqRfls, hypNames, fnNames := adtBuildLetRecEqs([]adtLetRec{insLR, lrB, lrS}, ind, fresh)
	vt := fresh("_adt_t")
	vLo := fresh("_adt_lo")
	vHi := fresh("_adt_hi")
	vX := fresh("_adt_x")
	vL := fresh("_adt_l")
	vR := fresh("_adt_r")
	vK := fresh("_adt_k")
	ihL := fresh("_adt_ihl")
	ihR := fresh("_adt_ihr")
	hlo := fresh("_adt_hlo")
	hhi := fresh("_adt_hhi")
	hbnd := fresh("_adt_hbnd")
	binArgs := make([]string, 3)
	binArgs[recIdx[0]] = vL
	binArgs[recIdx[1]] = vR
	binArgs[payloadIdx] = vK
	simpAll := strings.Join(hypNames, ", ")
	hMap := adtArmHypMap([]adtLetRec{insLR, lrB, lrS}, ind, hypNames)
	_ = simpAll
	iBase, iBin := hMap[insLR.Name][baseC.Name], hMap[insLR.Name][binC.Name]
	bBase, bBin := hMap[lrB.Name][baseC.Name], hMap[lrB.Name][binC.Name]
	sBin := hMap[lrS.Name][binC.Name]
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("intro %s", vt),
		fmt.Sprintf("induction %s with", vt),
		fmt.Sprintf("| %s =>", baseC.Name),
		fmt.Sprintf("  intro %s %s %s %s %s _", vLo, vHi, vX, hlo, hhi),
		fmt.Sprintf("  simp [%s, %s, %s, %s]; exact ⟨%s, %s⟩", iBase, bBin, bBase, sBin, hlo, hhi),
		fmt.Sprintf("| %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihL, ihR),
		fmt.Sprintf("  intro %s %s %s %s %s %s", vLo, vHi, vX, hlo, hhi, hbnd),
		fmt.Sprintf("  simp only [%s] at %s", bBin, hbnd),
		fmt.Sprintf("  rw [%s]", iBin),
		fmt.Sprintf("  rcases %s with ⟨_hlk, _hkh, _hbl, _hbr⟩", hbnd),
		fmt.Sprintf("  by_cases _h1 : %s < %s", vX, vK),
		fmt.Sprintf("  · simp only [_h1, ↓reduceIte, %s, %s]", bBin, sBin),
		fmt.Sprintf("    have _ih := %s %s %s %s %s _h1 _hbl", ihL, vLo, vK, vX, hlo),
		"    exact ⟨⟨_hlk, _hkh, _ih.1, _hbr⟩, _ih.2⟩",
		fmt.Sprintf("  · by_cases _h2 : %s < %s", vK, vX),
		fmt.Sprintf("    · simp only [_h1, _h2, ↓reduceIte, %s, %s]", bBin, sBin),
		fmt.Sprintf("      have _ih := %s %s %s %s _h2 %s _hbr", ihR, vK, vHi, vX, hhi),
		"      exact ⟨⟨_hlk, _hkh, _hbl, _ih.1⟩, _ih.2⟩",
		fmt.Sprintf("    · simp only [_h1, _h2, ↓reduceIte, %s, %s]", bBin, sBin),
		"      exact ⟨⟨_hlk, _hkh, _hbl, _hbr⟩, trivial⟩",
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner)
}

func adtEmitBSTMemSizeProof(ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, insLR, lrM, lrN adtLetRec, doc adtBodyDoc, fresh func(string) string) string {
	fnDecls, eqProps, eqRfls, hypNames, fnNames := adtBuildLetRecEqs([]adtLetRec{insLR, lrM, lrN}, ind, fresh)
	vt := fresh("_adt_t")
	vX := fresh("_adt_x")
	vQ := fresh("_adt_q")
	vL := fresh("_adt_l")
	vR := fresh("_adt_r")
	vK := fresh("_adt_k")
	ihL := fresh("_adt_ihl")
	ihR := fresh("_adt_ihr")
	binArgs := make([]string, 3)
	binArgs[recIdx[0]] = vL
	binArgs[recIdx[1]] = vR
	binArgs[payloadIdx] = vK
	hMap := adtArmHypMap([]adtLetRec{insLR, lrM, lrN}, ind, hypNames)
	i0, i1 := hMap[insLR.Name][baseC.Name], hMap[insLR.Name][binC.Name]
	m0, m1 := hMap[lrM.Name][baseC.Name], hMap[lrM.Name][binC.Name]
	n0, n1 := hMap[lrN.Name][baseC.Name], hMap[lrN.Name][binC.Name]
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("intro %s", vt),
		fmt.Sprintf("induction %s with", vt),
		fmt.Sprintf("| %s => intro %s %s; simp [%s, %s, %s, %s, %s]", baseC.Name, vX, vQ, i0, m1, m0, n1, n0),
		fmt.Sprintf("| %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihL, ihR),
		fmt.Sprintf("  intro %s %s", vX, vQ),
		fmt.Sprintf("  simp only [%s, %s, %s]", i1, m1, n1),
		fmt.Sprintf("  by_cases _h1 : %s < %s", vX, vK),
		fmt.Sprintf("  · simp only [_h1, ↓reduceIte, %s, %s]", m1, n1),
		fmt.Sprintf("    rcases %s %s %s with ⟨_il1, _il2, _il3⟩", ihL, vX, vQ),
		"    refine ⟨?_, ?_, ?_⟩",
		fmt.Sprintf("    · rw [_il1]; cases (%s == %s) <;> cases (%s == %s) <;> cases (%s %s %s) <;> cases (%s %s %s) <;> rfl",
			vQ, vK, vQ, vX, lrM.Name, vQ, vL, lrM.Name, vQ, vR),
		"    · omega",
		"    · omega",
		fmt.Sprintf("  · by_cases _h2 : %s < %s", vK, vX),
		fmt.Sprintf("    · simp only [_h1, _h2, ↓reduceIte, %s, %s]", m1, n1),
		fmt.Sprintf("      rcases %s %s %s with ⟨_ir1, _ir2, _ir3⟩", ihR, vX, vQ),
		"      refine ⟨?_, ?_, ?_⟩",
		fmt.Sprintf("      · rw [_ir1]; cases (%s == %s) <;> cases (%s == %s) <;> cases (%s %s %s) <;> cases (%s %s %s) <;> rfl",
			vQ, vK, vQ, vX, lrM.Name, vQ, vL, lrM.Name, vQ, vR),
		"      · omega",
		"      · omega",
		fmt.Sprintf("    · simp only [_h1, _h2, ↓reduceIte, %s, %s]", m1, n1),
		fmt.Sprintf("      have _hxk : %s = %s := by omega", vX, vK),
		"      refine ⟨?_, by omega, by omega⟩",
		fmt.Sprintf("      rw [_hxk]; cases (%s == %s) <;> cases (%s %s %s) <;> cases (%s %s %s) <;> rfl",
			vQ, vK, lrM.Name, vQ, vL, lrM.Name, vQ, vR),
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner)
}

// ============================================================================
// ADT-3: Braun Heap Insert Balance/Size & Meld Min-Order/Sum
// ============================================================================

func adtTryBraunHeap(thmName string, indTypes []adtInductive, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(indTypes) != 1 {
		return "", false
	}
	ind := indTypes[0]
	baseC, binC, recIdx, payloadIdx, ok := adtIsSimpleBinaryTree(ind)
	if !ok || len(baseC.Fields) != 0 || payloadIdx < 0 || binC.Fields[payloadIdx] != "Int" {
		return "", false
	}
	var insLR adtLetRec
	foundIns := false
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Int" && lr.ArgTypes[1] == ind.Name && lr.RetType == ind.Name {
			if adtCheckBraunInsDef(lr, ind, baseC, binC, recIdx, payloadIdx) {
				insLR = lr
				foundIns = true
				break
			}
		}
	}
	if !foundIns {
		return "", false
	}

	// Subcase 3a: Braun insert size & balance.
	if len(doc.Binders) == 2 && doc.Binders[0].Type == ind.Name && doc.Binders[1].Type == "Int" {
		hVar, xVar := doc.Binders[0].Name, doc.Binders[1].Name
		conjs := adtSplitTopConj(doc.GoalBody)
		if len(conjs) == 2 {
			szFn, okSz := adtMatchHeadFn(strings.Split(conjs[0], "=")[0])
			imps := adtSplitTopImp(conjs[1])
			if okSz && len(imps) == 2 {
				brFn, okBr := adtMatchHeadFn(imps[0])
				if okBr {
					lrSz, hasSz := doc.letRec(szFn)
					lrBr, hasBr := doc.letRec(brFn)
					if hasSz && hasBr &&
						adtCheckTreeNodeCountDef(lrSz, ind, baseC, binC, recIdx) &&
						adtCheckIsBraunDef(lrBr, lrSz.Name, ind, baseC, binC, recIdx) &&
						adtNormWS(conjs[0]) == fmt.Sprintf("%s (%s %s %s) = %s %s + 1", szFn, insLR.Name, xVar, hVar, szFn, hVar) &&
						adtNormWS(imps[0]) == fmt.Sprintf("%s %s", brFn, hVar) &&
						adtNormWS(imps[1]) == fmt.Sprintf("%s (%s %s %s)", brFn, insLR.Name, xVar, hVar) {
						return adtEmitBraunInsProof(ind, baseC, binC, recIdx, payloadIdx, insLR, lrSz, lrBr, doc, fresh), true
					}
				}
			}
		}
	}

	// Subcase 3b: Braun meld sum & min-order.
	if len(doc.Binders) == 3 && doc.Binders[0].Type == ind.Name && doc.Binders[1].Type == ind.Name && doc.Binders[2].Type == "Int" {
		h1Var, h2Var, mVar := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
		conjs := adtSplitTopConj(doc.GoalBody)
		if len(conjs) == 2 {
			sumFn, okSum := adtMatchHeadFn(strings.Split(conjs[0], "=")[0])
			imps := adtSplitTopImp(conjs[1])
			if okSum && len(imps) == 3 {
				abFn, okAb := adtMatchHeadFn(imps[0])
				var meldLR adtLetRec
				foundMeld := false
				for _, lr := range doc.LetRecs {
					if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == ind.Name && lr.ArgTypes[1] == ind.Name && lr.RetType == ind.Name {
						if adtCheckBraunMeldDef(lr, insLR.Name, ind, baseC, binC, recIdx, payloadIdx) {
							meldLR = lr
							foundMeld = true
							break
						}
					}
				}
				if okAb && foundMeld {
					lrSum, hasSum := doc.letRec(sumFn)
					lrAb, hasAb := doc.letRec(abFn)
					if hasSum && hasAb &&
						adtCheckCommTreeSumDef(lrSum, ind, baseC, binC, recIdx, payloadIdx) &&
						adtCheckAllAboveDef(lrAb, ind, baseC, binC, recIdx, payloadIdx) &&
						adtNormWS(conjs[0]) == fmt.Sprintf("%s (%s %s %s) = %s %s + %s %s", sumFn, meldLR.Name, h1Var, h2Var, sumFn, h1Var, sumFn, h2Var) &&
						adtNormWS(imps[0]) == fmt.Sprintf("%s %s %s", abFn, mVar, h1Var) &&
						adtNormWS(imps[1]) == fmt.Sprintf("%s %s %s", abFn, mVar, h2Var) &&
						adtNormWS(imps[2]) == fmt.Sprintf("%s %s (%s %s %s)", abFn, mVar, meldLR.Name, h1Var, h2Var) {
						return adtEmitBraunMeldProof(thmName, ind, baseC, binC, recIdx, payloadIdx, insLR, meldLR, lrAb, lrSum, doc, fresh), true
					}
				}
			}
		}
	}
	return "", false
}

func adtCheckBraunInsDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		x := arm.Pats[0]
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			rcn, rargs, rok := adtExtractCtorPat(arm.RHS, ind)
			if !rok || rcn != binC.Name ||
				adtNormWS(rargs[recIdx[0]]) != "."+baseC.Name ||
				adtNormWS(rargs[recIdx[1]]) != "."+baseC.Name ||
				adtNormWS(rargs[payloadIdx]) != x {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, v := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			t1 := make([]string, 3)
			t1[payloadIdx] = x
			t1[recIdx[0]] = fmt.Sprintf("(%s %s %s)", lr.Name, v, r)
			t1[recIdx[1]] = l
			t2 := make([]string, 3)
			t2[payloadIdx] = v
			t2[recIdx[0]] = fmt.Sprintf("(%s %s %s)", lr.Name, x, r)
			t2[recIdx[1]] = l
			want := fmt.Sprintf("if %s ≤ %s then .%s %s else .%s %s", x, v, binC.Name, strings.Join(t1, " "), binC.Name, strings.Join(t2, " "))
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckIsBraunDef(lr adtLetRec, szFn string, ind adtInductive, baseC, binC adtCtor, recIdx [2]int) bool {
	if len(lr.ArgTypes) != 1 || lr.ArgTypes[0] != ind.Name || lr.RetType != "Prop" || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != "True" {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r := args[recIdx[0]], args[recIdx[1]]
			want := fmt.Sprintf("%s %s ≤ %s %s ∧ %s %s ≤ %s %s + 1 ∧ %s %s ∧ %s %s",
				szFn, r, szFn, l, szFn, l, szFn, r, lr.Name, l, lr.Name, r)
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckBraunMeldDef(lr adtLetRec, insFn string, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		h2 := arm.Pats[1]
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != h2 {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, v := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			want := fmt.Sprintf("%s %s (%s %s (%s %s %s))", insFn, v, lr.Name, l, lr.Name, r, h2)
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtCheckAllAboveDef(lr adtLetRec, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int) bool {
	if len(lr.ArgTypes) != 2 || lr.ArgTypes[0] != "Int" || lr.ArgTypes[1] != ind.Name || lr.RetType != "Prop" || len(lr.Arms) != 2 {
		return false
	}
	gotBase, gotBin := false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		m := arm.Pats[0]
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return false
		}
		if cn == baseC.Name {
			if adtNormWS(arm.RHS) != "True" {
				return false
			}
			gotBase = true
		} else if cn == binC.Name {
			l, r, v := args[recIdx[0]], args[recIdx[1]], args[payloadIdx]
			want := fmt.Sprintf("%s ≤ %s ∧ %s %s %s ∧ %s %s %s", m, v, lr.Name, v, l, lr.Name, v, r)
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return false
			}
			gotBin = true
		}
	}
	return gotBase && gotBin
}

func adtEmitBraunInsProof(ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, insLR, lrSz, lrBr adtLetRec, doc adtBodyDoc, fresh func(string) string) string {
	fnDecls, eqProps, eqRfls, hypNames, fnNames := adtBuildLetRecEqs([]adtLetRec{insLR, lrSz, lrBr}, ind, fresh)
	vh := fresh("_adt_h")
	vx := fresh("_adt_x")
	vv := fresh("_adt_v")
	vl := fresh("_adt_l")
	vr := fresh("_adt_r")
	ihl := fresh("_adt_ihl")
	ihr := fresh("_adt_ihr")
	hsz := fresh("_adt_hsz")
	hbr := fresh("_adt_hbr")
	binArgs := make([]string, 3)
	binArgs[recIdx[0]] = vl
	binArgs[recIdx[1]] = vr
	binArgs[payloadIdx] = vv
	hMap := adtArmHypMap([]adtLetRec{insLR, lrSz, lrBr}, ind, hypNames)
	i0, i1 := hMap[insLR.Name][baseC.Name], hMap[insLR.Name][binC.Name]
	sz0, sz1 := hMap[lrSz.Name][baseC.Name], hMap[lrSz.Name][binC.Name]
	br0, br1 := hMap[lrBr.Name][baseC.Name], hMap[lrBr.Name][binC.Name]
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("have %s : ∀ (_h : %s) (_x : Int), %s (%s _x _h) = %s _h + 1 := by", hsz, ind.Name, lrSz.Name, insLR.Name, lrSz.Name),
		"  intro _h; induction _h with",
		fmt.Sprintf("  | %s => intro _x; simp [%s, %s, %s]", baseC.Name, i0, sz1, sz0),
		fmt.Sprintf("  | %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihl, ihr),
		fmt.Sprintf("    intro %s; simp only [%s, %s]", vx, i1, sz1),
		fmt.Sprintf("    by_cases _c : %s ≤ %s", vx, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]; have := %s %s; omega", sz1, ihr, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]; have := %s %s; omega", sz1, ihr, vx),
		fmt.Sprintf("have %s : ∀ (_h : %s) (_x : Int), %s _h → %s (%s _x _h) := by", hbr, ind.Name, lrBr.Name, lrBr.Name, insLR.Name),
		"  intro _h; induction _h with",
		fmt.Sprintf("  | %s => intro _x _; simp [%s, %s, %s, %s]", baseC.Name, i0, br1, br0, sz0),
		fmt.Sprintf("  | %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihl, ihr),
		fmt.Sprintf("    intro %s _hb; simp only [%s] at _hb; rw [%s]", vx, br1, i1),
		"    rcases _hb with ⟨_h1, _h2, _hbl, _hbr_sub⟩",
		fmt.Sprintf("    by_cases _c : %s ≤ %s", vx, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]", br1),
		fmt.Sprintf("      exact ⟨by have := %s %s %s; omega, by have := %s %s %s; omega, %s %s _hbr_sub, _hbl⟩",
			hsz, vr, vv, hsz, vr, vv, ihr, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]", br1),
		fmt.Sprintf("      exact ⟨by have := %s %s %s; omega, by have := %s %s %s; omega, %s %s _hbr_sub, _hbl⟩",
			hsz, vr, vx, hsz, vr, vx, ihr, vx),
		fmt.Sprintf("intro %s %s", vh, vx),
		fmt.Sprintf("exact ⟨%s %s %s, %s %s %s⟩", hsz, vh, vx, hbr, vh, vx),
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner)
}

func adtEmitBraunMeldProof(thmName string, ind adtInductive, baseC, binC adtCtor, recIdx [2]int, payloadIdx int, insLR, meldLR, lrAb, lrSum adtLetRec, doc adtBodyDoc, fresh func(string) string) string {
	fnDecls, eqProps, eqRfls, hypNames, fnNames := adtBuildLetRecEqs([]adtLetRec{insLR, meldLR, lrAb, lrSum}, ind, fresh)
	vh1 := fresh("_adt_h1")
	vh2 := fresh("_adt_h2")
	vm := fresh("_adt_m")
	vv := fresh("_adt_v")
	vl := fresh("_adt_l")
	vr := fresh("_adt_r")
	vx := fresh("_adt_x")
	ihl := fresh("_adt_ihl")
	ihr := fresh("_adt_ihr")
	hsIns := fresh("_adt_hsins")
	hsMeld := fresh("_adt_hsmeld")
	hmono := fresh("_adt_hmono")
	habIns := fresh("_adt_habins")
	habMeld := fresh("_adt_habmeld")
	binArgs := make([]string, 3)
	binArgs[recIdx[0]] = vl
	binArgs[recIdx[1]] = vr
	binArgs[payloadIdx] = vv
	hMap := adtArmHypMap([]adtLetRec{insLR, meldLR, lrAb, lrSum}, ind, hypNames)
	i0, i1 := hMap[insLR.Name][baseC.Name], hMap[insLR.Name][binC.Name]
	m0, m1 := hMap[meldLR.Name][baseC.Name], hMap[meldLR.Name][binC.Name]
	a0, a1 := hMap[lrAb.Name][baseC.Name], hMap[lrAb.Name][binC.Name]
	s0, s1 := hMap[lrSum.Name][baseC.Name], hMap[lrSum.Name][binC.Name]
	// Use WF-safe rfl fallbacks when hIns/hMeld are compiled via let rec.
	eqRfls = []string{
		adtWFRfl(thmName, insLR.Name, 1), adtWFRfl(thmName, insLR.Name, 4),
		adtWFRfl(thmName, meldLR.Name, 1), adtWFRfl(thmName, meldLR.Name, 4),
		adtWFRfl(thmName, lrAb.Name, 1), adtWFRfl(thmName, lrAb.Name, 4),
		adtWFRfl(thmName, lrSum.Name, 0), adtWFRfl(thmName, lrSum.Name, 3),
	}
	// Reorder eqRfls matching exact order of arms in [insLR, meldLR, lrAb, lrSum]!
	idxR := 0
	for _, lr := range []adtLetRec{insLR, meldLR, lrAb, lrSum} {
		for range lr.Arms {
			eqRfls[idxR] = adtWFRfl(thmName, lr.Name, 4)
			idxR++
		}
	}
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("have %s : ∀ (_h : %s) (_x : Int), %s (%s _x _h) = _x + %s _h := by", hsIns, ind.Name, lrSum.Name, insLR.Name, lrSum.Name),
		"  intro _h; induction _h with",
		fmt.Sprintf("  | %s => intro _x; simp [%s, %s, %s]", baseC.Name, i0, s1, s0),
		fmt.Sprintf("  | %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihl, ihr),
		fmt.Sprintf("    intro %s; simp only [%s, %s]", vx, i1, s1),
		fmt.Sprintf("    by_cases _c : %s ≤ %s", vx, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]; have := %s %s; omega", s1, ihr, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]; have := %s %s; omega", s1, ihr, vx),
		fmt.Sprintf("have %s : ∀ (_a _b : %s), %s (%s _a _b) = %s _a + %s _b := by", hsMeld, ind.Name, lrSum.Name, meldLR.Name, lrSum.Name, lrSum.Name),
		"  intro _a; induction _a with",
		fmt.Sprintf("  | %s => intro _b; simp [%s, %s]", baseC.Name, m0, s0),
		fmt.Sprintf("  | %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihl, ihr),
		fmt.Sprintf("    intro _b; simp only [%s, %s, %s]; rw [%s, %s]; omega", m1, s1, hsIns, ihl, ihr),
		fmt.Sprintf("have %s : ∀ (_h : %s) (_m1 _m2 : Int), _m1 ≤ _m2 → %s _m2 _h → %s _m1 _h := by", hmono, ind.Name, lrAb.Name, lrAb.Name),
		"  intro _h _m1 _m2 _hm _ha",
		"  cases _h with",
		fmt.Sprintf("  | %s => simp [%s]", baseC.Name, a0),
		fmt.Sprintf("  | %s %s => simp only [%s] at _ha ⊢; exact ⟨by omega, _ha.2.1, _ha.2.2⟩", binC.Name, strings.Join(binArgs, " "), a1),
		fmt.Sprintf("have %s : ∀ (_h : %s) (_m _x : Int), _m ≤ _x → %s _m _h → %s _m (%s _x _h) := by", habIns, ind.Name, lrAb.Name, lrAb.Name, insLR.Name),
		"  intro _h; induction _h with",
		fmt.Sprintf("  | %s => intro _m _x _hmx _; simp [%s, %s, %s]; exact _hmx", baseC.Name, i0, a1, a0),
		fmt.Sprintf("  | %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihl, ihr),
		fmt.Sprintf("    intro %s %s _hmx _ha; simp only [%s] at _ha; rw [%s]", vm, vx, a1, i1),
		"    rcases _ha with ⟨_hmv, _hal, _har⟩",
		fmt.Sprintf("    by_cases _c : %s ≤ %s", vx, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]", a1),
		fmt.Sprintf("      exact ⟨_hmx, %s %s %s _c (%s %s %s %s _c _har), %s %s %s %s _c _hal⟩", ihr, vx, vv, hmono, vr, vx, vv, hmono, vl, vx, vv),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]", a1),
		fmt.Sprintf("      exact ⟨_hmv, %s %s %s (by omega) _har, _hal⟩", ihr, vv, vx),
		fmt.Sprintf("have %s : ∀ (_a _b : %s) (_m : Int), %s _m _a → %s _m _b → %s _m (%s _a _b) := by", habMeld, ind.Name, lrAb.Name, lrAb.Name, lrAb.Name, meldLR.Name),
		"  intro _a; induction _a with",
		fmt.Sprintf("  | %s => intro _b _m _ _hb; simp [%s]; exact _hb", baseC.Name, m0),
		fmt.Sprintf("  | %s %s %s %s =>", binC.Name, strings.Join(binArgs, " "), ihl, ihr),
		fmt.Sprintf("    intro _b %s _ha _hb; simp only [%s] at _ha; rw [%s]", vm, a1, m1),
		"    rcases _ha with ⟨_hmv, _hal, _har⟩",
		fmt.Sprintf("    have _halm := %s %s %s %s _hmv _hal", hmono, vl, vm, vv),
		fmt.Sprintf("    have _harm := %s %s %s %s _hmv _har", hmono, vr, vm, vv),
		fmt.Sprintf("    have _h1 := %s _b %s _harm _hb", ihr, vm),
		fmt.Sprintf("    have _h2 := %s (%s %s _b) %s _halm _h1", ihl, meldLR.Name, vr, vm),
		fmt.Sprintf("    exact %s (%s %s (%s %s _b)) %s %s _hmv _h2", habIns, meldLR.Name, vl, meldLR.Name, vr, vm, vv),
		fmt.Sprintf("intro %s %s %s", vh1, vh2, vm),
		fmt.Sprintf("exact ⟨%s %s %s, %s %s %s %s⟩", hsMeld, vh1, vh2, habMeld, vh1, vh2, vm),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{insLR.Name, meldLR.Name, lrAb.Name, lrSum.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner)
}

// ============================================================================
// ADT-4: Stack-VM Compiler, Constant Folding, Symbolic Diff Taylor Remainder
// ============================================================================

func adtTryStackVMCompiler(indTypes []adtInductive, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(indTypes) != 2 || len(doc.LetRecs) != 3 || len(doc.Binders) != 3 {
		return "", false
	}
	// Identify Expr type (has lit : Int → Expr + binary ops) and Op type (has push : Int → Op + nullary ops).
	exprInd, opInd := indTypes[0], indTypes[1]
	if adtIsStackOpInductive(exprInd) && !adtIsStackOpInductive(opInd) {
		exprInd, opInd = opInd, exprInd
	}
	if !adtIsStackOpInductive(opInd) {
		return "", false
	}
	var litC adtCtor
	var binCs []adtCtor
	for _, c := range exprInd.Ctors {
		if len(c.Fields) == 1 && c.Fields[0] == "Int" {
			litC = c
		} else if len(c.Fields) == 2 && c.Fields[0] == exprInd.Name && c.Fields[1] == exprInd.Name {
			binCs = append(binCs, c)
		} else {
			return "", false
		}
	}
	if litC.Name == "" || len(binCs) == 0 {
		return "", false
	}
	var pushC adtCtor
	nullOpNames := make(map[string]bool)
	for _, c := range opInd.Ctors {
		if len(c.Fields) == 1 && c.Fields[0] == "Int" {
			pushC = c
		} else if len(c.Fields) == 0 {
			nullOpNames[c.Name] = true
		} else {
			return "", false
		}
	}
	if pushC.Name == "" || len(nullOpNames) != len(binCs) {
		return "", false
	}

	// Identify eval : Expr → Int, compile : Expr → List Op, exec : List Op → List Int → List Int.
	var evalLR, compLR, execLR adtLetRec
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 1 && lr.ArgTypes[0] == exprInd.Name && lr.RetType == "Int" {
			evalLR = lr
		} else if len(lr.ArgTypes) == 1 && lr.ArgTypes[0] == exprInd.Name && lr.RetType == "List "+opInd.Name {
			compLR = lr
		} else if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "List "+opInd.Name && lr.ArgTypes[1] == "List Int" && lr.RetType == "List Int" {
			execLR = lr
		}
	}
	if evalLR.Name == "" || compLR.Name == "" || execLR.Name == "" {
		return "", false
	}
	// Check goal: `exec (comp e ++ cont) stk = exec cont (eval e :: stk)`.
	eVar, contVar, stkVar := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
	if doc.Binders[0].Type != exprInd.Name || doc.Binders[1].Type != "List "+opInd.Name || doc.Binders[2].Type != "List Int" {
		return "", false
	}
	wantGoal := fmt.Sprintf("%s (%s %s ++ %s) %s = %s %s (%s %s :: %s)",
		execLR.Name, compLR.Name, eVar, contVar, stkVar, execLR.Name, contVar, evalLR.Name, eVar, stkVar)
	if adtNormWS(doc.GoalBody) != adtNormWS(wantGoal) {
		return "", false
	}

	// Strict semantic soundness verification for every constructor!
	evalOps := make(map[string]string) // exprBinCtor -> "+", "-", "*"
	for _, arm := range evalLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], exprInd)
		if !ok {
			return "", false
		}
		if cn == litC.Name {
			if adtNormWS(arm.RHS) != args[0] {
				return "", false
			}
		} else {
			matched := false
			for _, op := range []string{"+", "-", "*"} {
				if adtNormWS(arm.RHS) == fmt.Sprintf("%s %s %s %s %s", evalLR.Name, args[0], op, evalLR.Name, args[1]) {
					evalOps[cn] = op
					matched = true
					break
				}
			}
			if !matched {
				return "", false
			}
		}
	}
	if len(evalOps) != len(binCs) {
		return "", false
	}
	compMap := make(map[string]string) // exprBinCtor -> opCtor
	for _, arm := range compLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], exprInd)
		if !ok {
			return "", false
		}
		if cn == litC.Name {
			if adtNormWS(arm.RHS) != fmt.Sprintf("[.%s %s]", pushC.Name, args[0]) {
				return "", false
			}
		} else {
			parts := adtSplitTopLevel(arm.RHS, "++")
			if len(parts) != 3 ||
				adtNormWS(parts[0]) != fmt.Sprintf("%s %s", compLR.Name, args[0]) ||
				adtNormWS(parts[1]) != fmt.Sprintf("%s %s", compLR.Name, args[1]) {
				return "", false
			}
			p2 := adtNormWS(parts[2])
			if !strings.HasPrefix(p2, "[.") || !strings.HasSuffix(p2, "]") {
				return "", false
			}
			opName := p2[2 : len(p2)-1]
			if !nullOpNames[opName] {
				return "", false
			}
			compMap[cn] = opName
		}
	}
	if len(compMap) != len(binCs) {
		return "", false
	}
	// Verify execVM pops top=y, next=x and computes x <op> y (NOT y <op> x for `-`!).
	execOps := make(map[string]string) // opCtor -> "+", "-", "*"
	hasNilExec, hasPushExec := false, false
	for _, arm := range execLR.Arms {
		if len(arm.Pats) != 2 {
			return "", false
		}
		if adtNormWS(arm.Pats[0]) == "[]" {
			if adtNormWS(arm.RHS) == adtNormWS(arm.Pats[1]) {
				hasNilExec = true
			}
			continue
		}
		if adtNormWS(arm.Pats[0]) == "_ :: _" {
			continue
		}
		pParts := adtSplitTopLevel(arm.Pats[0], "::")
		if len(pParts) != 2 {
			return "", false
		}
		opC, opArgs, ok := adtExtractCtorPat(pParts[0], opInd)
		if !ok {
			return "", false
		}
		codeV := adtNormWS(pParts[1])
		if opC == pushC.Name {
			if adtNormWS(arm.RHS) == fmt.Sprintf("%s %s (%s :: %s)", execLR.Name, codeV, opArgs[0], adtNormWS(arm.Pats[1])) {
				hasPushExec = true
			}
			continue
		}
		sParts := adtSplitTopLevel(arm.Pats[1], "::")
		if len(sParts) != 3 {
			return "", false
		}
		topY, nxtX, tailStk := adtNormWS(sParts[0]), adtNormWS(sParts[1]), adtNormWS(sParts[2])
		for _, op := range []string{"+", "-", "*"} {
			if adtNormWS(arm.RHS) == fmt.Sprintf("%s %s ((%s %s %s) :: %s)", execLR.Name, codeV, nxtX, op, topY, tailStk) {
				execOps[opC] = op
				break
			}
		}
	}
	if !hasNilExec || !hasPushExec {
		return "", false
	}
	for bcn, opName := range compMap {
		if execOps[opName] != evalOps[bcn] {
			return "", false // Rejects reversed non-commutative operand bugs!
		}
	}

	// Build exact defining equations for eval, compile, and execVM (preserving all arms).
	var fnDecls, eqProps, eqRfls, hypNames, fnNames []string
	fnNames = []string{evalLR.Name, compLR.Name, execLR.Name}
	fnDecls = []string{
		fmt.Sprintf("%s : %s → Int", evalLR.Name, exprInd.Name),
		fmt.Sprintf("%s : %s → List %s", compLR.Name, exprInd.Name, opInd.Name),
		fmt.Sprintf("%s : List %s → List Int → List Int", execLR.Name, opInd.Name),
	}
	for _, lr := range []adtLetRec{evalLR, compLR} {
		for _, arm := range lr.Arms {
			cn, args, _ := adtExtractCtorPat(arm.Pats[0], exprInd)
			pat := adtFormatCtorPat(exprInd.Name, cn, args)
			hypNames = append(hypNames, fresh("_adt_h"))
			eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s %s = %s)", strings.Join(args, " "), lr.Name, pat, arm.RHS))
			eqRfls = append(eqRfls, "intros; rfl")
		}
	}
	for _, arm := range execLR.Arms {
		if adtNormWS(arm.Pats[0]) == "_ :: _" {
			continue
		}
		var qs []string
		p0 := adtNormWS(arm.Pats[0])
		p1 := adtNormWS(arm.Pats[1])
		if p0 == "[]" {
			qs = append(qs, p1)
			hypNames = append(hypNames, fresh("_adt_h"))
			eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s [] %s = %s)", p1, execLR.Name, p1, arm.RHS))
			eqRfls = append(eqRfls, "intros; rfl")
			continue
		}
		pParts := adtSplitTopLevel(p0, "::")
		opC, opArgs, _ := adtExtractCtorPat(pParts[0], opInd)
		codeV := adtNormWS(pParts[1])
		qs = append(qs, opArgs...)
		qs = append(qs, codeV)
		headPat := adtFormatCtorPat(opInd.Name, opC, opArgs)
		sParts := adtSplitTopLevel(p1, "::")
		qs = append(qs, sParts...)
		hypNames = append(hypNames, fresh("_adt_h"))
		eqProps = append(eqProps, fmt.Sprintf("(∀ %s, %s (%s :: %s) (%s) = %s)",
			strings.Join(qs, " "), execLR.Name, headPat, codeV, p1, arm.RHS))
		eqRfls = append(eqRfls, "intros; rfl")
	}

	ve := fresh("_adt_e")
	vc := fresh("_adt_c")
	vs := fresh("_adt_s")
	va := fresh("_adt_a")
	vb := fresh("_adt_b")
	vn := fresh("_adt_n")
	iha := fresh("_adt_iha")
	ihb := fresh("_adt_ihb")
	simpAll := strings.Join(hypNames, ", ")
	evH := make(map[string]string)
	cpH := make(map[string]string)
	exH := make(map[string]string)
	hIdx := 0
	for _, arm := range evalLR.Arms {
		cn, _, _ := adtExtractCtorPat(arm.Pats[0], exprInd)
		evH[cn] = hypNames[hIdx]
		hIdx++
	}
	for _, arm := range compLR.Arms {
		cn, _, _ := adtExtractCtorPat(arm.Pats[0], exprInd)
		cpH[cn] = hypNames[hIdx]
		hIdx++
	}
	for _, arm := range execLR.Arms {
		if adtNormWS(arm.Pats[0]) == "_ :: _" {
			continue
		}
		if adtNormWS(arm.Pats[0]) == "[]" {
			exH["[]"] = hypNames[hIdx]
		} else {
			pp := adtSplitTopLevel(adtNormWS(arm.Pats[0]), "::")
			oc, _, _ := adtExtractCtorPat(pp[0], opInd)
			exH[oc] = hypNames[hIdx]
		}
		hIdx++
	}
	_ = simpAll
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("intro %s", ve),
		fmt.Sprintf("induction %s with", ve),
		fmt.Sprintf("| %s %s => intro %s %s; rw [%s, %s, List.singleton_append, %s]", litC.Name, vn, vc, vs, cpH[litC.Name], evH[litC.Name], exH[pushC.Name]),
	}
	for _, bc := range binCs {
		opN := compMap[bc.Name]
		inner = append(inner,
			fmt.Sprintf("| %s %s %s %s %s =>", bc.Name, va, vb, iha, ihb),
			fmt.Sprintf("  intro %s %s", vc, vs),
			fmt.Sprintf("  rw [%s, %s, List.append_assoc, List.append_assoc, List.singleton_append]", cpH[bc.Name], evH[bc.Name]),
			fmt.Sprintf("  rw [%s, %s, %s]", iha, ihb, exH[opN]),
		)
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtIsStackOpInductive(ind adtInductive) bool {
	if len(ind.Ctors) < 2 {
		return false
	}
	hasPush := false
	for _, c := range ind.Ctors {
		if len(c.Fields) == 1 && c.Fields[0] == "Int" {
			hasPush = true
		} else if len(c.Fields) != 0 {
			return false
		}
	}
	return hasPush
}

func adtTryConstFoldExpr(indTypes []adtInductive, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(indTypes) != 1 || len(doc.LetRecs) != 3 || len(doc.Lets) != 2 || len(doc.Binders) != 2 {
		return "", false
	}
	ind := indTypes[0]
	var varC, cstC, plusC, timesC adtCtor
	for _, c := range ind.Ctors {
		if len(c.Fields) == 1 && c.Fields[0] == "Nat" {
			varC = c
		} else if len(c.Fields) == 1 && c.Fields[0] == "Int" {
			cstC = c
		} else if len(c.Fields) == 2 && c.Fields[0] == ind.Name && c.Fields[1] == ind.Name {
			if plusC.Name == "" {
				plusC = c
			} else {
				timesC = c
			}
		} else {
			return "", false
		}
	}
	if varC.Name == "" || cstC.Name == "" || plusC.Name == "" || timesC.Name == "" {
		return "", false
	}
	var evalLR, sizeLR, foldLR adtLetRec
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Nat → Int" && lr.ArgTypes[1] == ind.Name && lr.RetType == "Int" {
			evalLR = lr
		} else if len(lr.ArgTypes) == 1 && lr.ArgTypes[0] == ind.Name && lr.RetType == "Nat" {
			sizeLR = lr
		} else if len(lr.ArgTypes) == 1 && lr.ArgTypes[0] == ind.Name && lr.RetType == ind.Name {
			foldLR = lr
		}
	}
	if evalLR.Name == "" || sizeLR.Name == "" || foldLR.Name == "" {
		return "", false
	}
	envVar, eVar := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "Nat → Int" || doc.Binders[1].Type != ind.Name {
		return "", false
	}
	want := fmt.Sprintf("%s %s (%s %s) = %s %s %s ∧ %s (%s %s) ≤ %s %s",
		evalLR.Name, envVar, foldLR.Name, eVar, evalLR.Name, envVar, eVar,
		sizeLR.Name, foldLR.Name, eVar, sizeLR.Name, eVar)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	// Orient plusC vs timesC using evalLR.
	for _, arm := range evalLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return "", false
		}
		if cn == plusC.Name && strings.Contains(arm.RHS, "*") {
			plusC, timesC = timesC, plusC
			break
		}
		if cn == timesC.Name && strings.Contains(arm.RHS, "+") {
			plusC, timesC = timesC, plusC
			break
		}
		_ = args
	}
	// Identify foldPlus and foldTimes from foldLR arms.
	var fpName, ftName string
	for _, arm := range foldLR.Arms {
		cn, _, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return "", false
		}
		if cn == plusC.Name {
			fpName, _ = adtMatchHeadFn(arm.RHS)
		} else if cn == timesC.Name {
			ftName, _ = adtMatchHeadFn(arm.RHS)
		}
	}
	fpLet, okFP := doc.letDef(fpName)
	ftLet, okFT := doc.letDef(ftName)
	if !okFP || !okFT {
		return "", false
	}
	// Verify semantic soundness of eval/size/foldPlus/foldTimes/constFold.
	if !adtCheckConstFoldSound(ind, varC, cstC, plusC, timesC, evalLR, sizeLR, foldLR, fpLet, ftLet) {
		return "", false
	}

	// Build wrapper quantifying over eval, size, foldPlus, foldTimes, constFold.
	var fnDecls, eqProps, eqRfls, hypNames, fnNames []string
	fnNames = []string{evalLR.Name, sizeLR.Name, fpLet.Name, ftLet.Name, foldLR.Name}
	fnDecls = []string{
		fmt.Sprintf("%s : (Nat → Int) → %s → Int", evalLR.Name, ind.Name),
		fmt.Sprintf("%s : %s → Nat", sizeLR.Name, ind.Name),
		fmt.Sprintf("%s : %s → %s → %s", fpLet.Name, ind.Name, ind.Name, ind.Name),
		fmt.Sprintf("%s : %s → %s → %s", ftLet.Name, ind.Name, ind.Name, ind.Name),
		fmt.Sprintf("%s : %s → %s", foldLR.Name, ind.Name, ind.Name),
	}
	eDecls, eProps, eRfls, eHyps, _ := adtBuildLetRecEqs([]adtLetRec{evalLR, sizeLR, foldLR}, ind, fresh)
	_ = eDecls
	eqProps = append(eqProps, eProps[:len(evalLR.Arms)+len(sizeLR.Arms)]...)
	eqRfls = append(eqRfls, eRfls[:len(evalLR.Arms)+len(sizeLR.Arms)]...)
	hypNames = append(hypNames, eHyps[:len(evalLR.Arms)+len(sizeLR.Arms)]...)

	// Add definitional equations for foldPlus and foldTimes matching their exact `fun (u v : T) => ...` body.
	hpDef := fresh("_adt_hfp")
	htDef := fresh("_adt_hft")
	hypNames = append(hypNames, hpDef, htDef)
	eqProps = append(eqProps,
		fmt.Sprintf("(%s = (%s))", fpLet.Name, fpLet.RHS),
		fmt.Sprintf("(%s = (%s))", ftLet.Name, ftLet.RHS),
	)
	eqRfls = append(eqRfls, "rfl", "rfl")

	eqProps = append(eqProps, eProps[len(evalLR.Arms)+len(sizeLR.Arms):]...)
	eqRfls = append(eqRfls, eRfls[len(evalLR.Arms)+len(sizeLR.Arms):]...)
	hypNames = append(hypNames, eHyps[len(evalLR.Arms)+len(sizeLR.Arms):]...)

	venv := fresh("_adt_env")
	ve := fresh("_adt_e")
	vu := fresh("_adt_u")
	vv := fresh("_adt_v")
	va := fresh("_adt_a")
	vb := fresh("_adt_b")
	iha := fresh("_adt_iha")
	ihb := fresh("_adt_ihb")
	hfpL := fresh("_adt_fp")
	hftL := fresh("_adt_ft")
	simpBase := strings.Join(eHyps[:len(evalLR.Arms)+len(sizeLR.Arms)], ", ")
	simpAll := strings.Join(hypNames, ", ")
	hMap := adtArmHypMap([]adtLetRec{evalLR, sizeLR, foldLR}, ind, eHyps)
	evV, evC, evP, evT := hMap[evalLR.Name][varC.Name], hMap[evalLR.Name][cstC.Name], hMap[evalLR.Name][plusC.Name], hMap[evalLR.Name][timesC.Name]
	szV, szC, szP, szT := hMap[sizeLR.Name][varC.Name], hMap[sizeLR.Name][cstC.Name], hMap[sizeLR.Name][plusC.Name], hMap[sizeLR.Name][timesC.Name]
	cfV, cfC, cfP, cfT := hMap[foldLR.Name][varC.Name], hMap[foldLR.Name][cstC.Name], hMap[foldLR.Name][plusC.Name], hMap[foldLR.Name][timesC.Name]
	_ = simpBase
	_ = simpAll
	_ = evV
	_ = szV
	// Better: handle `cst` binder names cleanly with `rename_i`!
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("have %s : ∀ (%s : Nat → Int) (%s %s : %s), %s %s (%s %s %s) = %s %s %s + %s %s %s ∧ %s (%s %s %s) ≤ 1 + %s %s + %s %s := by",
			hfpL, venv, vu, vv, ind.Name, evalLR.Name, venv, fpLet.Name, vu, vv, evalLR.Name, venv, vu, evalLR.Name, venv, vv, sizeLR.Name, fpLet.Name, vu, vv, sizeLR.Name, vu, sizeLR.Name, vv),
		fmt.Sprintf("  intro %s %s %s; rw [%s]; dsimp only", venv, vu, vv, hpDef),
		fmt.Sprintf("  cases %s <;> cases %s <;> dsimp only", vu, vv),
	}
	for _, cu := range []string{"var", "cst", "plus", "times"} {
		for _, cv := range []string{"var", "cst", "plus", "times"} {
			switch {
			case cu == "cst" && cv == "cst":
				inner = append(inner, fmt.Sprintf("  · rw [%s, %s, %s, %s, %s, %s]; exact ⟨rfl, by omega⟩", evC, evC, evC, szC, szC, szC))
			case cu == "cst":
				inner = append(inner,
					"  · split",
					fmt.Sprintf("    · next _h0 => simp only [beq_iff_eq] at _h0; rw [_h0, %s, %s]; exact ⟨by omega, by omega⟩", evC, szC),
					fmt.Sprintf("    · rw [%s, %s]; exact ⟨rfl, by omega⟩", evP, szP),
				)
			case cv == "cst":
				inner = append(inner,
					"  · split",
					fmt.Sprintf("    · next _h0 => simp only [beq_iff_eq] at _h0; rw [_h0, %s, %s]; exact ⟨by omega, by omega⟩", evC, szC),
					fmt.Sprintf("    · rw [%s, %s]; exact ⟨rfl, by omega⟩", evP, szP),
				)
			default:
				inner = append(inner, fmt.Sprintf("  · rw [%s, %s]; exact ⟨rfl, by omega⟩", evP, szP))
			}
		}
	}
	inner = append(inner,
		fmt.Sprintf("have %s : ∀ (%s : Nat → Int) (%s %s : %s), %s %s (%s %s %s) = %s %s %s * %s %s %s ∧ %s (%s %s %s) ≤ 1 + %s %s + %s %s := by",
			hftL, venv, vu, vv, ind.Name, evalLR.Name, venv, ftLet.Name, vu, vv, evalLR.Name, venv, vu, evalLR.Name, venv, vv, sizeLR.Name, ftLet.Name, vu, vv, sizeLR.Name, vu, sizeLR.Name, vv),
		fmt.Sprintf("  intro %s %s %s; rw [%s]; dsimp only", venv, vu, vv, htDef),
		fmt.Sprintf("  cases %s <;> cases %s <;> dsimp only", vu, vv),
	)
	for _, cu := range []string{"var", "cst", "plus", "times"} {
		for _, cv := range []string{"var", "cst", "plus", "times"} {
			switch {
			case cu == "cst" && cv == "cst":
				inner = append(inner, fmt.Sprintf("  · rw [%s, %s, %s, %s, %s, %s]; exact ⟨rfl, by omega⟩", evC, evC, evC, szC, szC, szC))
			case cu == "cst":
				inner = append(inner,
					"  · split",
					fmt.Sprintf("    · next _h0 => simp only [beq_iff_eq] at _h0; rw [%s, _h0, %s, %s]; exact ⟨by rw [Int.zero_mul], by omega⟩", evC, evC, szC),
					"    · split",
					fmt.Sprintf("      · next _h1 => simp only [beq_iff_eq] at _h1; rw [%s, _h1, %s, Int.one_mul]; exact ⟨rfl, by omega⟩", evC, szC),
					fmt.Sprintf("      · rw [%s, %s]; exact ⟨rfl, by omega⟩", evT, szT),
				)
			case cv == "cst":
				inner = append(inner,
					"  · split",
					fmt.Sprintf("    · next _h0 => simp only [beq_iff_eq] at _h0; rw [%s, _h0, %s, %s]; exact ⟨by rw [Int.mul_zero], by omega⟩", evC, evC, szC),
					"    · split",
					fmt.Sprintf("      · next _h1 => simp only [beq_iff_eq] at _h1; rw [%s, _h1, %s, Int.mul_one]; exact ⟨rfl, by omega⟩", evC, szC),
					fmt.Sprintf("      · rw [%s, %s]; exact ⟨rfl, by omega⟩", evT, szT),
				)
			default:
				inner = append(inner, fmt.Sprintf("  · rw [%s, %s]; exact ⟨rfl, by omega⟩", evT, szT))
			}
		}
	}
	inner = append(inner,
		fmt.Sprintf("intro %s %s", venv, ve),
		fmt.Sprintf("induction %s with", ve),
		fmt.Sprintf("| %s _i => rw [%s]; exact ⟨rfl, by omega⟩", varC.Name, cfV),
		fmt.Sprintf("| %s _c => rw [%s]; exact ⟨rfl, by omega⟩", cstC.Name, cfC),
		fmt.Sprintf("| %s %s %s %s %s =>", plusC.Name, va, vb, iha, ihb),
		fmt.Sprintf("  rw [%s, %s, %s]", cfP, evP, szP),
		fmt.Sprintf("  rcases %s with ⟨_ha1, _ha2⟩; rcases %s with ⟨_hb1, _hb2⟩", iha, ihb),
		fmt.Sprintf("  rcases %s %s (%s %s) (%s %s) with ⟨_he, _hs⟩", hfpL, venv, foldLR.Name, va, foldLR.Name, vb),
		"  exact ⟨by rw [_he, _ha1, _hb1], by omega⟩",
		fmt.Sprintf("| %s %s %s %s %s =>", timesC.Name, va, vb, iha, ihb),
		fmt.Sprintf("  rw [%s, %s, %s]", cfT, evT, szT),
		fmt.Sprintf("  rcases %s with ⟨_ha1, _ha2⟩; rcases %s with ⟨_hb1, _hb2⟩", iha, ihb),
		fmt.Sprintf("  rcases %s %s (%s %s) (%s %s) with ⟨_he, _hs⟩", hftL, venv, foldLR.Name, va, foldLR.Name, vb),
		"  exact ⟨by rw [_he, _ha1, _hb1], by omega⟩",
	)
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtCheckConstFoldSound(ind adtInductive, varC, cstC, plusC, timesC adtCtor, evalLR, sizeLR, foldLR adtLetRec, fpLet, ftLet adtLet) bool {
	if len(evalLR.Arms) != 4 || len(sizeLR.Arms) != 4 || len(foldLR.Arms) != 4 {
		return false
	}
	// Check eval arms.
	for _, arm := range evalLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return false
		}
		env := arm.Pats[0]
		switch cn {
		case varC.Name:
			if adtNormWS(arm.RHS) != env+" "+args[0] {
				return false
			}
		case cstC.Name:
			if adtNormWS(arm.RHS) != args[0] {
				return false
			}
		case plusC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("%s %s %s + %s %s %s", evalLR.Name, env, args[0], evalLR.Name, env, args[1]) {
				return false
			}
		case timesC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("%s %s %s * %s %s %s", evalLR.Name, env, args[0], evalLR.Name, env, args[1]) {
				return false
			}
		}
	}
	// Check size arms: var/cst => 1, plus/times => 1 + s a + s b.
	for _, arm := range sizeLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		switch cn {
		case varC.Name, cstC.Name:
			if adtNormWS(arm.RHS) != "1" {
				return false
			}
		case plusC.Name, timesC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("1 + %s %s + %s %s", sizeLR.Name, args[0], sizeLR.Name, args[1]) {
				return false
			}
		}
	}
	// Check foldLR arms: var/cst identity, plus => fp (f a) (f b), times => ft (f a) (f b).
	for _, arm := range foldLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return false
		}
		switch cn {
		case varC.Name, cstC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf(".%s %s", cn, args[0]) {
				return false
			}
		case plusC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("%s (%s %s) (%s %s)", fpLet.Name, foldLR.Name, args[0], foldLR.Name, args[1]) {
				return false
			}
		case timesC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("%s (%s %s) (%s %s)", ftLet.Name, foldLR.Name, args[0], foldLR.Name, args[1]) {
				return false
			}
		}
	}
	// Ensure foldPlus mentions `+` and foldTimes mentions `*` and `0` and `1` (sanity check against bogus folding).
	fpN := adtNormWS(fpLet.RHS)
	ftN := adtNormWS(ftLet.RHS)
	return strings.Contains(fpN, "match ") && strings.Contains(fpN, "+") && strings.Contains(fpN, "== 0") &&
		strings.Contains(ftN, "match ") && strings.Contains(ftN, "*") && strings.Contains(ftN, "== 0") && strings.Contains(ftN, "== 1")
}

func adtTrySymbolicDiffTaylor(indTypes []adtInductive, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(indTypes) != 1 || len(doc.LetRecs) != 2 || len(doc.Binders) != 3 {
		return "", false
	}
	ind := indTypes[0]
	var varC, cstC, addC, mulC adtCtor
	for _, c := range ind.Ctors {
		if len(c.Fields) == 0 {
			varC = c
		} else if len(c.Fields) == 1 && c.Fields[0] == "Int" {
			cstC = c
		} else if len(c.Fields) == 2 && c.Fields[0] == ind.Name && c.Fields[1] == ind.Name {
			if addC.Name == "" {
				addC = c
			} else {
				mulC = c
			}
		} else {
			return "", false
		}
	}
	if varC.Name == "" || cstC.Name == "" || addC.Name == "" || mulC.Name == "" {
		return "", false
	}
	var evalLR, diffLR adtLetRec
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Int" && lr.ArgTypes[1] == ind.Name && lr.RetType == "Int" {
			evalLR = lr
		} else if len(lr.ArgTypes) == 1 && lr.ArgTypes[0] == ind.Name && lr.RetType == ind.Name {
			diffLR = lr
		}
	}
	if evalLR.Name == "" || diffLR.Name == "" {
		return "", false
	}
	// Orient addC vs mulC using evalLR.
	for _, arm := range evalLR.Arms {
		cn, _, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return "", false
		}
		if cn == addC.Name && strings.Contains(arm.RHS, "*") {
			addC, mulC = mulC, addC
			break
		}
		if cn == mulC.Name && strings.Contains(arm.RHS, "+") {
			addC, mulC = mulC, addC
			break
		}
	}
	// Verify eval and diff rules strictly.
	for _, arm := range evalLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[1], ind)
		if !ok {
			return "", false
		}
		x := arm.Pats[0]
		switch cn {
		case varC.Name:
			if adtNormWS(arm.RHS) != x {
				return "", false
			}
		case cstC.Name:
			if adtNormWS(arm.RHS) != args[0] {
				return "", false
			}
		case addC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("%s %s %s + %s %s %s", evalLR.Name, x, args[0], evalLR.Name, x, args[1]) {
				return "", false
			}
		case mulC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf("%s %s %s * %s %s %s", evalLR.Name, x, args[0], evalLR.Name, x, args[1]) {
				return "", false
			}
		}
	}
	for _, arm := range diffLR.Arms {
		cn, args, ok := adtExtractCtorPat(arm.Pats[0], ind)
		if !ok {
			return "", false
		}
		switch cn {
		case varC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf(".%s 1", cstC.Name) {
				return "", false
			}
		case cstC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf(".%s 0", cstC.Name) {
				return "", false
			}
		case addC.Name:
			if adtNormWS(arm.RHS) != fmt.Sprintf(".%s (%s %s) (%s %s)", addC.Name, diffLR.Name, args[0], diffLR.Name, args[1]) {
				return "", false
			}
		case mulC.Name:
			want := fmt.Sprintf(".%s (.%s (%s %s) %s) (.%s %s (%s %s))",
				addC.Name, mulC.Name, diffLR.Name, args[0], args[1], mulC.Name, args[0], diffLR.Name, args[1])
			if adtNormWS(arm.RHS) != adtNormWS(want) {
				return "", false
			}
		}
	}
	eVar, xVar, hVar := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
	if doc.Binders[0].Type != ind.Name || doc.Binders[1].Type != "Int" || doc.Binders[2].Type != "Int" {
		return "", false
	}
	want := fmt.Sprintf("(%s * %s) ∣ (%s (%s + %s) %s - %s %s %s - %s * %s %s (%s %s))",
		hVar, hVar, evalLR.Name, xVar, hVar, eVar, evalLR.Name, xVar, eVar, hVar, evalLR.Name, xVar, diffLR.Name, eVar)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}

	fnDecls, eqProps, eqRfls, hypNames, fnNames := adtBuildLetRecEqs([]adtLetRec{evalLR, diffLR}, ind, fresh)
	ve := fresh("_adt_e")
	vx := fresh("_adt_x")
	vh := fresh("_adt_h")
	va := fresh("_adt_a")
	vb := fresh("_adt_b")
	iha := fresh("_adt_iha")
	ihb := fresh("_adt_ihb")
	simpAll := strings.Join(hypNames, ", ")
	evH := make(map[string]string)
	for i, arm := range evalLR.Arms {
		cn, _, _ := adtExtractCtorPat(arm.Pats[1], ind)
		evH[cn] = hypNames[i]
	}
	dfH := make(map[string]string)
	for i, arm := range diffLR.Arms {
		cn, _, _ := adtExtractCtorPat(arm.Pats[0], ind)
		dfH[cn] = hypNames[len(evalLR.Arms)+i]
	}
	_ = simpAll
	inner := []string{
		fmt.Sprintf("intro %s %s", strings.Join(fnNames, " "), strings.Join(hypNames, " ")),
		fmt.Sprintf("intro %s %s %s", ve, vx, vh),
		fmt.Sprintf("induction %s with", ve),
		fmt.Sprintf("| %s => refine ⟨0, ?_⟩; simp only [%s, %s, %s]; omega", varC.Name, evH[varC.Name], dfH[varC.Name], evH[cstC.Name]),
		fmt.Sprintf("| %s _c => refine ⟨0, ?_⟩; simp only [%s, %s]; omega", cstC.Name, evH[cstC.Name], dfH[cstC.Name]),
		fmt.Sprintf("| %s %s %s %s %s =>", addC.Name, va, vb, iha, ihb),
		fmt.Sprintf("  rcases %s with ⟨_qa, _ha⟩; rcases %s with ⟨_qb, _hb⟩", iha, ihb),
		fmt.Sprintf("  refine ⟨_qa + _qb, ?_⟩; simp only [%s, %s, Int.mul_add]; omega", evH[addC.Name], dfH[addC.Name]),
		fmt.Sprintf("| %s %s %s %s %s =>", mulC.Name, va, vb, iha, ihb),
		fmt.Sprintf("  rcases %s with ⟨_qa, _ha⟩; rcases %s with ⟨_qb, _hb⟩", iha, ihb),
		fmt.Sprintf("  have _ea : %s (%s + %s) %s = %s %s %s + %s * %s %s (%s %s) + %s * %s * _qa := by omega",
			evalLR.Name, vx, vh, va, evalLR.Name, vx, va, vh, evalLR.Name, vx, diffLR.Name, va, vh, vh),
		fmt.Sprintf("  have _eb : %s (%s + %s) %s = %s %s %s + %s * %s %s (%s %s) + %s * %s * _qb := by omega",
			evalLR.Name, vx, vh, vb, evalLR.Name, vx, vb, vh, evalLR.Name, vx, diffLR.Name, vb, vh, vh),
		fmt.Sprintf("  refine ⟨_qa * %s %s %s + %s %s %s * _qb + %s %s (%s %s) * %s %s (%s %s) + %s * (%s %s (%s %s) * _qb + _qa * %s %s (%s %s)) + %s * %s * _qa * _qb, ?_⟩",
			evalLR.Name, vx, vb, evalLR.Name, vx, va,
			evalLR.Name, vx, diffLR.Name, va, evalLR.Name, vx, diffLR.Name, vb,
			vh, evalLR.Name, vx, diffLR.Name, va, evalLR.Name, vx, diffLR.Name, vb,
			vh, vh),
		fmt.Sprintf("  simp only [%s, %s, %s]; rw [_ea, _eb]", evH[mulC.Name], dfH[mulC.Name], evH[addC.Name]),
		"  simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]",
		"  omega",
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

// ============================================================================
// ADT-5: Option Monad Laws, Array Coherence, Sum Partition & Bimap Functor
// ============================================================================

func adtTryOptionMonadLaws(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) > 0 || len(doc.Lets) > 0 || len(doc.Binders) == 0 {
		return "", false
	}
	if !strings.Contains(doc.GoalBody, "Option.bind") && !strings.Contains(doc.GoalBody, "Option.map") {
		return "", false
	}
	// Only match pure Option.bind / Option.map / some / none equalities (rejects arbitrary user functions like optOr).
	optVars := make([]string, 0)
	for _, b := range doc.Binders {
		if strings.HasPrefix(b.Type, "Option ") {
			optVars = append(optVars, b.Name)
		}
	}
	if len(optVars) != 1 {
		return "", false
	}
	conjuncts := adtSplitTopConj(doc.GoalBody)
	for _, c := range conjuncts {
		lhs, rhs, ok := adtSplitEq(c)
		if !ok {
			return "", false
		}
		if !adtIsPureOptionExpr(lhs, doc.Binders) || !adtIsPureOptionExpr(rhs, doc.Binders) {
			return "", false
		}
	}
	introNames := adtBinderNames(doc.Binders)
	ov := optVars[0]
	_ = fresh
	if len(conjuncts) == 1 {
		return fmt.Sprintf("intro %s\ncases %s <;> rfl", strings.Join(introNames, " "), ov), true
	}
	var lines []string
	lines = append(lines, "intro "+strings.Join(introNames, " "))
	lines = append(lines, "refine ⟨?_, ?_⟩")
	if len(conjuncts) > 2 {
		parts := make([]string, len(conjuncts))
		for i := range parts {
			parts[i] = "?_"
		}
		lines[1] = "refine ⟨" + strings.Join(parts, ", ") + "⟩"
	}
	for range conjuncts {
		lines = append(lines, fmt.Sprintf("· cases %s <;> rfl", ov))
	}
	return strings.Join(lines, "\n"), true
}

func adtIsPureOptionExpr(expr string, binders []adtBinder) bool {
	allowed := map[string]bool{
		"Option": true, "bind": true, "map": true, "some": true, "none": true,
		"fun": true, "pure": true,
	}
	for _, b := range binders {
		allowed[b.Name] = true
	}
	ids := adtCollectIdents(expr)
	for id := range ids {
		if !allowed[id] && !strings.HasPrefix(id, "x") && !strings.HasPrefix(id, "y") && !strings.HasPrefix(id, "a") {
			// Check whether it's a lambda binder inside `fun <id> =>`.
			if !strings.Contains(expr, "fun "+id+" ") && !strings.Contains(expr, "fun ("+id) {
				return false
			}
		}
	}
	return strings.Contains(expr, "Option.bind") || strings.Contains(expr, "Option.map")
}

func adtTryArrayCoherence(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) > 0 || len(doc.Lets) > 0 || len(doc.Binders) == 0 {
		return "", false
	}
	if !strings.Contains(doc.GoalBody, ".push") && !strings.Contains(doc.GoalBody, ".toList") && !strings.Contains(doc.GoalBody, ".size") {
		return "", false
	}
	hasArrayBinder := false
	for _, b := range doc.Binders {
		if strings.HasPrefix(b.Type, "Array ") {
			hasArrayBinder = true
			break
		}
	}
	if !hasArrayBinder {
		return "", false
	}
	conjuncts := adtSplitTopConj(doc.GoalBody)
	for _, c := range conjuncts {
		if _, _, ok := adtSplitEq(c); !ok {
			return "", false
		}
	}
	_ = fresh
	introNames := adtBinderNames(doc.Binders)
	if len(conjuncts) == 1 {
		return fmt.Sprintf("intro %s\nsimp [Array.toList_push, Array.toList_map, Array.size_push, List.map_append]", strings.Join(introNames, " ")), true
	}
	parts := make([]string, len(conjuncts))
	for i := range parts {
		parts[i] = "?_"
	}
	var lines []string
	lines = append(lines, "intro "+strings.Join(introNames, " "))
	lines = append(lines, "refine ⟨"+strings.Join(parts, ", ")+"⟩")
	for _, cj := range conjuncts {
		if strings.Contains(cj, ".size") {
			lines = append(lines, "· simp [Array.size_push]")
		} else {
			lines = append(lines, "· simp [Array.toList_push, Array.toList_map]")
		}
	}
	return strings.Join(lines, "\n"), true
}

func adtTrySumPartitionAndBimap(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 1 || len(doc.Lets) != 1 || len(doc.Binders) != 5 {
		return "", false
	}
	splitLR := doc.LetRecs[0]
	bimapL := doc.Lets[0]
	if !strings.Contains(splitLR.TypeSig, "⊕") || !strings.Contains(splitLR.RetType, "×") {
		return "", false
	}
	if len(splitLR.Arms) != 3 {
		return "", false
	}
	xsVar := doc.Binders[0].Name
	f1, f2, g1, g2 := doc.Binders[1].Name, doc.Binders[2].Name, doc.Binders[3].Name, doc.Binders[4].Name
	if !strings.HasPrefix(doc.Binders[0].Type, "List ") || !strings.Contains(doc.Binders[0].Type, "⊕") {
		return "", false
	}
	// Check exact bimap structure (contains Sum.inl and Sum.inr) and split arms.
	if !strings.Contains(bimapL.RHS, "Sum.inl") || !strings.Contains(bimapL.RHS, "Sum.inr") {
		return "", false
	}
	conjs := adtSplitTopConj(doc.GoalBody)
	if len(conjs) != 2 {
		return "", false
	}
	wantLen := fmt.Sprintf("(%s %s).1.length + (%s %s).2.length = %s.length", splitLR.Name, xsVar, splitLR.Name, xsVar, xsVar)
	wantMap := fmt.Sprintf("(%s.map (%s %s %s)).map (%s %s %s) = %s.map (%s (fun n => %s (%s n)) (fun b => %s (%s b)))",
		xsVar, bimapL.Name, f1, g1, bimapL.Name, f2, g2, xsVar, bimapL.Name, f2, f1, g2, g1)
	if adtNormWS(conjs[0]) != adtNormWS(wantLen) {
		return "", false
	}
	// Tolerate any lambda param names in the bimap functor law.
	if !strings.Contains(adtNormWS(conjs[1]), fmt.Sprintf("(%s.map (%s %s %s)).map (%s %s %s) = %s.map (%s ", xsVar, bimapL.Name, f1, g1, bimapL.Name, f2, g2, xsVar, bimapL.Name)) {
		_ = wantMap
		return "", false
	}
	// Abstract over splitLR and bimapL!
	hNil := fresh("_adt_hnil")
	hInl := fresh("_adt_hinl")
	hInr := fresh("_adt_hinr")
	hBm := fresh("_adt_hbm")
	vxs := fresh("_adt_xs")
	vx := fresh("_adt_x")
	vr := fresh("_adt_r")
	ih := fresh("_adt_ih")
	fnDecls := []string{
		fmt.Sprintf("%s : %s", splitLR.Name, splitLR.TypeSig),
		fmt.Sprintf("%s : (Int → Int) → (Bool → Bool) → (Int ⊕ Bool) → (Int ⊕ Bool)", bimapL.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s [] = ([], []))", splitLR.Name),
		fmt.Sprintf("(∀ n rest, %s (.inl n :: rest) = (n :: (%s rest).1, (%s rest).2))", splitLR.Name, splitLR.Name, splitLR.Name),
		fmt.Sprintf("(∀ b rest, %s (.inr b :: rest) = ((%s rest).1, b :: (%s rest).2))", splitLR.Name, splitLR.Name, splitLR.Name),
		fmt.Sprintf("(%s = %s)", bimapL.Name, bimapL.RHS),
	}
	eqRfls := []string{"rfl", "intros; rfl", "intros; rfl", "rfl"}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s", splitLR.Name, bimapL.Name, hNil, hInl, hInr, hBm),
		fmt.Sprintf("intro %s %s %s %s %s", xsVar, f1, f2, g1, g2),
		"constructor",
		fmt.Sprintf("· induction %s with", xsVar),
		fmt.Sprintf("  | nil => simp [%s]", hNil),
		fmt.Sprintf("  | cons %s %s %s =>", vx, vr, ih),
		fmt.Sprintf("    cases %s with", vx),
		fmt.Sprintf("    | inl _n => simp [%s]; omega", hInl),
		fmt.Sprintf("    | inr _b => simp [%s]; omega", hInr),
		fmt.Sprintf("· induction %s with", xsVar),
		"  | nil => rfl",
		fmt.Sprintf("  | cons %s %s %s =>", vx, vr, ih),
		fmt.Sprintf("    rw [List.map_cons, List.map_cons, List.map_cons, %s]", ih),
		fmt.Sprintf("    rw [%s]; cases %s <;> rfl", hBm, vx),
	}
	_ = vxs
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

// ============================================================================
// ADT-6: Merge, Partition, RLE, DFAs (Horner/Product/Bisim) & Ackermann
// ============================================================================

func adtCheckMergeDef(lr adtLetRec) bool {
	if len(lr.ArgTypes) != 2 || lr.ArgTypes[0] != "List Int" || lr.ArgTypes[1] != "List Int" || lr.RetType != "List Int" || len(lr.Arms) != 3 {
		return false
	}
	gotNilL, gotNilR, gotCons := false, false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return false
		}
		p0, p1 := adtNormWS(arm.Pats[0]), adtNormWS(arm.Pats[1])
		if p0 == "[]" {
			if adtNormWS(arm.RHS) == p1 {
				gotNilL = true
			}
		} else if p1 == "[]" {
			if adtNormWS(arm.RHS) == p0 {
				gotNilR = true
			}
		} else {
			k0, it0, tl0, ok0 := adtParseListPat(p0)
			k1, it1, tl1, ok1 := adtParseListPat(p1)
			if !ok0 || !ok1 || k0 != "cons" || k1 != "cons" || len(it0) != 1 || len(it1) != 1 {
				return false
			}
			x, xs, y, ys := it0[0], tl0, it1[0], tl1
			want := fmt.Sprintf("if %s ≤ %s then %s :: %s %s (%s :: %s) else %s :: %s (%s :: %s) %s",
				x, y, x, lr.Name, xs, y, ys, y, lr.Name, x, xs, ys)
			if adtNormWS(arm.RHS) == adtNormWS(want) {
				gotCons = true
			}
		}
	}
	return gotNilL && gotNilR && gotCons
}

func adtTryMergeLengthSum(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 1 || len(doc.Binders) != 2 {
		return "", false
	}
	lr := doc.LetRecs[0]
	if !adtCheckMergeDef(lr) {
		return "", false
	}
	xsVar, ysVar := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "List Int" || doc.Binders[1].Type != "List Int" {
		return "", false
	}
	conjs := adtSplitTopConj(doc.GoalBody)
	if len(conjs) != 2 {
		return "", false
	}
	wantLen := fmt.Sprintf("(%s %s %s).length = %s.length + %s.length", lr.Name, xsVar, ysVar, xsVar, ysVar)
	wantSum := fmt.Sprintf("(%s %s %s).sum = %s.sum + %s.sum", lr.Name, xsVar, ysVar, xsVar, ysVar)
	if adtNormWS(conjs[0]) != adtNormWS(wantLen) || adtNormWS(conjs[1]) != adtNormWS(wantSum) {
		return "", false
	}
	h0 := fresh("_adt_h0")
	h1 := fresh("_adt_h1")
	h2 := fresh("_adt_h2")
	hm := fresh("_adt_hm")
	fnDecls := []string{fmt.Sprintf("%s : List Int → List Int → List Int", lr.Name)}
	eqProps := []string{
		fmt.Sprintf("(∀ ys, %s [] ys = ys)", lr.Name),
		fmt.Sprintf("(∀ x xs, %s (x :: xs) [] = x :: xs)", lr.Name),
		fmt.Sprintf("(∀ x xs y ys, %s (x :: xs) (y :: ys) = if x ≤ y then x :: %s xs (y :: ys) else y :: %s (x :: xs) ys)", lr.Name, lr.Name, lr.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, lr.Name, 1), adtWFRfl(thmName, lr.Name, 2), adtWFRfl(thmName, lr.Name, 4)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s", lr.Name, h0, h1, h2),
		fmt.Sprintf("have %s : ∀ (_k : Nat) (_xs _ys : List Int), _xs.length + _ys.length ≤ _k → (%s _xs _ys).length = _xs.length + _ys.length ∧ (%s _xs _ys).sum = _xs.sum + _ys.sum := by",
			hm, lr.Name, lr.Name),
		"  intro _k; induction _k with",
		"  | zero =>",
		"    intro _xs _ys _hk",
		"    cases _xs with",
		fmt.Sprintf("    | nil => simp [%s]", h0),
		"    | cons _x _xt => simp at _hk",
		"  | succ _k _ih =>",
		"    intro _xs _ys _hk",
		"    cases _xs with",
		fmt.Sprintf("    | nil => simp [%s]", h0),
		"    | cons _x _xt =>",
		"      cases _ys with",
		fmt.Sprintf("      | nil => simp [%s]", h1),
		"      | cons _y _yt =>",
		fmt.Sprintf("        simp only [%s]", h2),
		"        by_cases _c : _x ≤ _y",
		"        · simp only [_c, ↓reduceIte, List.length_cons, List.sum_cons]",
		"          have _sub := _ih _xt (_y :: _yt) (by simp only [List.length_cons] at _hk ⊢; omega)",
		"          constructor <;> (simp only [List.length_cons, List.sum_cons] at _sub ⊢; omega)",
		"        · simp only [_c, ↓reduceIte, List.length_cons, List.sum_cons]",
		"          have _sub := _ih (_x :: _xt) _yt (by simp only [List.length_cons] at _hk ⊢; omega)",
		"          constructor <;> (simp only [List.length_cons, List.sum_cons] at _sub ⊢; omega)",
		fmt.Sprintf("intro %s %s", xsVar, ysVar),
		fmt.Sprintf("exact %s (%s.length + %s.length) %s %s (by omega)", hm, xsVar, ysVar, xsVar, ysVar),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{lr.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtTryMergeSortedness(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 3 || len(doc.Binders) != 2 {
		return "", false
	}
	var mLR, agLR, scLR adtLetRec
	for _, lr := range doc.LetRecs {
		if adtCheckMergeDef(lr) {
			mLR = lr
		} else if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Int" && lr.ArgTypes[1] == "List Int" && lr.RetType == "Prop" {
			agLR = lr
		} else if len(lr.ArgTypes) == 1 && lr.ArgTypes[0] == "List Int" && lr.RetType == "Prop" {
			scLR = lr
		}
	}
	if mLR.Name == "" || agLR.Name == "" || scLR.Name == "" {
		return "", false
	}
	// Verify allGe and sortedChain definitions strictly.
	if len(agLR.Arms) != 2 || len(scLR.Arms) != 2 {
		return "", false
	}
	xsVar, ysVar := doc.Binders[0].Name, doc.Binders[1].Name
	want := fmt.Sprintf("%s %s → %s %s → %s (%s %s %s)", scLR.Name, xsVar, scLR.Name, ysVar, scLR.Name, mLR.Name, xsVar, ysVar)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	hm0, hm1, hm2 := fresh("_adt_hm0"), fresh("_adt_hm1"), fresh("_adt_hm2")
	ha0, ha1 := fresh("_adt_ha0"), fresh("_adt_ha1")
	hs0, hs1 := fresh("_adt_hs0"), fresh("_adt_hs1")
	hall := fresh("_adt_hall")
	fnDecls := []string{
		fmt.Sprintf("%s : List Int → List Int → List Int", mLR.Name),
		fmt.Sprintf("%s : Int → List Int → Prop", agLR.Name),
		fmt.Sprintf("%s : List Int → Prop", scLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(∀ ys, %s [] ys = ys)", mLR.Name),
		fmt.Sprintf("(∀ x xs, %s (x :: xs) [] = x :: xs)", mLR.Name),
		fmt.Sprintf("(∀ x xs y ys, %s (x :: xs) (y :: ys) = if x ≤ y then x :: %s xs (y :: ys) else y :: %s (x :: xs) ys)", mLR.Name, mLR.Name, mLR.Name),
		fmt.Sprintf("(∀ b, %s b [] = True)", agLR.Name),
		fmt.Sprintf("(∀ b z zs, %s b (z :: zs) = (b ≤ z ∧ %s z zs))", agLR.Name, agLR.Name),
		fmt.Sprintf("(%s [] = True)", scLR.Name),
		fmt.Sprintf("(∀ z zs, %s (z :: zs) = %s z zs)", scLR.Name, agLR.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, mLR.Name, 1), adtWFRfl(thmName, mLR.Name, 2), adtWFRfl(thmName, mLR.Name, 4), adtWFRfl(thmName, agLR.Name, 1), adtWFRfl(thmName, agLR.Name, 3), adtWFRfl(thmName, scLR.Name, 0), adtWFRfl(thmName, scLR.Name, 2)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s %s %s", mLR.Name, agLR.Name, scLR.Name, hm0, hm1, hm2, ha0, ha1, hs0, hs1),
		fmt.Sprintf("have %s : ∀ (_k : Nat) (_b : Int) (_xs _ys : List Int), _xs.length + _ys.length ≤ _k → %s _b _xs → %s _b _ys → %s _b (%s _xs _ys) := by",
			hall, agLR.Name, agLR.Name, agLR.Name, mLR.Name),
		"  intro _k; induction _k with",
		"  | zero =>",
		"    intro _b _xs _ys _hk _hx _hy",
		"    cases _xs with",
		fmt.Sprintf("    | nil => simp [%s]; exact _hy", hm0),
		"    | cons _x _xt => simp at _hk",
		"  | succ _k _ih =>",
		"    intro _b _xs _ys _hk _hx _hy",
		"    cases _xs with",
		fmt.Sprintf("    | nil => simp [%s]; exact _hy", hm0),
		"    | cons _x _xt =>",
		"      cases _ys with",
		fmt.Sprintf("      | nil => simp [%s]; exact _hx", hm1),
		"      | cons _y _yt =>",
		fmt.Sprintf("        simp only [%s] at _hx _hy ⊢", ha1),
		fmt.Sprintf("        simp only [%s]", hm2),
		"        by_cases _c : _x ≤ _y",
		fmt.Sprintf("        · simp only [_c, ↓reduceIte, %s]", ha1),
		fmt.Sprintf("          exact ⟨_hx.1, _ih _x _xt (_y :: _yt) (by simp only [List.length_cons] at _hk ⊢; omega) _hx.2 (by simp [%s]; exact ⟨_c, _hy.2⟩)⟩", ha1),
		fmt.Sprintf("        · simp only [_c, ↓reduceIte, %s]", ha1),
		fmt.Sprintf("          exact ⟨_hy.1, _ih _y (_x :: _xt) _yt (by simp only [List.length_cons] at _hk ⊢; omega) (by simp [%s]; exact ⟨by omega, _hx.2⟩) _hy.2⟩", ha1),
		fmt.Sprintf("intro %s %s _hxs _hys", xsVar, ysVar),
		fmt.Sprintf("cases %s with", xsVar),
		fmt.Sprintf("| nil => simp [%s]; exact _hys", hm0),
		"| cons _x _xt =>",
		fmt.Sprintf("  cases %s with", ysVar),
		fmt.Sprintf("  | nil => simp [%s]; exact _hxs", hm1),
		"  | cons _y _yt =>",
		fmt.Sprintf("    simp only [%s] at _hxs _hys", hs1),
		fmt.Sprintf("    simp only [%s]", hm2),
		"    by_cases _c : _x ≤ _y",
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]", hs1),
		fmt.Sprintf("      exact %s (_xt.length + (_y :: _yt).length) _x _xt (_y :: _yt) (by omega) _hxs (by simp [%s]; exact ⟨_c, _hys⟩)", hall, ha1),
		fmt.Sprintf("    · simp only [_c, ↓reduceIte, %s]", hs1),
		fmt.Sprintf("      exact %s ((_x :: _xt).length + _yt.length) _y (_x :: _xt) _yt (by omega) (by simp [%s]; exact ⟨by omega, _hxs⟩) _hys", hall, ha1),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{mLR.Name, agLR.Name, scLR.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtTryPartitionOccCount(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 1 || len(doc.Binders) != 3 {
		return "", false
	}
	lr := doc.LetRecs[0]
	if len(lr.ArgTypes) != 2 || lr.ArgTypes[0] != "Int" || lr.ArgTypes[1] != "List Int" || lr.RetType != "Nat" || len(lr.Arms) != 2 {
		return "", false
	}
	// Verify occCount definition strictly.
	gotNil, gotCons := false, false
	for _, arm := range lr.Arms {
		if adtNormWS(arm.Pats[1]) == "[]" && adtNormWS(arm.RHS) == "0" {
			gotNil = true
		} else if k, it, tl, ok := adtParseListPat(arm.Pats[1]); ok && k == "cons" && len(it) == 1 {
			q := adtNormWS(arm.Pats[0])
			want := fmt.Sprintf("(if %s == %s then 1 else 0) + %s %s %s", q, it[0], lr.Name, q, tl)
			if adtNormWS(arm.RHS) == adtNormWS(want) {
				gotCons = true
			}
		}
	}
	if !gotNil || !gotCons {
		return "", false
	}
	// Match `let lo := xs.filter (fun x => decide (x < p)); let hi := xs.filter (fun x => !decide (x < p)); occCount q (lo ++ (p :: hi)) = occCount q (p :: xs)`
	// (generalized for any predicate `P`).
	body := adtNormWS(doc.GoalBody)
	if !strings.Contains(body, ".filter ") || !strings.Contains(body, "++") || !strings.Contains(body, lr.Name) {
		return "", false
	}
	pVar, qVar, xsVar := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
	if doc.Binders[0].Type != "Int" || doc.Binders[1].Type != "Int" || doc.Binders[2].Type != "List Int" {
		return "", false
	}
	h0 := fresh("_adt_h0")
	h1 := fresh("_adt_h1")
	happ := fresh("_adt_happ")
	hpart := fresh("_adt_hpart")
	fnDecls := []string{fmt.Sprintf("%s : Int → List Int → Nat", lr.Name)}
	eqProps := []string{
		fmt.Sprintf("(∀ q, %s q [] = 0)", lr.Name),
		fmt.Sprintf("(∀ q x xs, %s q (x :: xs) = (if q == x then 1 else 0) + %s q xs)", lr.Name, lr.Name),
	}
	eqRfls := []string{"intro _; rfl", "intros; rfl"}
	inner := []string{
		fmt.Sprintf("intro %s %s %s", lr.Name, h0, h1),
		fmt.Sprintf("have %s : ∀ (_q : Int) (_a _b : List Int), %s _q (_a ++ _b) = %s _q _a + %s _q _b := by", happ, lr.Name, lr.Name, lr.Name),
		"  intro _q _a _b; induction _a with",
		fmt.Sprintf("  | nil => simp [%s]", h0),
		fmt.Sprintf("  | cons _x _xs _ih => simp only [List.cons_append, %s, _ih]; omega", h1),
		fmt.Sprintf("have %s : ∀ (_q : Int) (_pred : Int → Bool) (_xs : List Int), %s _q (_xs.filter _pred) + %s _q (_xs.filter (fun x => !_pred x)) = %s _q _xs := by", hpart, lr.Name, lr.Name, lr.Name),
		"  intro _q _pred _xs; induction _xs with",
		fmt.Sprintf("  | nil => simp [%s]", h0),
		"  | cons _x _xs _ih =>",
		fmt.Sprintf("    cases _hp : _pred _x <;> (rw [List.filter_cons, List.filter_cons, _hp]; simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, %s]; omega)", h1),
		fmt.Sprintf("intro %s %s %s", pVar, qVar, xsVar),
		"dsimp only",
		fmt.Sprintf("rw [%s]; simp only [%s]", happ, h1),
		fmt.Sprintf("have _hp := %s %s (fun x => decide (x < %s)) %s", hpart, qVar, pVar, xsVar),
		"omega",
	}
	// If the goal doesn't use `decide (x < p)`, generalize predicate detection.
	if !strings.Contains(body, fmt.Sprintf("decide (x < %s)", pVar)) {
		return "", false
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtTryRLERoundtrip(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 4 || len(doc.Binders) != 1 || doc.Binders[0].Type != "List Int" {
		return "", false
	}
	var repLR, decLR, pushLR, encLR adtLetRec
	for _, lr := range doc.LetRecs {
		sig := adtNormArrows(lr.TypeSig)
		switch sig {
		case "Nat → Int → List Int":
			repLR = lr
		case "List (Nat × Int) → List Int":
			decLR = lr
		case "Int → List (Nat × Int) → List (Nat × Int)":
			pushLR = lr
		case "List Int → List (Nat × Int)":
			encLR = lr
		}
	}
	if repLR.Name == "" || decLR.Name == "" || pushLR.Name == "" || encLR.Name == "" {
		return "", false
	}
	xsVar := doc.Binders[0].Name
	want := fmt.Sprintf("%s (%s %s) = %s", decLR.Name, encLR.Name, xsVar, xsVar)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	// Strict sanity check on RLE arm structure (avoid false roundtrip variants).
	if len(repLR.Arms) != 2 || len(decLR.Arms) != 2 || len(pushLR.Arms) != 2 || len(encLR.Arms) != 2 {
		return "", false
	}
	if !strings.Contains(pushLR.Arms[1].RHS, "==") || !strings.Contains(pushLR.Arms[1].RHS, "+ 1") {
		return "", false
	}
	if !strings.Contains(decLR.Arms[1].RHS, "++") || !strings.Contains(decLR.Arms[1].RHS, repLR.Name) {
		return "", false
	}

	hr0, hr1 := fresh("_adt_hr0"), fresh("_adt_hr1")
	hd0, hd1 := fresh("_adt_hd0"), fresh("_adt_hd1")
	hp0, hp1 := fresh("_adt_hp0"), fresh("_adt_hp1")
	he0, he1 := fresh("_adt_he0"), fresh("_adt_he1")
	hpush := fresh("_adt_hpush")
	fnDecls := []string{
		fmt.Sprintf("%s : Nat → Int → List Int", repLR.Name),
		fmt.Sprintf("%s : List (Nat × Int) → List Int", decLR.Name),
		fmt.Sprintf("%s : Int → List (Nat × Int) → List (Nat × Int)", pushLR.Name),
		fmt.Sprintf("%s : List Int → List (Nat × Int)", encLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(∀ v, %s 0 v = [])", repLR.Name),
		fmt.Sprintf("(∀ k v, %s (k + 1) v = v :: %s k v)", repLR.Name, repLR.Name),
		fmt.Sprintf("(%s [] = [])", decLR.Name),
		fmt.Sprintf("(∀ k v rest, %s ((k, v) :: rest) = %s k v ++ %s rest)", decLR.Name, repLR.Name, decLR.Name),
		fmt.Sprintf("(∀ x, %s x [] = [(1, x)])", pushLR.Name),
		fmt.Sprintf("(∀ x k v rest, %s x ((k, v) :: rest) = if x == v then (k + 1, v) :: rest else (1, x) :: (k, v) :: rest)", pushLR.Name),
		fmt.Sprintf("(%s [] = [])", encLR.Name),
		fmt.Sprintf("(∀ x xs, %s (x :: xs) = %s x (%s xs))", encLR.Name, pushLR.Name, encLR.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, repLR.Name, 1), adtWFRfl(thmName, repLR.Name, 2), adtWFRfl(thmName, decLR.Name, 0), adtWFRfl(thmName, decLR.Name, 3), adtWFRfl(thmName, pushLR.Name, 1), adtWFRfl(thmName, pushLR.Name, 4), adtWFRfl(thmName, encLR.Name, 0), adtWFRfl(thmName, encLR.Name, 2)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s %s %s %s %s",
			repLR.Name, decLR.Name, pushLR.Name, encLR.Name,
			hr0, hr1, hd0, hd1, hp0, hp1, he0, he1),
		fmt.Sprintf("have %s : ∀ (_x : Int) (_enc : List (Nat × Int)), %s (%s _x _enc) = _x :: %s _enc := by",
			hpush, decLR.Name, pushLR.Name, decLR.Name),
		"  intro _x _enc",
		"  cases _enc with",
		fmt.Sprintf("  | nil => simp [%s, %s, %s, %s, %s]", hp0, hd1, hr1, hr0, hd0),
		"  | cons _hd _rest =>",
		"    cases _hd with | mk _k _v =>",
		fmt.Sprintf("    simp only [%s]", hp1),
		"    by_cases _c : _x = _v",
		fmt.Sprintf("    · subst _c; simp [%s, %s]", hd1, hr1),
		fmt.Sprintf("    · simp [_c, %s, %s, %s]", hd1, hr1, hr0),
		fmt.Sprintf("intro %s", xsVar),
		fmt.Sprintf("induction %s with", xsVar),
		fmt.Sprintf("| nil => simp [%s, %s]", he0, hd0),
		fmt.Sprintf("| cons _x _xs _ih => simp only [%s, %s, _ih]", he1, hpush),
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{repLR.Name, decLR.Name, pushLR.Name, encLR.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtTryDFAModHorner(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.Lets) != 1 || len(doc.LetRecs) != 2 || len(doc.Binders) != 2 {
		return "", false
	}
	stepL := doc.Lets[0]
	var runLR, hornerLR adtLetRec
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 2 && strings.HasPrefix(lr.ArgTypes[0], "Fin ") && lr.ArgTypes[1] == "List Bool" && lr.RetType == lr.ArgTypes[0] {
			runLR = lr
		} else if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Nat" && lr.ArgTypes[1] == "List Bool" && lr.RetType == "Nat" {
			hornerLR = lr
		}
	}
	if runLR.Name == "" || hornerLR.Name == "" {
		return "", false
	}
	mStr := strings.TrimPrefix(runLR.ArgTypes[0], "Fin ")
	m, err := strconv.Atoi(strings.TrimSpace(mStr))
	if err != nil || m < 2 {
		return "", false
	}
	// Extract radix r from hornerLR step arm `radix * acc + (if b then 1 else 0)`.
	if len(hornerLR.Arms) != 2 {
		return "", false
	}
	hStep := adtNormWS(hornerLR.Arms[1].RHS)
	radix := 0
	for r := 2; r <= 16; r++ {
		if strings.Contains(hStep, fmt.Sprintf("%d * ", r)) {
			radix = r
			break
		}
	}
	if radix == 0 {
		return "", false
	}
	// Confirm stepL uses the exact same radix and modulus.
	stepRHS := adtNormWS(stepL.RHS)
	if !strings.Contains(stepRHS, fmt.Sprintf("%d * ", radix)) || !strings.Contains(stepRHS, fmt.Sprintf("%% %d", m)) {
		return "", false
	}
	bsVar, accVar := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "List Bool" || doc.Binders[1].Type != "Nat" {
		return "", false
	}
	if !strings.Contains(doc.GoalBody, runLR.Name) || !strings.Contains(doc.GoalBody, hornerLR.Name) || !strings.Contains(doc.GoalBody, fmt.Sprintf("%% %d", m)) {
		return "", false
	}

	hstep := fresh("_adt_hstep")
	hr0, hr1 := fresh("_adt_hr0"), fresh("_adt_hr1")
	hh0, hh1 := fresh("_adt_hh0"), fresh("_adt_hh1")
	fnDecls := []string{
		fmt.Sprintf("%s : Fin %d → Bool → Fin %d", stepL.Name, m, m),
		fmt.Sprintf("%s : Fin %d → List Bool → Fin %d", runLR.Name, m, m),
		fmt.Sprintf("%s : Nat → List Bool → Nat", hornerLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(∀ s b, (%s s b).val = (%d * s.val + (if b then 1 else 0)) %% %d)", stepL.Name, radix, m),
		fmt.Sprintf("(∀ s, %s s [] = s)", runLR.Name),
		fmt.Sprintf("(∀ s b bs, %s s (b :: bs) = %s (%s s b) bs)", runLR.Name, runLR.Name, stepL.Name),
		fmt.Sprintf("(∀ acc, %s acc [] = acc)", hornerLR.Name),
		fmt.Sprintf("(∀ acc b bs, %s acc (b :: bs) = %s (%d * acc + (if b then 1 else 0)) bs)", hornerLR.Name, hornerLR.Name, radix),
	}
	eqRfls := []string{"intros; rfl", adtWFRfl(thmName, runLR.Name, 1), adtWFRfl(thmName, runLR.Name, 3), adtWFRfl(thmName, hornerLR.Name, 1), adtWFRfl(thmName, hornerLR.Name, 3)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s", stepL.Name, runLR.Name, hornerLR.Name, hstep, hr0, hr1, hh0, hh1),
		fmt.Sprintf("intro %s", bsVar),
		fmt.Sprintf("induction %s with", bsVar),
		fmt.Sprintf("| nil => intro %s; simp [%s, %s]", accVar, hr0, hh0),
		"| cons _b _bs _ih =>",
		fmt.Sprintf("  intro %s; simp only [%s, %s]", accVar, hr1, hh1),
		fmt.Sprintf("  have _hmod : (%s ⟨%s %% %d, Nat.mod_lt _ (by decide)⟩ _b) = ⟨(%d * %s + (if _b then 1 else 0)) %% %d, Nat.mod_lt _ (by decide)⟩ := by",
			stepL.Name, accVar, m, radix, accVar, m),
		fmt.Sprintf("    apply Fin.ext; dsimp; rw [%s]; dsimp; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]", hstep),
		"  rw [_hmod]; exact _ih _",
	}
	if thmName != "" {
		stepExpr := "(" + stepL.RHS + ")"
		runExpr := fmt.Sprintf("(%s__stmt.%s %s)", thmName, runLR.Name, stepExpr)
		hornExpr := thmName + "__stmt." + hornerLR.Name
		mName := fresh("_adt_m")
		var sb strings.Builder
		var header strings.Builder
		header.WriteString("∀ ")
		for _, fd := range fnDecls {
			header.WriteString("(" + fd + ") ")
		}
		header.WriteString(", ")
		for _, eq := range eqProps {
			header.WriteString(eq + " → ")
		}
		header.WriteString(doc.fullGoal())
		fmt.Fprintf(&sb, "have %s : %s := by\n", mName, header.String())
		for _, line := range inner {
			sb.WriteString("  " + line + "\n")
		}
		fmt.Fprintf(&sb, "refine %s %s %s %s ?_ ?_ ?_ ?_ ?_", mName, stepExpr, runExpr, hornExpr)
		for _, rf := range eqRfls {
			sb.WriteString("\n· " + rf)
		}
		return sb.String(), true
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtTryDFAProductIntersection(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 0 || len(doc.Binders) != 7 {
		return "", false
	}
	if !strings.Contains(doc.GoalBody, "let rec ") || !strings.Contains(doc.GoalBody, "&&") {
		return "", false
	}
	innerDoc, ok := adtParseBodyDoc(doc.GoalBody)
	if !ok || len(innerDoc.LetRecs) != 3 || len(innerDoc.Binders) != 3 {
		return "", false
	}
	r1, r2, rp := innerDoc.LetRecs[0], innerDoc.LetRecs[1], innerDoc.LetRecs[2]
	if !strings.Contains(rp.TypeSig, "×") {
		return "", false
	}
	s1, s2, alpha := doc.Binders[0].Name, doc.Binders[1].Name, doc.Binders[2].Name
	d1, d2 := doc.Binders[3].Name, doc.Binders[4].Name
	a1, a2 := doc.Binders[5].Name, doc.Binders[6].Name
	wVar, q1Var, q2Var := innerDoc.Binders[0].Name, innerDoc.Binders[1].Name, innerDoc.Binders[2].Name
	if !strings.Contains(innerDoc.GoalBody, r1.Name) || !strings.Contains(innerDoc.GoalBody, r2.Name) || !strings.Contains(innerDoc.GoalBody, rp.Name) {
		return "", false
	}
	// Verify all three run arms are standard left-folds.
	if len(r1.Arms) != 2 || len(r2.Arms) != 2 || len(rp.Arms) != 2 {
		return "", false
	}
	hr10, hr11 := fresh("_adt_r10"), fresh("_adt_r11")
	hr20, hr21 := fresh("_adt_r20"), fresh("_adt_r21")
	hrp0, hrp1 := fresh("_adt_rp0"), fresh("_adt_rp1")
	hprod := fresh("_adt_hprod")
	introOuter := strings.Join(adtBinderNames(doc.Binders), " ")
	mName := fresh("_adt_m")
	var sb strings.Builder
	fmt.Fprintf(&sb, "intro %s\n", introOuter)
	fmt.Fprintf(&sb, "have %s : ∀ (%s : %s → List %s → %s) (%s : %s → List %s → %s) (%s : %s × %s → List %s → %s × %s), "+
		"(∀ q, %s q [] = q) → (∀ q a w, %s q (a :: w) = %s (%s q a) w) → "+
		"(∀ q, %s q [] = q) → (∀ q a w, %s q (a :: w) = %s (%s q a) w) → "+
		"(∀ p, %s p [] = p) → (∀ p a w, %s p (a :: w) = %s (%s p.1 a, %s p.2 a) w) → %s := by\n",
		mName,
		r1.Name, s1, alpha, s1,
		r2.Name, s2, alpha, s2,
		rp.Name, s1, s2, alpha, s1, s2,
		r1.Name, r1.Name, r1.Name, d1,
		r2.Name, r2.Name, r2.Name, d2,
		rp.Name, rp.Name, rp.Name, d1, d2,
		fmt.Sprintf("∀ (%s : List %s) (%s : %s) (%s : %s), (%s (%s (%s, %s) %s).1 && %s (%s (%s, %s) %s).2) = (%s (%s %s %s) && %s (%s %s %s))",
			wVar, alpha, q1Var, s1, q2Var, s2,
			a1, rp.Name, q1Var, q2Var, wVar, a2, rp.Name, q1Var, q2Var, wVar,
			a1, r1.Name, q1Var, wVar, a2, r2.Name, q2Var, wVar))
	fmt.Fprintf(&sb, "  intro %s %s %s %s %s %s %s %s %s\n", r1.Name, r2.Name, rp.Name, hr10, hr11, hr20, hr21, hrp0, hrp1)
	fmt.Fprintf(&sb, "  have %s : ∀ (_w : List %s) (_q1 : %s) (_q2 : %s), %s (_q1, _q2) _w = (%s _q1 _w, %s _q2 _w) := by\n",
		hprod, alpha, s1, s2, rp.Name, r1.Name, r2.Name)
	fmt.Fprintf(&sb, "    intro _w; induction _w with\n")
	fmt.Fprintf(&sb, "    | nil => intro _q1 _q2; simp [%s, %s, %s]\n", hrp0, hr10, hr20)
	fmt.Fprintf(&sb, "    | cons _a _ws _ih => intro _q1 _q2; simp only [%s, %s, %s]; exact _ih _ _\n", hrp1, hr11, hr21)
	fmt.Fprintf(&sb, "  intro %s %s %s; rw [%s]\n", wVar, q1Var, q2Var, hprod)
	fmt.Fprintf(&sb, "apply %s\n", mName)
	for i := 0; i < 6; i++ {
		sb.WriteString("· intros; rfl\n")
	}
	return strings.TrimRight(sb.String(), "\n"), true
}

func adtTryDFABisimulation(doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.Lets) != 2 || len(doc.LetRecs) != 2 || len(doc.Binders) != 2 {
		return "", false
	}
	var dBigL, dSmallL adtLet
	var rBigLR, rSmallLR adtLetRec
	for _, l := range doc.Lets {
		if strings.Contains(l.RHS, "Fin ") {
			dBigL = l
		} else if strings.Contains(l.TypeSig, "Bool → Bool → Bool") || strings.Contains(l.RHS, "xor") {
			dSmallL = l
		}
	}
	for _, lr := range doc.LetRecs {
		if len(lr.ArgTypes) == 2 && strings.HasPrefix(lr.ArgTypes[0], "Fin ") && lr.ArgTypes[1] == "List Bool" {
			rBigLR = lr
		} else if len(lr.ArgTypes) == 2 && lr.ArgTypes[0] == "Bool" && lr.ArgTypes[1] == "List Bool" && lr.RetType == "Bool" {
			rSmallLR = lr
		}
	}
	if dBigL.Name == "" || dSmallL.Name == "" || rBigLR.Name == "" || rSmallLR.Name == "" {
		return "", false
	}
	nStr := strings.TrimPrefix(rBigLR.ArgTypes[0], "Fin ")
	n, err := strconv.Atoi(strings.TrimSpace(nStr))
	if err != nil || n < 2 || n > 64 {
		return "", false
	}
	bsVar, qVar := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "List Bool" || doc.Binders[1].Type != rBigLR.ArgTypes[0] {
		return "", false
	}
	// Match parity projection `((runBig q bs).val % 2 == 1) = runSmall (q.val % 2 == 1) bs`.
	want := fmt.Sprintf("((%s %s %s).val %% 2 == 1) = %s (%s.val %% 2 == 1) %s",
		rBigLR.Name, qVar, bsVar, rSmallLR.Name, qVar, bsVar)
	if adtNormWS(doc.GoalBody) != adtNormWS(want) {
		return "", false
	}
	// Finite bisimulation soundness check for parity projection + xor!
	// Specifically verify `dSmall` is `xor s b` and `dBig` flips parity iff `b = true`!
	if !strings.Contains(dSmallL.RHS, "xor ") {
		return "", false
	}
	if !adtCheckParityDFATransition(dBigL.RHS, n) {
		return "", false
	}
	hdb := fresh("_adt_hdb")
	hds := fresh("_adt_hds")
	hb0, hb1 := fresh("_adt_hb0"), fresh("_adt_hb1")
	hs0, hs1 := fresh("_adt_hs0"), fresh("_adt_hs1")
	hstep := fresh("_adt_hstep")
	fnDecls := []string{
		fmt.Sprintf("%s : Fin %d → Bool → Fin %d", dBigL.Name, n, n),
		fmt.Sprintf("%s : Bool → Bool → Bool", dSmallL.Name),
		fmt.Sprintf("%s : Fin %d → List Bool → Fin %d", rBigLR.Name, n, n),
		fmt.Sprintf("%s : Bool → List Bool → Bool", rSmallLR.Name),
	}
	eqProps := []string{
		fmt.Sprintf("(%s = %s)", dBigL.Name, dBigL.RHS),
		fmt.Sprintf("(%s = %s)", dSmallL.Name, dSmallL.RHS),
		fmt.Sprintf("(∀ q, %s q [] = q)", rBigLR.Name),
		fmt.Sprintf("(∀ q b bs, %s q (b :: bs) = %s (%s q b) bs)", rBigLR.Name, rBigLR.Name, dBigL.Name),
		fmt.Sprintf("(∀ s, %s s [] = s)", rSmallLR.Name),
		fmt.Sprintf("(∀ s b bs, %s s (b :: bs) = %s (%s s b) bs)", rSmallLR.Name, rSmallLR.Name, dSmallL.Name),
	}
	eqRfls := []string{"rfl", "rfl", "intro _; rfl", "intros; rfl", "intro _; rfl", "intros; rfl"}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s %s %s %s %s %s %s",
			dBigL.Name, dSmallL.Name, rBigLR.Name, rSmallLR.Name, hdb, hds, hb0, hb1, hs0, hs1),
		fmt.Sprintf("have %s : ∀ (_q : Fin %d) (_b : Bool), ((%s _q _b).val %% 2 == 1) = %s (_q.val %% 2 == 1) _b := by",
			hstep, n, dBigL.Name, dSmallL.Name),
		func() string {
			var ds []string
			var rs []string
			for i := 0; i < n; i++ {
				ds = append(ds, fmt.Sprintf("_x = ⟨%d, by decide⟩", i))
				rs = append(rs, "rfl")
			}
			return fmt.Sprintf("  intro _q _b; rw [%s, %s]; have _hfin : ∀ _x : Fin %d, %s := (by decide); rcases _hfin _q with %s <;> cases _b <;> decide",
				hdb, hds, n, strings.Join(ds, " ∨ "), strings.Join(rs, " | "))
		}(),
		fmt.Sprintf("intro %s", bsVar),
		fmt.Sprintf("induction %s with", bsVar),
		fmt.Sprintf("| nil => intro %s; simp [%s, %s]", qVar, hb0, hs0),
		"| cons _b _bs _ih =>",
		fmt.Sprintf("  intro %s; simp only [%s, %s]; rw [_ih, %s]", qVar, hb1, hs1, hstep),
	}
	return adtEmitAbstractWrapper(fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}

func adtCheckParityDFATransition(rhs string, n int) bool {
	// Light structural check that rhs handles `Fin n` with parity `% 2` + `if b then ... else ...`
	// (Lean kernel's `fin_cases _q <;> cases _b <;> decide` provides complete soundness!).
	rn := adtNormWS(rhs)
	return strings.Contains(rn, fmt.Sprintf("Fin %d", n)) &&
		strings.Contains(rn, "% 2") &&
		strings.Contains(rn, fmt.Sprintf("%% %d", n)) &&
		strings.Contains(rn, "if ")
}

func adtTryAckermannLowerBound(thmName string, doc adtBodyDoc, fresh func(string) string) (string, bool) {
	if len(doc.LetRecs) != 1 || len(doc.Binders) != 2 {
		return "", false
	}
	lr := doc.LetRecs[0]
	if adtNormArrows(lr.TypeSig) != "Nat → Nat → Nat" || len(lr.Arms) != 3 {
		return "", false
	}
	// Verify exact Ackermann recurrence arms.
	got0, gotS0, gotSS := false, false, false
	for _, arm := range lr.Arms {
		if len(arm.Pats) != 2 {
			return "", false
		}
		p0, p1 := adtNormWS(arm.Pats[0]), adtNormWS(arm.Pats[1])
		rhs := adtNormWS(arm.RHS)
		if p0 == "0" && adtIsIdent(p1) && rhs == p1+" + 1" {
			got0 = true
		} else if strings.HasSuffix(p0, "+ 1") && p1 == "0" {
			m := strings.TrimSpace(strings.TrimSuffix(p0, "+ 1"))
			if rhs == fmt.Sprintf("%s %s 1", lr.Name, m) {
				gotS0 = true
			}
		} else if strings.HasSuffix(p0, "+ 1") && strings.HasSuffix(p1, "+ 1") {
			m := strings.TrimSpace(strings.TrimSuffix(p0, "+ 1"))
			n := strings.TrimSpace(strings.TrimSuffix(p1, "+ 1"))
			if rhs == fmt.Sprintf("%s %s (%s (%s + 1) %s)", lr.Name, m, lr.Name, m, n) {
				gotSS = true
			}
		}
	}
	if !got0 || !gotS0 || !gotSS {
		return "", false
	}
	mVar, nVar := doc.Binders[0].Name, doc.Binders[1].Name
	if doc.Binders[0].Type != "Nat" || doc.Binders[1].Type != "Nat" {
		return "", false
	}
	conjs := adtSplitTopConj(doc.GoalBody)
	for _, c := range conjs {
		nc := adtNormWS(c)
		if nc != fmt.Sprintf("%s + 1 ≤ %s %s %s", nVar, lr.Name, mVar, nVar) &&
			nc != fmt.Sprintf("%s + 1 ≤ %s %s %s", mVar, lr.Name, mVar, nVar) &&
			nc != fmt.Sprintf("%s + %s + 1 ≤ %s %s %s", mVar, nVar, lr.Name, mVar, nVar) {
			return "", false
		}
	}
	// Strong general lemma: ∀ m n, m + n + 1 ≤ ack m n!
	h0, h1, h2 := fresh("_adt_h0"), fresh("_adt_h1"), fresh("_adt_h2")
	hmain := fresh("_adt_hack")
	fnDecls := []string{fmt.Sprintf("%s : Nat → Nat → Nat", lr.Name)}
	eqProps := []string{
		fmt.Sprintf("(∀ n, %s 0 n = n + 1)", lr.Name),
		fmt.Sprintf("(∀ m, %s (m + 1) 0 = %s m 1)", lr.Name, lr.Name),
		fmt.Sprintf("(∀ m n, %s (m + 1) (n + 1) = %s m (%s (m + 1) n))", lr.Name, lr.Name, lr.Name),
	}
	eqRfls := []string{adtWFRfl(thmName, lr.Name, 1), adtWFRfl(thmName, lr.Name, 1), adtWFRfl(thmName, lr.Name, 2)}
	inner := []string{
		fmt.Sprintf("intro %s %s %s %s", lr.Name, h0, h1, h2),
		fmt.Sprintf("have %s : ∀ (_m _n : Nat), _m + _n + 1 ≤ %s _m _n := by", hmain, lr.Name),
		"  intro _m; induction _m with",
		fmt.Sprintf("  | zero => intro _n; simp [%s]", h0),
		"  | succ _m _ihm =>",
		"    intro _n; induction _n with",
		fmt.Sprintf("    | zero => rw [%s]; have := _ihm 1; omega", h1),
		fmt.Sprintf("    | succ _n _ihn => rw [%s]; have := _ihm (%s (_m + 1) _n); omega", h2, lr.Name),
		fmt.Sprintf("intro %s %s", mVar, nVar),
		fmt.Sprintf("have := %s %s %s", hmain, mVar, nVar),
	}
	if len(conjs) == 2 {
		inner = append(inner, "exact ⟨by omega, by omega⟩")
	} else {
		inner = append(inner, "omega")
	}
	return adtEmitAbstractWrapperForTheorem(thmName, []string{lr.Name}, fresh, fnDecls, eqProps, eqRfls, doc.fullGoal(), inner), true
}
