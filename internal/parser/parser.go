package parser

import (
	"fmt"
	"strconv"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/lexer"
	"noether/internal/token"
)

// Parse parses a Noether source file into an AST and diagnostic bag.
func Parse(file, src string) (*ast.File, *diag.Bag) {
	p := New(file, src)
	return p.ParseFile(), p.bag
}

// New constructs a Parser for the given source file.
func New(file, src string) *Parser {
	lex := lexer.New(file, src)
	toks, trivia, bag := lex.TokenizeWithTrivia()
	if bag == nil {
		bag = &diag.Bag{}
	}
	if len(toks) == 0 || toks[len(toks)-1].Kind != token.EOF {
		toks = append(toks, token.Token{
			Kind: token.EOF,
			Span: diag.Span{File: file, Line: 1, Col: 1, EndCol: 1},
		})
	}
	p := &Parser{
		lex:    lex,
		bag:    bag,
		file:   file,
		tokens: toks,
		trivia: trivia,
	}
	p.cur = p.tokens[0]
	return p
}

// ParseFile parses the complete token stream as a Noether source file.
func (p *Parser) ParseFile() *ast.File {
	start := p.cur.Span
	file := &ast.File{
		Path: p.file,
		Span: start,
	}

	p.skipSemis()

	// Optional module declaration
	if p.cur.Kind == token.MODULE {
		mod := p.parseModuleDecl()
		if mod != nil {
			file.Module = mod.Path
			file.Items = append(file.Items, mod)
		}
		p.skipSemis()
	}

	// Import declarations
	for p.cur.Kind == token.IMPORT {
		imp := p.parseImportDecl()
		if imp != nil {
			file.Imports = append(file.Imports, *imp)
		}
		p.skipSemis()
	}

	// Top-level items
	for p.cur.Kind != token.EOF {
		p.skipSemis()
		if p.cur.Kind == token.EOF {
			break
		}
		if p.cur.Kind == token.RBRACE {
			p.errorf(p.cur.Span, "declaration or statement", p.cur.Kind.String(), "unexpected %s", p.tokDesc(p.cur))
			p.advance()
			continue
		}
		startPos := p.pos
		item := p.parseTopItem()
		if item != nil {
			file.Items = append(file.Items, item)
		}
		p.skipSemis()
		if p.pos == startPos && p.cur.Kind != token.EOF {
			p.advance()
		}
	}

	return file
}

// ParseExpr parses a single expression (useful for REPL and tests).
func ParseExpr(file, src string) (ast.Expr, *diag.Bag) {
	p := New(file, src)
	p.skipSemis()
	expr := p.parseExpr(0)
	p.skipSemis()
	if p.cur.Kind != token.EOF {
		p.errorf(p.cur.Span, "EOF", p.cur.Kind.String(), "unexpected token %q after expression", p.cur.Literal)
	}
	return expr, p.bag
}

// ---------- Token navigation & error recovery ----------

func (p *Parser) peek(offset int) token.Token {
	idx := p.pos + offset
	if idx < 0 {
		idx = 0
	}
	if idx >= len(p.tokens) {
		return p.tokens[len(p.tokens)-1]
	}
	return p.tokens[idx]
}

func (p *Parser) advance() token.Token {
	prev := p.cur
	if p.pos < len(p.tokens)-1 {
		p.pos++
		p.cur = p.tokens[p.pos]
	}
	return prev
}

func (p *Parser) expect(kind token.Kind, msg string) token.Token {
	if p.cur.Kind == kind {
		return p.advance()
	}
	p.errorf(p.cur.Span, kind.String(), p.cur.Kind.String(), "%s (got %s)", msg, p.tokDesc(p.cur))
	return token.Token{Kind: kind, Span: p.cur.Span}
}

func (p *Parser) expectFieldName(msg string) token.Token {
	if p.cur.Kind == token.IDENT || token.IsKeyword(p.cur.Kind) {
		return p.advance()
	}
	p.errorf(p.cur.Span, "IDENT", p.cur.Kind.String(), "%s (got %s)", msg, p.tokDesc(p.cur))
	return token.Token{Kind: token.IDENT, Span: p.cur.Span}
}

func isFieldNameToken(k token.Kind) bool {
	return k == token.IDENT || token.IsKeyword(k)
}

func (p *Parser) tokDesc(tok token.Token) string {
	if tok.Kind == token.EOF {
		return "EOF"
	}
	if tok.Kind == token.SEMI {
		if isImplicitSemi(tok) {
			return "newline"
		}
		return "';'"
	}
	if tok.Literal != "" {
		return fmt.Sprintf("%q", tok.Literal)
	}
	return tok.Kind.String()
}

func isImplicitSemi(tok token.Token) bool {
	return tok.Kind == token.SEMI && tok.Span.Col == tok.Span.EndCol
}

func (p *Parser) skipSemis() {
	for p.cur.Kind == token.SEMI {
		p.advance()
	}
}

func (p *Parser) consumeEndSemi() {
	if p.cur.Kind == token.SEMI {
		p.advance()
		return
	}
	if p.cur.Kind == token.RBRACE || p.cur.Kind == token.EOF {
		return
	}
	p.errorf(p.cur.Span, ";", p.cur.Kind.String(), "expected ';' or newline, got %s", p.tokDesc(p.cur))
}

func (p *Parser) errorf(sp diag.Span, expected, actual, format string, args ...any) {
	p.bag.Add(diag.Diagnostic{
		Code:     "E_PARSE_SYNTAX",
		Severity: "error",
		Span:     sp,
		Message:  fmt.Sprintf(format, args...),
		Expected: expected,
		Actual:   actual,
	})
}

func (p *Parser) synchronize() {
	for p.cur.Kind != token.EOF {
		if p.cur.Kind == token.SEMI {
			p.advance()
			return
		}
		switch p.cur.Kind {
		// Preserve RBRACE so enclosing blocks can close; top-level ParseFile
		// and parseStmt(false) consume stray RBRACE tokens directly.
		case token.RBRACE,
			token.PUB, token.FN, token.LET, token.CONST, token.TYPE,
			token.DIMENSION, token.UNIT, token.SYM, token.THEOREM:
			return
		case token.RETURN, token.BREAK, token.CONTINUE, token.WHILE, token.FOR:
			return
		case token.IDENT:
			if p.cur.Literal == "test" || p.cur.Literal == "bench" {
				return
			}
		}
		p.advance()
	}
}

func (p *Parser) withNoStructLit(val bool, fn func()) {
	prev := p.noStructLit
	p.noStructLit = val
	defer func() { p.noStructLit = prev }()
	fn()
}

func (p *Parser) withNoFatArrow(val bool, fn func()) {
	prev := p.noFatArrow
	p.noFatArrow = val
	defer func() { p.noFatArrow = prev }()
	fn()
}

func spanTo(start, end diag.Span) diag.Span {
	if start.Line == end.Line && end.EndCol > start.Col {
		return diag.Span{
			File:   start.File,
			Line:   start.Line,
			Col:    start.Col,
			EndCol: end.EndCol,
		}
	}
	return start
}

func (p *Parser) isContextualKeyword(name string) bool {
	return p.cur.Kind == token.IDENT && p.cur.Literal == name
}

// ---------- Top-level & Declarations ----------

func (p *Parser) parseModuleDecl() *ast.ModuleDecl {
	start := p.advance().Span // module
	path := p.parseModPath()
	p.consumeEndSemi()
	return &ast.ModuleDecl{Path: path, Span: start}
}

func (p *Parser) parseImportDecl() *ast.ImportDecl {
	start := p.advance().Span // import
	imp := &ast.ImportDecl{Span: start}

	if p.cur.Kind == token.STRING {
		tok := p.advance()
		imp.Path = tok.Literal
		imp.IsPath = true
	} else {
		imp.Path = p.parseModPath()
		imp.IsPath = false
	}

	if p.cur.Kind == token.AS {
		p.advance()
		tok := p.expect(token.IDENT, "expected alias identifier after 'as'")
		imp.Alias = tok.Literal
	} else if p.cur.Kind == token.LBRACE {
		p.advance()
		p.skipSemis()
		for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
			tok := p.expect(token.IDENT, "expected imported identifier")
			if tok.Literal != "" {
				imp.Names = append(imp.Names, tok.Literal)
			}
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
		p.expect(token.RBRACE, "expected '}' to close import list")
	}

	p.consumeEndSemi()
	return imp
}

func (p *Parser) parseModPath() string {
	tok := p.expect(token.IDENT, "expected module path identifier")
	path := tok.Literal
	for p.cur.Kind == token.DOT {
		p.advance()
		part := p.expect(token.IDENT, "expected identifier after '.' in module path")
		path += "." + part.Literal
	}
	return path
}

func (p *Parser) parseTopItem() ast.Node {
	pub := false
	start := p.cur.Span
	if p.cur.Kind == token.PUB {
		pub = true
		p.advance()
	}

	switch p.cur.Kind {
	case token.CONST:
		return p.parseConstDecl(pub, start)
	case token.LET:
		return p.parseLetDecl(pub, start)
	case token.SYM:
		return p.parseSymDecl(pub, start)
	case token.FN:
		return p.parseFnDecl(pub, start)
	case token.TYPE:
		return p.parseTypeDecl(pub, start)
	case token.DIMENSION:
		return p.parseDimDecl(pub, start)
	case token.UNIT:
		return p.parseUnitDecl(pub, start)
	case token.THEOREM:
		return p.parseTheoremDecl(pub, start)
	case token.IDENT:
		if p.cur.Literal == "test" && p.peek(1).Kind == token.STRING {
			return p.parseTestDecl(pub, start)
		}
		if p.cur.Literal == "bench" && p.peek(1).Kind == token.STRING {
			return p.parseBenchDecl(pub, start)
		}
	}

	if pub {
		p.errorf(p.cur.Span, "declaration", p.cur.Kind.String(), "expected declaration after 'pub', got %s", p.tokDesc(p.cur))
		p.synchronize()
		return nil
	}

	stmt, _ := p.parseStmt(false)
	return stmt
}

func (p *Parser) parseConstDecl(pub bool, start diag.Span) *ast.ConstDecl {
	p.advance() // const
	nameTok := p.expect(token.IDENT, "expected constant name")
	var typ ast.TypeExpr
	if p.cur.Kind == token.COLON {
		p.advance()
		typ = p.parseType()
	}
	p.expect(token.ASSIGN, "expected '=' in const declaration")
	val := p.parseExpr(0)
	p.consumeEndSemi()
	return &ast.ConstDecl{
		Pub:   pub,
		Name:  nameTok.Literal,
		Type:  typ,
		Value: val,
		Span:  start,
	}
}

func (p *Parser) parseLetDecl(pub bool, start diag.Span) *ast.LetDecl {
	p.advance() // let
	mutable := false
	if p.cur.Kind == token.MUT {
		mutable = true
		p.advance()
	}
	nameTok := p.expect(token.IDENT, "expected variable name in let declaration")
	var typ ast.TypeExpr
	if p.cur.Kind == token.COLON {
		p.advance()
		typ = p.parseType()
	}
	p.expect(token.ASSIGN, "expected '=' in let declaration")
	val := p.parseExpr(0)
	p.consumeEndSemi()
	return &ast.LetDecl{
		Pub:     pub,
		Mutable: mutable,
		Name:    nameTok.Literal,
		Type:    typ,
		Value:   val,
		Span:    start,
	}
}

func (p *Parser) parseSymDecl(pub bool, start diag.Span) *ast.SymDecl {
	p.advance() // sym
	names := p.parseIdentList()
	var typ ast.TypeExpr
	if p.cur.Kind == token.COLON {
		p.advance()
		typ = p.parseType()
	}
	p.consumeEndSemi()
	return &ast.SymDecl{
		Pub:   pub,
		Names: names,
		Type:  typ,
		Span:  start,
	}
}

func (p *Parser) parseIdentList() []string {
	var names []string
	tok := p.expect(token.IDENT, "expected identifier")
	if tok.Literal != "" {
		names = append(names, tok.Literal)
	}
	for p.cur.Kind == token.COMMA {
		p.advance()
		if p.cur.Kind != token.IDENT {
			break // trailing comma
		}
		names = append(names, p.advance().Literal)
	}
	return names
}

func (p *Parser) parseFnDecl(pub bool, start diag.Span) *ast.FnDecl {
	p.advance() // fn
	nameTok := p.expect(token.IDENT, "expected function name")
	var tparams []ast.TypeParam
	if p.cur.Kind == token.LBRACKET {
		tparams = p.parseTypeParams()
	}
	p.expect(token.LPAREN, "expected '(' after function name")
	params := p.parseParams(token.RPAREN)
	p.expect(token.RPAREN, "expected ')' after function parameters")

	var retType ast.TypeExpr
	if p.cur.Kind == token.ARROW {
		p.advance()
		retType = p.parseType()
	}

	var clauses []ast.Clause
	for isFnClauseKind(p.cur.Kind) {
		c := p.parseClause()
		clauses = append(clauses, c)
		p.skipSemis()
	}

	var body *ast.Block
	if p.cur.Kind == token.LBRACE {
		body = p.parseBlock()
	} else {
		p.errorf(p.cur.Span, "{", p.cur.Kind.String(), "expected '{' for function body, got %s", p.tokDesc(p.cur))
		p.synchronize()
	}

	return &ast.FnDecl{
		Pub:        pub,
		Name:       nameTok.Literal,
		TypeParams: tparams,
		Params:     params,
		ReturnType: retType,
		Clauses:    clauses,
		Body:       body,
		Doc:        lexer.DocCommentSpan(p.trivia, start),
		Span:       start,
	}
}

func isFnClauseKind(k token.Kind) bool {
	return k == token.WHERE || k == token.REQUIRES || k == token.ENSURES || k == token.DECREASES
}

func isLoopClauseKind(k token.Kind) bool {
	return k == token.INVARIANT || k == token.DECREASES
}

func (p *Parser) parseClause() ast.Clause {
	tok := p.advance()
	var expr ast.Expr
	p.withNoStructLit(true, func() {
		expr = p.parseExpr(0)
	})
	return ast.Clause{
		Kind: tok.Literal,
		Expr: expr,
		Span: tok.Span,
	}
}

func (p *Parser) parseTypeParams() []ast.TypeParam {
	p.expect(token.LBRACKET, "expected '[' for type parameters")
	p.skipSemis()
	var out []ast.TypeParam
	for p.cur.Kind != token.RBRACKET && p.cur.Kind != token.EOF {
		tok := p.expect(token.IDENT, "expected type parameter name")
		tp := ast.TypeParam{Name: tok.Literal, Span: tok.Span}
		if p.cur.Kind == token.COLON {
			p.advance()
			b := p.expect(token.IDENT, "expected bound name after ':'")
			tp.Bound = b.Literal
		}
		out = append(out, tp)
		p.skipSemis()
		if p.cur.Kind == token.COMMA {
			p.advance()
			p.skipSemis()
		} else {
			break
		}
	}
	p.expect(token.RBRACKET, "expected ']' after type parameters")
	return out
}

func (p *Parser) parseParams(terminator token.Kind) []ast.Param {
	p.skipSemis()
	var out []ast.Param
	for p.cur.Kind != terminator && p.cur.Kind != token.EOF {
		tok := p.expect(token.IDENT, "expected parameter name")
		pr := ast.Param{Name: tok.Literal, Span: tok.Span}
		if p.cur.Kind == token.COLON {
			p.advance()
			pr.Type = p.parseType()
		}
		out = append(out, pr)
		p.skipSemis()
		if p.cur.Kind == token.COMMA {
			p.advance()
			p.skipSemis()
		} else {
			break
		}
	}
	return out
}

func (p *Parser) parseTypeDecl(pub bool, start diag.Span) *ast.TypeDecl {
	p.advance() // type
	nameTok := p.expect(token.IDENT, "expected type name")
	var tparams []ast.TypeParam
	if p.cur.Kind == token.LBRACKET {
		tparams = p.parseTypeParams()
	}
	p.expect(token.ASSIGN, "expected '=' in type declaration")

	td := &ast.TypeDecl{
		Pub:        pub,
		Name:       nameTok.Literal,
		TypeParams: tparams,
		Doc:        lexer.DocCommentSpan(p.trivia, start),
		Span:       start,
	}

	// Determine ADT sum type vs type alias:
	// - Leading '|' -> ADT
	// - IDENT followed by '(', '{', or '|' -> ADT
	// - Otherwise -> Type alias / record / refinement
	if p.cur.Kind == token.PIPE ||
		(p.cur.Kind == token.IDENT && (p.peek(1).Kind == token.LPAREN || p.peek(1).Kind == token.LBRACE || p.peek(1).Kind == token.PIPE)) {
		if p.cur.Kind == token.PIPE {
			p.advance()
		}
		for {
			v := p.parseVariant()
			td.Variants = append(td.Variants, v)
			if isImplicitSemi(p.cur) && p.peek(1).Kind == token.PIPE {
				p.advance()
			}
			if p.cur.Kind == token.PIPE {
				p.advance()
				p.skipSemis()
				continue
			}
			break
		}
	} else {
		td.Alias = p.parseType()
	}

	p.consumeEndSemi()
	return td
}

func (p *Parser) parseVariant() ast.Variant {
	tok := p.expect(token.IDENT, "expected variant name")
	v := ast.Variant{Name: tok.Literal, Span: tok.Span}
	if p.cur.Kind == token.LPAREN {
		v.IsTuple = true
		p.advance()
		p.skipSemis()
		for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
			v.TupleTypes = append(v.TupleTypes, p.parseType())
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
		p.expect(token.RPAREN, "expected ')' after variant tuple types")
	} else if p.cur.Kind == token.LBRACE {
		v.IsRecord = true
		p.advance()
		v.Fields = p.parseFieldTypes()
		p.expect(token.RBRACE, "expected '}' after variant fields")
	}
	return v
}

func (p *Parser) parseDimDecl(pub bool, start diag.Span) *ast.DimDecl {
	p.advance() // dimension
	nameTok := p.expect(token.IDENT, "expected dimension name")
	p.expect(token.ASSIGN, "expected '=' in dimension declaration")
	dim := p.parseDimExpr()
	p.consumeEndSemi()
	return &ast.DimDecl{
		Pub:  pub,
		Name: nameTok.Literal,
		Dim:  dim,
		Doc:  lexer.DocCommentSpan(p.trivia, start),
		Span: start,
	}
}

func (p *Parser) parseUnitDecl(pub bool, start diag.Span) *ast.UnitDecl {
	p.advance() // unit
	nameTok := p.expect(token.IDENT, "expected unit name")
	p.expect(token.ASSIGN, "expected '=' in unit declaration")
	def := p.parseUnitExpr(true)
	p.consumeEndSemi()
	return &ast.UnitDecl{
		Pub:  pub,
		Name: nameTok.Literal,
		Def:  def,
		Doc:  lexer.DocCommentSpan(p.trivia, start),
		Span: start,
	}
}

func (p *Parser) parseTheoremDecl(pub bool, start diag.Span) *ast.TheoremDecl {
	p.advance() // theorem
	nameTok := p.expect(token.IDENT, "expected theorem name")
	var params []ast.Param
	if p.cur.Kind == token.LPAREN {
		p.advance()
		params = p.parseParams(token.RPAREN)
		p.expect(token.RPAREN, "expected ')' after theorem parameters")
	}
	var req ast.Expr
	if p.cur.Kind == token.REQUIRES {
		p.advance()
		p.withNoStructLit(true, func() {
			req = p.parseExpr(0)
		})
	}
	p.expect(token.LBRACE, "expected '{' before theorem body")
	p.skipSemis()
	body := p.parseExpr(0)
	p.skipSemis()
	p.expect(token.RBRACE, "expected '}' after theorem body")

	var strat string
	if p.cur.Kind == token.BY {
		p.advance()
		strat = p.parseStrategy()
	}
	p.consumeEndSemi()
	return &ast.TheoremDecl{
		Pub:      pub,
		Name:     nameTok.Literal,
		Params:   params,
		Requires: req,
		Body:     body,
		Strategy: strat,
		Doc:      lexer.DocCommentSpan(p.trivia, start),
		Span:     start,
	}
}

func (p *Parser) parseStrategy() string {
	switch p.cur.Kind {
	case token.IDENT, token.SAT, token.CSP:
		return p.advance().Literal
	default:
		p.errorf(p.cur.Span, "strategy", p.cur.Kind.String(), "expected proof strategy after 'by', got %s", p.tokDesc(p.cur))
		return ""
	}
}

func (p *Parser) parseTestDecl(pub bool, start diag.Span) *ast.TestDecl {
	p.advance() // test
	nameTok := p.expect(token.STRING, "expected string name for test declaration")
	body := p.parseBlock()
	return &ast.TestDecl{
		Pub:  pub,
		Name: nameTok.Literal,
		Body: body,
		Span: start,
	}
}

func (p *Parser) parseBenchDecl(pub bool, start diag.Span) *ast.BenchDecl {
	p.advance() // bench
	nameTok := p.expect(token.STRING, "expected string name for bench declaration")
	body := p.parseBlock()
	return &ast.BenchDecl{
		Pub:  pub,
		Name: nameTok.Literal,
		Body: body,
		Span: start,
	}
}

// ---------- Types ----------

func (p *Parser) parseType() ast.TypeExpr {
	start := p.cur.Span
	switch p.cur.Kind {
	case token.IDENT:
		tok := p.advance()
		nt := &ast.NamedType{Name: tok.Literal, Span: tok.Span}
		if p.cur.Kind == token.LBRACKET {
			p.advance()
			p.skipSemis()
			for p.cur.Kind != token.RBRACKET && p.cur.Kind != token.EOF {
				nt.Args = append(nt.Args, p.parseTypeArg())
				p.skipSemis()
				if p.cur.Kind == token.COMMA {
					p.advance()
					p.skipSemis()
				} else {
					break
				}
			}
			end := p.expect(token.RBRACKET, "expected ']' after type arguments")
			nt.Span = spanTo(start, end.Span)
		}
		return nt

	case token.LPAREN:
		p.advance()
		p.skipSemis()
		var elems []ast.TypeExpr
		for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
			elems = append(elems, p.parseType())
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
		end := p.expect(token.RPAREN, "expected ')' to close tuple/unit type")
		return &ast.TupleType{Elems: elems, Span: spanTo(start, end.Span)}

	case token.LBRACKET:
		p.advance()
		elem := p.parseType()
		end := p.expect(token.RBRACKET, "expected ']' to close list type")
		return &ast.ListType{Elem: elem, Span: spanTo(start, end.Span)}

	case token.FN:
		p.advance()
		p.expect(token.LPAREN, "expected '(' in fn type")
		p.skipSemis()
		var params []ast.TypeExpr
		for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
			params = append(params, p.parseType())
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
		p.expect(token.RPAREN, "expected ')' in fn type")
		p.expect(token.ARROW, "expected '->' in fn type")
		ret := p.parseType()
		return &ast.FnType{Params: params, Return: ret, Span: start}

	case token.LBRACE:
		p.advance()
		p.skipSemis()
		if p.cur.Kind == token.RBRACE {
			end := p.advance()
			return &ast.RecordType{Span: spanTo(start, end.Span)}
		}
		firstTok := p.expect(token.IDENT, "expected field or refinement variable name")
		p.expect(token.COLON, "expected ':' after name in record/refinement type")
		firstType := p.parseType()
		if p.cur.Kind == token.PIPE {
			// Refinement type: { x: T | P(x) }
			p.advance()
			pred := p.parseExpr(0)
			p.skipSemis()
			end := p.expect(token.RBRACE, "expected '}' to close refinement type")
			return &ast.RefineType{
				Var:  firstTok.Literal,
				Base: firstType,
				Pred: pred,
				Span: spanTo(start, end.Span),
			}
		}
		// Record type: { f1: T1, ... }
		fields := []ast.FieldType{{Name: firstTok.Literal, Type: firstType, Span: firstTok.Span}}
		p.skipSemis()
		if p.cur.Kind == token.COMMA {
			p.advance()
			p.skipSemis()
			fields = append(fields, p.parseFieldTypes()...)
		}
		end := p.expect(token.RBRACE, "expected '}' to close record type")
		return &ast.RecordType{Fields: fields, Span: spanTo(start, end.Span)}

	default:
		p.errorf(p.cur.Span, "type", p.cur.Kind.String(), "expected type expression, got %s", p.tokDesc(p.cur))
		return &ast.NamedType{Name: "_", Span: p.cur.Span}
	}
}

func (p *Parser) parseFieldTypes() []ast.FieldType {
	var fields []ast.FieldType
	p.skipSemis()
	for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
		tok := p.expectFieldName("expected field name")
		p.expect(token.COLON, "expected ':' after field name")
		typ := p.parseType()
		fields = append(fields, ast.FieldType{Name: tok.Literal, Type: typ, Span: tok.Span})
		p.skipSemis()
		if p.cur.Kind == token.COMMA {
			p.advance()
			p.skipSemis()
		} else {
			break
		}
	}
	return fields
}

func (p *Parser) parseTypeArg() ast.TypeArg {
	// Dimension literal "1" or compound dim expression like L*T^-1, L^2, M/T
	if p.cur.Kind == token.INT && p.cur.Literal == "1" {
		return p.parseDimExpr()
	}
	if p.cur.Kind == token.IDENT {
		next := p.peek(1).Kind
		if next == token.CARET || next == token.STAR || next == token.SLASH {
			return p.parseDimExpr()
		}
	}
	if p.cur.Kind == token.LPAREN && p.looksLikeDimParen() {
		return p.parseDimExpr()
	}
	return p.parseType()
}

func (p *Parser) looksLikeDimParen() bool {
	depth := 0
	for i := 0; i < len(p.tokens)-p.pos; i++ {
		tok := p.peek(i)
		switch tok.Kind {
		case token.LPAREN:
			depth++
		case token.RPAREN:
			depth--
			if depth == 0 {
				after := p.peek(i + 1).Kind
				return after == token.STAR || after == token.SLASH || after == token.CARET
			}
		case token.STAR, token.SLASH, token.CARET:
			if depth == 1 {
				return true
			}
		case token.COMMA, token.ARROW, token.COLON, token.PIPE, token.EOF:
			return false
		}
	}
	return false
}

// ---------- Dimension & Unit expressions ----------

func (p *Parser) parseDimExpr() ast.DimExpr {
	left := p.parseDimTerm()
	for p.cur.Kind == token.STAR || p.cur.Kind == token.SLASH {
		op := p.advance()
		right := p.parseDimTerm()
		left = &ast.DimBinary{
			Op:    op.Literal,
			Left:  left,
			Right: right,
			Span:  spanTo(left.GetSpan(), right.GetSpan()),
		}
	}
	return left
}

func (p *Parser) parseDimTerm() ast.DimExpr {
	if p.cur.Kind == token.LPAREN {
		p.advance()
		inner := p.parseDimExpr()
		p.expect(token.RPAREN, "expected ')' in dimension expression")
		return inner
	}
	var tok token.Token
	if p.cur.Kind == token.IDENT || (p.cur.Kind == token.INT && p.cur.Literal == "1") {
		tok = p.advance()
	} else {
		p.errorf(p.cur.Span, "dimension", p.cur.Kind.String(), "expected dimension identifier or '1', got %s", p.tokDesc(p.cur))
		tok = token.Token{Kind: token.IDENT, Literal: "1", Span: p.cur.Span}
	}
	var exp *ast.SignedRat
	if p.cur.Kind == token.CARET {
		p.advance()
		exp = p.parseSignedRat()
	}
	return &ast.DimAtom{Name: tok.Literal, Exp: exp, Span: tok.Span}
}

func (p *Parser) parseUnitExpr(allowNum bool) ast.UnitExpr {
	left := p.parseUnitAtom(allowNum)
	for p.cur.Kind == token.STAR || p.cur.Kind == token.SLASH {
		op := p.advance()
		right := p.parseUnitAtom(allowNum)
		left = &ast.UnitBinary{
			Op:    op.Literal,
			Left:  left,
			Right: right,
			Span:  spanTo(left.GetSpan(), right.GetSpan()),
		}
	}
	return left
}

func (p *Parser) parseUnitAtom(allowNum bool) ast.UnitExpr {
	if p.cur.Kind == token.LPAREN {
		p.advance()
		inner := p.parseUnitExpr(allowNum)
		p.expect(token.RPAREN, "expected ')' in unit expression")
		return inner
	}
	var tok token.Token
	isNum := false
	switch {
	case p.cur.Kind == token.IDENT:
		tok = p.advance()
	case p.cur.Kind == token.INT && p.cur.Literal == "1":
		tok = p.advance()
		isNum = true
	case allowNum && (p.cur.Kind == token.INT || p.cur.Kind == token.DEC || p.cur.Kind == token.FLOAT):
		tok = p.advance()
		isNum = true
	default:
		p.errorf(p.cur.Span, "unit", p.cur.Kind.String(), "expected unit identifier, got %s", p.tokDesc(p.cur))
		tok = token.Token{Kind: token.IDENT, Literal: "1", Span: p.cur.Span}
	}
	var exp *ast.SignedRat
	if p.cur.Kind == token.CARET {
		p.advance()
		exp = p.parseSignedRat()
	}
	return &ast.UnitAtom{Name: tok.Literal, IsNum: isNum, Exp: exp, Span: tok.Span}
}

func (p *Parser) parseSignedRat() *ast.SignedRat {
	start := p.cur.Span
	paren := false
	if p.cur.Kind == token.LPAREN {
		paren = true
		p.advance()
	}
	neg := false
	if p.cur.Kind == token.MINUS {
		neg = true
		p.advance()
	}
	numTok := p.expect(token.INT, "expected integer in rational exponent")
	var den string
	if p.cur.Kind == token.SLASH && p.peek(1).Kind == token.INT {
		p.advance()
		denTok := p.advance()
		den = denTok.Literal
	}
	if paren {
		p.expect(token.RPAREN, "expected ')' after rational exponent")
	}
	return &ast.SignedRat{
		Neg:  neg,
		Num:  numTok.Literal,
		Den:  den,
		Span: start,
	}
}

// ---------- Blocks & Statements ----------

func (p *Parser) parseBlock() *ast.Block {
	startTok := p.expect(token.LBRACE, "expected '{'")
	blk := &ast.Block{Span: startTok.Span}

	p.skipSemis()
	for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
		startPos := p.pos
		stmt, exprTail := p.parseStmt(true)
		if exprTail != nil {
			blk.Tail = exprTail
			break
		}
		if stmt != nil {
			blk.Stmts = append(blk.Stmts, stmt)
		}
		p.skipSemis()
		if p.pos == startPos && p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
			p.advance()
		}
	}
	endTok := p.expect(token.RBRACE, "expected '}'")
	blk.Span = spanTo(startTok.Span, endTok.Span)
	return blk
}

// parseStmt parses a statement. If allowTail is true and the statement is an
// expression followed by '}' (or by an implicit ASI ';' immediately before '}'),
// it returns (nil, expr) as the block's tail expression.
func (p *Parser) parseStmt(allowTail bool) (ast.Stmt, ast.Expr) {
	startPos := p.pos
	switch p.cur.Kind {
	case token.LET:
		return p.parseLetDecl(false, p.cur.Span), nil
	case token.CONST:
		return p.parseConstDecl(false, p.cur.Span), nil
	case token.SYM:
		return p.parseSymDecl(false, p.cur.Span), nil
	case token.FN:
		return p.parseFnDecl(false, p.cur.Span), nil
	case token.TYPE:
		return p.parseTypeDecl(false, p.cur.Span), nil
	case token.DIMENSION:
		return p.parseDimDecl(false, p.cur.Span), nil
	case token.UNIT:
		return p.parseUnitDecl(false, p.cur.Span), nil
	case token.RETURN:
		return p.parseReturnStmt(), nil
	case token.BREAK:
		tok := p.advance()
		p.consumeEndSemi()
		return &ast.BreakStmt{Span: tok.Span}, nil
	case token.CONTINUE:
		tok := p.advance()
		p.consumeEndSemi()
		return &ast.ContinueStmt{Span: tok.Span}, nil
	case token.WHILE:
		return p.parseWhileStmt(), nil
	case token.FOR:
		return p.parseForStmt(), nil
	}

	// AssignOrExpr
	lhs := p.parseExpr(0)
	if p.cur.Kind == token.ASSIGN {
		eq := p.advance()
		rhs := p.parseExpr(0)
		if !isLValue(lhs) {
			p.errorf(lhs.GetSpan(), "lvalue", "expression", "invalid assignment target")
		}
		p.consumeEndSemi()
		return &ast.AssignStmt{Target: lhs, Value: rhs, Span: spanTo(lhs.GetSpan(), eq.Span)}, nil
	}

	if allowTail {
		if p.cur.Kind == token.RBRACE {
			return nil, lhs
		}
		if isImplicitSemi(p.cur) && p.peek(1).Kind == token.RBRACE {
			p.advance() // consume implicit ASI semi before '}'
			return nil, lhs
		}
	}

	// Expression statements ending in block-like expressions can omit trailing ';'
	if p.cur.Kind == token.SEMI {
		p.advance()
	} else if p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
		// Allow adjacent statements only if lhs is a block-terminated expression
		if !isBlockExpr(lhs) {
			p.errorf(p.cur.Span, ";", p.cur.Kind.String(), "expected ';' or newline after expression, got %s", p.tokDesc(p.cur))
			p.synchronize()
		}
	}
	if p.pos == startPos && p.cur.Kind != token.EOF && !(allowTail && p.cur.Kind == token.RBRACE) {
		p.advance()
	}

	return &ast.ExprStmt{Expr: lhs, Span: lhs.GetSpan()}, nil
}

func isLValue(e ast.Expr) bool {
	switch e.(type) {
	case *ast.IdentExpr, *ast.IndexExpr, *ast.FieldExpr:
		return true
	default:
		return false
	}
}

func isBlockExpr(e ast.Expr) bool {
	switch e.(type) {
	case *ast.Block, *ast.IfExpr, *ast.MatchExpr, *ast.SolveExpr, *ast.SimulateExpr:
		return true
	case *ast.MechExpr:
		return e.(*ast.MechExpr).Body != nil
	default:
		return false
	}
}

func (p *Parser) parseReturnStmt() *ast.ReturnStmt {
	tok := p.advance() // return
	var val ast.Expr
	if p.cur.Kind != token.SEMI && p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
		val = p.parseExpr(0)
	}
	p.consumeEndSemi()
	return &ast.ReturnStmt{Value: val, Span: tok.Span}
}

func (p *Parser) parseWhileStmt() *ast.WhileStmt {
	tok := p.advance() // while
	var cond ast.Expr
	p.withNoStructLit(true, func() {
		cond = p.parseExpr(0)
	})
	var clauses []ast.Clause
	p.skipSemis()
	for isLoopClauseKind(p.cur.Kind) {
		clauses = append(clauses, p.parseClause())
		p.skipSemis()
	}
	body := p.parseBlock()
	return &ast.WhileStmt{
		Cond:    cond,
		Clauses: clauses,
		Body:    body,
		Span:    tok.Span,
	}
}

func (p *Parser) parseForStmt() *ast.ForStmt {
	tok := p.advance() // for
	varTok := p.expect(token.IDENT, "expected loop variable identifier after 'for'")
	p.expect(token.IN, "expected 'in' after loop variable")
	var iter ast.Expr
	p.withNoStructLit(true, func() {
		iter = p.parseExpr(0)
	})
	body := p.parseBlock()
	return &ast.ForStmt{
		Var:  varTok.Literal,
		Iter: iter,
		Body: body,
		Span: tok.Span,
	}
}

// ---------- Pratt Expression Parser (§2.3) ----------

// Precedence constants matching ARCHITECTURE.md §2.3.
const (
	bpReason   = 1
	bpImpliesL = 2
	bpImpliesR = 1
	bpOrL      = 4
	bpOrR      = 5
	bpAndL     = 6
	bpAndR     = 7
	bpRelL     = 8
	bpRelR     = 9
	bpRangeL   = 10
	bpRangeR   = 11
	bpTo       = 12
	bpAddL     = 14
	bpAddR     = 15
	bpMulL     = 16
	bpMulR     = 17
	bpUnary    = 18
	bpPowL     = 20
	bpPowR     = 18
	bpPostfix  = 22
)

func (p *Parser) parseExpr(minBP int) ast.Expr {
	left := p.parsePrefix()

	for {
		tok := p.cur

		// Postfix operators
		if tok.Kind == token.TO && bpTo >= minBP {
			p.advance()
			p.expect(token.LBRACKET, "expected '[' after 'to' in unit conversion")
			unit := p.parseUnitExpr(false)
			end := p.expect(token.RBRACKET, "expected ']' after unit in unit conversion")
			left = &ast.UnitConvExpr{
				Expr: left,
				Unit: unit,
				Span: spanTo(left.GetSpan(), end.Span),
			}
			continue
		}

		if bpPostfix >= minBP {
			switch tok.Kind {
			case token.DOT:
				p.advance()
				fTok := p.expectFieldName("expected field name after '.'")
				left = &ast.FieldExpr{
					Target: left,
					Field:  fTok.Literal,
					Span:   spanTo(left.GetSpan(), fTok.Span),
				}
				continue
			case token.LPAREN:
				args, end := p.parseArgList()
				left = &ast.CallExpr{
					Callee: left,
					Args:   args,
					Span:   spanTo(left.GetSpan(), end.Span),
				}
				continue
			case token.LBRACKET:
				p.advance()
				idx := p.parseExpr(0)
				end := p.expect(token.RBRACKET, "expected ']' after index expression")
				left = &ast.IndexExpr{
					Target: left,
					Index:  idx,
					Span:   spanTo(left.GetSpan(), end.Span),
				}
				continue
			case token.COLONCOLON:
				p.advance()
				p.expect(token.LBRACKET, "expected '[' after '::' for turbofish type arguments")
				p.skipSemis()
				var targs []ast.TypeArg
				for p.cur.Kind != token.RBRACKET && p.cur.Kind != token.EOF {
					targs = append(targs, p.parseTypeArg())
					p.skipSemis()
					if p.cur.Kind == token.COMMA {
						p.advance()
						p.skipSemis()
					} else {
						break
					}
				}
				end := p.expect(token.RBRACKET, "expected ']' after turbofish type arguments")
				var args []ast.Expr
				if p.cur.Kind == token.LPAREN {
					args, end = p.parseArgList()
				} else {
					p.errorf(p.cur.Span, "(", p.cur.Kind.String(), "expected '(' after turbofish '::[...]', got %s", p.tokDesc(p.cur))
				}
				left = &ast.CallExpr{
					Callee:   left,
					TypeArgs: targs,
					Args:     args,
					Span:     spanTo(left.GetSpan(), end.Span),
				}
				continue
			}
		}

		// Infix operators
		lbp, rbp, nonAssoc, ok := p.infixBP(tok.Kind)
		if !ok || lbp < minBP {
			break
		}
		p.advance()
		right := p.parseExpr(rbp)
		left = &ast.BinaryExpr{
			Op:    tok.Literal,
			Left:  left,
			Right: right,
			Span:  spanTo(left.GetSpan(), right.GetSpan()),
		}
		if nonAssoc {
			if nextLBP, _, nextNonAssoc, nextOK := p.infixBP(p.cur.Kind); nextOK && nextNonAssoc && nextLBP == lbp {
				p.errorf(p.cur.Span, "non-chained operator", p.cur.Kind.String(), "operator %q is non-associative and cannot be chained", p.cur.Literal)
			}
		}
	}

	return left
}

func (p *Parser) infixBP(k token.Kind) (lbp, rbp int, nonAssoc, ok bool) {
	switch k {
	case token.FAT_ARROW:
		if p.noFatArrow {
			return 0, 0, false, false
		}
		return bpImpliesL, bpImpliesR, false, true
	case token.IFF:
		return bpImpliesL, bpImpliesR, false, true
	case token.OR:
		return bpOrL, bpOrR, false, true
	case token.AND:
		return bpAndL, bpAndR, false, true
	case token.EQ, token.NEQ, token.LT, token.LE, token.GT, token.GE, token.IN:
		return bpRelL, bpRelR, true, true
	case token.DOTDOT, token.DOTDOTEQ:
		return bpRangeL, bpRangeR, true, true
	case token.PLUS, token.MINUS:
		return bpAddL, bpAddR, false, true
	case token.STAR, token.SLASH, token.PERCENT:
		return bpMulL, bpMulR, false, true
	case token.CARET:
		return bpPowL, bpPowR, false, true
	default:
		return 0, 0, false, false
	}
}

func (p *Parser) parsePrefix() ast.Expr {
	switch p.cur.Kind {
	case token.MINUS, token.BANG:
		op := p.advance()
		operand := p.parseExpr(bpUnary)
		return &ast.UnaryExpr{
			Op:      op.Literal,
			Operand: operand,
			Span:    spanTo(op.Span, operand.GetSpan()),
		}
	case token.PROVE, token.CERTIFY:
		return p.parseReasonExpr()
	case token.CHECK:
		return p.parseReasonExpr()
	default:
		return p.parsePrimary()
	}
}

func (p *Parser) parsePrimary() ast.Expr {
	tok := p.cur
	switch tok.Kind {
	case token.INT, token.DEC, token.FLOAT:
		return p.parseNumberLit()
	case token.STRING:
		p.advance()
		return &ast.StringLit{Value: tok.Literal, Raw: strconv.Quote(tok.Literal), Span: tok.Span}
	case token.BOOL:
		p.advance()
		return &ast.BoolLit{Value: tok.Literal == "true", Span: tok.Span}
	case token.PROOF_STATUS:
		p.advance()
		return &ast.StatusLit{Value: tok.Literal, Span: tok.Span}
	case token.IDENT:
		p.advance()
		if !p.noStructLit && p.cur.Kind == token.LBRACE {
			fields, end := p.parseFieldInits()
			return &ast.RecordExpr{
				TypeName: tok.Literal,
				Fields:   fields,
				Span:     spanTo(tok.Span, end.Span),
			}
		}
		return &ast.IdentExpr{Name: tok.Literal, Span: tok.Span}
	case token.HASH_LBRACE:
		return p.parseMapExpr()
	case token.LBRACKET:
		return p.parseListExpr()
	case token.LPAREN:
		return p.parseParenOrTuple()
	case token.LBRACE:
		// Anonymous record literal `{ field: expr, ... }` when unambiguously `IDENT :`
		if isFieldNameToken(p.peek(1).Kind) && p.peek(2).Kind == token.COLON {
			fields, end := p.parseFieldInits()
			return &ast.RecordExpr{
				Fields: fields,
				Span:   spanTo(tok.Span, end.Span),
			}
		}
		return p.parseBlock()
	case token.IF:
		return p.parseIfExpr()
	case token.MATCH:
		return p.parseMatchExpr()
	case token.OR, token.PIPE:
		return p.parseLambdaExpr()
	case token.FORALL, token.EXISTS:
		return p.parseQuantExpr()
	case token.LAGRANGIAN, token.HAMILTONIAN:
		return p.parseMechExpr()
	case token.SOLVE:
		return p.parseSolveExpr()
	case token.SIMULATE:
		return p.parseSimulateExpr()
	default:
		p.errorf(tok.Span, "expression", tok.Kind.String(), "unexpected token %s in expression", p.tokDesc(tok))
		if tok.Kind != token.EOF && tok.Kind != token.RBRACE && tok.Kind != token.RPAREN && tok.Kind != token.RBRACKET && tok.Kind != token.SEMI && tok.Kind != token.COMMA {
			p.advance()
		}
		return &ast.IdentExpr{Name: "<error>", Span: tok.Span}
	}
}

func (p *Parser) parseNumberLit() ast.Expr {
	tok := p.advance()
	var num ast.Expr
	switch tok.Kind {
	case token.INT:
		num = &ast.IntLit{Raw: tok.Literal, Span: tok.Span}
	case token.DEC:
		num = &ast.DecLit{Raw: tok.Literal, Span: tok.Span}
	case token.FLOAT:
		num = &ast.FloatLit{Raw: tok.Literal, Span: tok.Span}
	}
	// Same-line unit brackets: NUMBER [UnitExpr]
	if p.cur.Kind == token.LBRACKET && p.cur.Span.Line == tok.Span.Line {
		p.advance()
		unit := p.parseUnitExpr(false)
		end := p.expect(token.RBRACKET, "expected ']' after unit annotation")
		return &ast.QtyLit{
			Value: num,
			Unit:  unit,
			Span:  spanTo(tok.Span, end.Span),
		}
	}
	return num
}

func (p *Parser) parseArgList() ([]ast.Expr, token.Token) {
	p.expect(token.LPAREN, "expected '('")
	p.skipSemis()
	var args []ast.Expr
	p.withNoStructLit(false, func() {
		for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
			args = append(args, p.parseExpr(0))
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
	})
	end := p.expect(token.RPAREN, "expected ')' after arguments")
	return args, end
}

func (p *Parser) parseListExpr() *ast.ListExpr {
	start := p.advance().Span // [
	p.skipSemis()
	var elems []ast.Expr
	p.withNoStructLit(false, func() {
		for p.cur.Kind != token.RBRACKET && p.cur.Kind != token.EOF {
			elems = append(elems, p.parseExpr(0))
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
	})
	end := p.expect(token.RBRACKET, "expected ']' to close list literal")
	return &ast.ListExpr{Elems: elems, Span: spanTo(start, end.Span)}
}

func (p *Parser) parseMapExpr() *ast.MapExpr {
	start := p.advance().Span // #{
	p.skipSemis()
	var entries []ast.MapEntry
	p.withNoStructLit(false, func() {
		for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
			entryStart := p.cur.Span
			var key ast.Expr
			bare := false
			if isFieldNameToken(p.cur.Kind) && p.peek(1).Kind == token.COLON {
				kt := p.advance()
				key = &ast.StringLit{Value: kt.Literal, Raw: strconv.Quote(kt.Literal), Span: kt.Span}
				bare = true
			} else {
				key = p.parseExpr(0)
			}
			p.expect(token.COLON, "expected ':' between map key and value")
			val := p.parseExpr(0)
			entries = append(entries, ast.MapEntry{
				Key:     key,
				BareKey: bare,
				Value:   val,
				Span:    spanTo(entryStart, val.GetSpan()),
			})
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
	})
	end := p.expect(token.RBRACE, "expected '}' to close map literal")
	return &ast.MapExpr{Entries: entries, Span: spanTo(start, end.Span)}
}

func (p *Parser) parseParenOrTuple() ast.Expr {
	start := p.advance().Span // (
	p.skipSemis()
	if p.cur.Kind == token.RPAREN {
		end := p.advance()
		return &ast.TupleExpr{Span: spanTo(start, end.Span)}
	}
	var first ast.Expr
	var elems []ast.Expr
	isTuple := false
	p.withNoStructLit(false, func() {
		first = p.parseExpr(0)
		p.skipSemis()
		if p.cur.Kind == token.COMMA {
			isTuple = true
			elems = append(elems, first)
			p.advance()
			p.skipSemis()
			for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
				elems = append(elems, p.parseExpr(0))
				p.skipSemis()
				if p.cur.Kind == token.COMMA {
					p.advance()
					p.skipSemis()
				} else {
					break
				}
			}
		}
	})
	end := p.expect(token.RPAREN, "expected ')'")
	if isTuple {
		return &ast.TupleExpr{Elems: elems, Span: spanTo(start, end.Span)}
	}
	return first
}

func (p *Parser) parseFieldInits() ([]ast.FieldInit, token.Token) {
	p.expect(token.LBRACE, "expected '{'")
	p.skipSemis()
	var fields []ast.FieldInit
	p.withNoStructLit(false, func() {
		for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
			nameTok := p.expectFieldName("expected field name")
			fi := ast.FieldInit{Name: nameTok.Literal, Span: nameTok.Span}
			if p.cur.Kind == token.COLON {
				p.advance()
				fi.Value = p.parseExpr(0)
				fi.Span = spanTo(nameTok.Span, fi.Value.GetSpan())
			}
			fields = append(fields, fi)
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
	})
	end := p.expect(token.RBRACE, "expected '}'")
	return fields, end
}

func (p *Parser) parseIfExpr() *ast.IfExpr {
	start := p.advance().Span // if
	var cond ast.Expr
	p.withNoStructLit(true, func() {
		cond = p.parseExpr(0)
	})
	thenBlk := p.parseBlock()
	var elseExpr ast.Expr
	if p.cur.Kind == token.ELSE {
		p.advance()
		if p.cur.Kind == token.IF {
			elseExpr = p.parseIfExpr()
		} else {
			elseExpr = p.parseBlock()
		}
	}
	return &ast.IfExpr{Cond: cond, Then: thenBlk, Else: elseExpr, Span: start}
}

func (p *Parser) parseMatchExpr() *ast.MatchExpr {
	start := p.advance().Span // match
	var target ast.Expr
	p.withNoStructLit(true, func() {
		target = p.parseExpr(0)
	})
	p.expect(token.LBRACE, "expected '{' to begin match arms")
	p.skipSemis()

	var arms []ast.MatchArm
	for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
		startPos := p.pos
		armStart := p.cur.Span
		pat := p.parsePattern()
		var guard ast.Expr
		if p.cur.Kind == token.IF {
			p.advance()
			p.withNoStructLit(true, func() {
				p.withNoFatArrow(true, func() {
					guard = p.parseExpr(0)
				})
			})
		}
		p.expect(token.FAT_ARROW, "expected '=>' after match pattern")
		var body ast.Expr
		if p.cur.Kind == token.LBRACE {
			body = p.parseBlock()
		} else {
			body = p.parseExpr(0)
		}
		arms = append(arms, ast.MatchArm{
			Pattern: pat,
			Guard:   guard,
			Body:    body,
			Span:    spanTo(armStart, body.GetSpan()),
		})
		if p.cur.Kind == token.COMMA {
			p.advance()
			p.skipSemis()
		} else if p.cur.Kind == token.SEMI {
			p.skipSemis()
		} else if p.cur.Kind != token.RBRACE {
			p.errorf(p.cur.Span, ", or }", p.cur.Kind.String(), "expected ',' or '}' after match arm, got %s", p.tokDesc(p.cur))
			p.skipSemis()
		}
		if p.pos == startPos && p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
			p.advance()
		}
	}
	end := p.expect(token.RBRACE, "expected '}' to close match expression")
	return &ast.MatchExpr{Target: target, Arms: arms, Span: spanTo(start, end.Span)}
}

// ---------- Patterns ----------

func (p *Parser) parsePattern() ast.Pattern {
	first := p.parsePatAtom()
	if p.cur.Kind != token.PIPE {
		return first
	}
	alts := []ast.Pattern{first}
	for p.cur.Kind == token.PIPE {
		p.advance()
		alts = append(alts, p.parsePatAtom())
	}
	return &ast.OrPat{Alts: alts, Span: spanTo(first.GetSpan(), alts[len(alts)-1].GetSpan())}
}

func (p *Parser) parsePatAtom() ast.Pattern {
	tok := p.cur
	switch tok.Kind {
	case token.IDENT:
		p.advance()
		if tok.Literal == "_" {
			return &ast.WildcardPat{Span: tok.Span}
		}
		if p.cur.Kind == token.LPAREN {
			p.advance()
			p.skipSemis()
			var args []ast.Pattern
			for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
				args = append(args, p.parsePattern())
				p.skipSemis()
				if p.cur.Kind == token.COMMA {
					p.advance()
					p.skipSemis()
				} else {
					break
				}
			}
			end := p.expect(token.RPAREN, "expected ')' after variant pattern")
			return &ast.VariantPat{Name: tok.Literal, Args: args, Span: spanTo(tok.Span, end.Span)}
		}
		if p.cur.Kind == token.LBRACE {
			p.advance()
			p.skipSemis()
			var fields []ast.FieldPat
			for p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
				ft := p.expectFieldName("expected field name in record pattern")
				fp := ast.FieldPat{Name: ft.Literal, Span: ft.Span}
				if p.cur.Kind == token.COLON {
					p.advance()
					fp.Pattern = p.parsePattern()
				}
				fields = append(fields, fp)
				p.skipSemis()
				if p.cur.Kind == token.COMMA {
					p.advance()
					p.skipSemis()
				} else {
					break
				}
			}
			end := p.expect(token.RBRACE, "expected '}' after record pattern")
			return &ast.RecordPat{Name: tok.Literal, Fields: fields, Span: spanTo(tok.Span, end.Span)}
		}
		return &ast.IdentPat{Name: tok.Literal, Span: tok.Span}

	case token.MINUS:
		minus := p.advance()
		if p.cur.Kind == token.INT || p.cur.Kind == token.DEC || p.cur.Kind == token.FLOAT {
			nt := p.advance()
			var lit ast.Expr
			switch nt.Kind {
			case token.INT:
				lit = &ast.IntLit{Raw: nt.Literal, Span: nt.Span}
			case token.DEC:
				lit = &ast.DecLit{Raw: nt.Literal, Span: nt.Span}
			case token.FLOAT:
				lit = &ast.FloatLit{Raw: nt.Literal, Span: nt.Span}
			}
			u := &ast.UnaryExpr{Op: "-", Operand: lit, Span: spanTo(minus.Span, nt.Span)}
			return &ast.LitPat{Value: u, Span: u.Span}
		}
		p.errorf(p.cur.Span, "number", p.cur.Kind.String(), "expected numeric literal after '-' in pattern")
		return &ast.WildcardPat{Span: minus.Span}

	case token.INT:
		p.advance()
		return &ast.LitPat{Value: &ast.IntLit{Raw: tok.Literal, Span: tok.Span}, Span: tok.Span}
	case token.DEC:
		p.advance()
		return &ast.LitPat{Value: &ast.DecLit{Raw: tok.Literal, Span: tok.Span}, Span: tok.Span}
	case token.FLOAT:
		p.advance()
		return &ast.LitPat{Value: &ast.FloatLit{Raw: tok.Literal, Span: tok.Span}, Span: tok.Span}
	case token.STRING:
		p.advance()
		return &ast.LitPat{Value: &ast.StringLit{Value: tok.Literal, Raw: strconv.Quote(tok.Literal), Span: tok.Span}, Span: tok.Span}
	case token.BOOL:
		p.advance()
		return &ast.LitPat{Value: &ast.BoolLit{Value: tok.Literal == "true", Span: tok.Span}, Span: tok.Span}
	case token.PROOF_STATUS:
		p.advance()
		return &ast.LitPat{Value: &ast.StatusLit{Value: tok.Literal, Span: tok.Span}, Span: tok.Span}

	case token.LBRACKET:
		p.advance()
		p.skipSemis()
		lp := &ast.ListPat{Span: tok.Span}
		for p.cur.Kind != token.RBRACKET && p.cur.Kind != token.EOF {
			if p.cur.Kind == token.DOTDOT {
				p.advance()
				lp.HasRest = true
				if p.cur.Kind == token.IDENT {
					lp.Rest = p.advance().Literal
				}
				p.skipSemis()
				if p.cur.Kind == token.COMMA {
					p.advance()
					p.skipSemis()
				}
				break
			}
			lp.Elems = append(lp.Elems, p.parsePattern())
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
		end := p.expect(token.RBRACKET, "expected ']' to close list pattern")
		lp.Span = spanTo(tok.Span, end.Span)
		return lp

	case token.LPAREN:
		p.advance()
		p.skipSemis()
		var elems []ast.Pattern
		for p.cur.Kind != token.RPAREN && p.cur.Kind != token.EOF {
			elems = append(elems, p.parsePattern())
			p.skipSemis()
			if p.cur.Kind == token.COMMA {
				p.advance()
				p.skipSemis()
			} else {
				break
			}
		}
		end := p.expect(token.RPAREN, "expected ')' to close tuple pattern")
		return &ast.TuplePat{Elems: elems, Span: spanTo(tok.Span, end.Span)}

	default:
		p.errorf(tok.Span, "pattern", tok.Kind.String(), "unexpected token %s in pattern", p.tokDesc(tok))
		if tok.Kind != token.EOF && tok.Kind != token.FAT_ARROW && tok.Kind != token.RBRACE {
			p.advance()
		}
		return &ast.WildcardPat{Span: tok.Span}
	}
}

// ---------- Special domain expressions ----------

func (p *Parser) parseLambdaExpr() *ast.LambdaExpr {
	start := p.cur.Span
	var params []ast.Param
	if p.cur.Kind == token.OR {
		p.advance() // ||
	} else {
		p.advance() // |
		params = p.parseParams(token.PIPE)
		p.expect(token.PIPE, "expected '|' to close lambda parameters")
	}
	var retType ast.TypeExpr
	if p.cur.Kind == token.ARROW {
		p.advance()
		retType = p.parseType()
	}
	var body ast.Expr
	if p.cur.Kind == token.LBRACE {
		body = p.parseBlock()
	} else {
		body = p.parseExpr(0)
	}
	return &ast.LambdaExpr{
		Params:     params,
		ReturnType: retType,
		Body:       body,
		Span:       start,
	}
}

func (p *Parser) parseQuantExpr() *ast.QuantExpr {
	tok := p.advance() // forall | exists
	varTok := p.expect(token.IDENT, "expected bound variable after quantifier")
	p.expect(token.IN, "expected 'in' after quantifier variable")
	var domain ast.Expr
	p.withNoFatArrow(true, func() {
		domain = p.parseExpr(0)
	})
	sep := ":"
	if p.cur.Kind == token.COLON {
		sep = p.advance().Literal
	} else if p.cur.Kind == token.FAT_ARROW {
		sep = p.advance().Literal
	} else {
		p.errorf(p.cur.Span, ": or =>", p.cur.Kind.String(), "expected ':' or '=>' after quantifier domain, got %s", p.tokDesc(p.cur))
	}
	body := p.parseExpr(0)
	return &ast.QuantExpr{
		Kind:   tok.Literal,
		Var:    varTok.Literal,
		Domain: domain,
		Sep:    sep,
		Body:   body,
		Span:   tok.Span,
	}
}

func (p *Parser) parseMechExpr() *ast.MechExpr {
	tok := p.advance() // lagrangian | hamiltonian
	p.expect(token.LPAREN, "expected '(' after "+tok.Literal)
	coords := p.parseExpr(0)
	var momenta ast.Expr
	if p.cur.Kind == token.COMMA {
		p.advance()
		momenta = p.parseExpr(0)
	}
	p.expect(token.RPAREN, "expected ')' after "+tok.Literal+" arguments")

	var body *ast.Block
	if p.cur.Kind == token.LBRACE {
		body = p.parseBlock()
	} else if tok.Kind == token.LAGRANGIAN {
		p.errorf(p.cur.Span, "{", p.cur.Kind.String(), "expected '{' block for lagrangian expression, got %s", p.tokDesc(p.cur))
	}
	return &ast.MechExpr{
		Kind:    tok.Literal,
		Coords:  coords,
		Momenta: momenta,
		Body:    body,
		Span:    tok.Span,
	}
}

func (p *Parser) parseReasonExpr() *ast.ReasonExpr {
	tok := p.advance() // prove | certify | check
	goal := p.parseExpr(bpReason)
	re := &ast.ReasonExpr{
		Kind: tok.Literal,
		Goal: goal,
		Span: tok.Span,
	}
	if tok.Kind == token.CHECK {
		if p.cur.Kind == token.FOR {
			p.advance()
			vt := p.expect(token.IDENT, "expected variable name after 'for'")
			re.ForVar = vt.Literal
			p.expect(token.IN, "expected 'in' after 'for' variable")
			re.ForRange = p.parseExpr(bpReason)
		}
	} else {
		if p.cur.Kind == token.BY {
			p.advance()
			re.Strategy = p.parseStrategy()
		}
	}
	return re
}

func (p *Parser) parseSolveExpr() *ast.SolveExpr {
	tok := p.advance() // solve
	kind := ""
	switch p.cur.Kind {
	case token.SAT, token.CSP:
		kind = p.advance().Literal
	default:
		p.errorf(p.cur.Span, "sat or csp", p.cur.Kind.String(), "expected 'sat' or 'csp' after 'solve', got %s", p.tokDesc(p.cur))
		kind = "sat"
	}
	p.expect(token.LBRACE, "expected '{' to begin solve block")
	p.skipSemis()

	var stmts []ast.SolveStmt
	for p.cur.Kind == token.IDENT {
		if p.cur.Literal == "vars" && p.peek(1).Kind == token.IDENT {
			st := p.advance()
			names := p.parseIdentList()
			p.consumeEndSemi()
			p.skipSemis()
			stmts = append(stmts, ast.SolveStmt{
				Kind:  "vars",
				Names: names,
				Span:  st.Span,
			})
			continue
		}
		if p.cur.Literal == "var" && p.peek(1).Kind == token.IDENT && p.peek(2).Kind == token.IN {
			st := p.advance()
			vt := p.advance()
			p.advance() // in
			dom := p.parseExpr(0)
			p.consumeEndSemi()
			p.skipSemis()
			stmts = append(stmts, ast.SolveStmt{
				Kind:    "var",
				VarName: vt.Literal,
				Domain:  dom,
				Span:    st.Span,
			})
			continue
		}
		break
	}

	var formula ast.Expr
	if p.cur.Kind != token.RBRACE && p.cur.Kind != token.EOF {
		formula = p.parseExpr(0)
		p.skipSemis()
	} else {
		p.errorf(p.cur.Span, "expression", p.cur.Kind.String(), "expected constraint/formula expression in solve block")
	}

	end := p.expect(token.RBRACE, "expected '}' to close solve block")
	return &ast.SolveExpr{
		Kind:    kind,
		Stmts:   stmts,
		Formula: formula,
		Span:    spanTo(tok.Span, end.Span),
	}
}

func (p *Parser) parseSimulateExpr() *ast.SimulateExpr {
	tok := p.advance() // simulate
	var sys ast.Expr
	p.withNoStructLit(true, func() {
		sys = p.parseExpr(0)
	})
	fields, end := p.parseFieldInits()
	return &ast.SimulateExpr{
		System: sys,
		Fields: fields,
		Span:   spanTo(tok.Span, end.Span),
	}
}
