package parser

import (
	"noether/internal/diag"
	"noether/internal/lexer"
	"noether/internal/token"
)

// Parser parses a Noether source file into an AST.
type Parser struct {
	lex         *lexer.Lexer
	bag         *diag.Bag
	file        string
	tokens      []token.Token
	trivia      []lexer.Trivia
	pos         int
	cur         token.Token
	noStructLit bool
	noFatArrow  bool
}

// Trivia returns all comment trivia captured while lexing the source file.
func (p *Parser) Trivia() []lexer.Trivia {
	return p.trivia
}
