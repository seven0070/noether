package ast

import "noether/internal/diag"

type Node interface {
	GetSpan() diag.Span
}

type Decl interface {
	Node
	isDecl()
}

type Stmt interface {
	Node
	isStmt()
}

type Expr interface {
	Node
	isExpr()
}

type TypeExpr interface {
	Node
	isTypeExpr()
	isTypeArg()
}

type Pattern interface {
	Node
	isPattern()
}

// File is a parsed Noether source file.
type File struct {
	Path    string
	Module  string
	Imports []ImportDecl
	Items   []Node
	Span    diag.Span
}

func (f *File) GetSpan() diag.Span { return f.Span }

// ImportDecl represents an import statement.
type ImportDecl struct {
	Path   string
	Alias  string
	Names  []string
	IsPath bool
	Span   diag.Span
}

func (d *ImportDecl) GetSpan() diag.Span { return d.Span }
func (d *ImportDecl) isDecl()            {}

// Block holds a sequence of statements and an optional trailing expression.
type Block struct {
	Stmts []Stmt
	Tail  Expr
	Span  diag.Span
}

func (b *Block) GetSpan() diag.Span { return b.Span }
func (b *Block) isExpr()            {}
