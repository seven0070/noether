package types

import (
	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/loader"
)

// Options controls strictness and runtime-guard emission during static checking.
type Options struct {
	Strict           bool
	RuntimeContracts bool
}

// TypedProgram holds checked module metadata and collected proof obligations.
type TypedProgram struct {
	Graph       *loader.Graph
	Obligations []kernel.Obligation
	TypeInfo    map[ast.Node]TypeInfo
	Dims        *DimEnv
	VCs         []VC
	Exports     map[string]map[string]Type
}

// Checker runs type, dimension, and verification-condition checking.
type Checker struct {
	Opts Options
}

func CheckProgram(g *loader.Graph, opts Options) (*TypedProgram, *diag.Bag) {
	c := &Checker{Opts: opts}
	return c.Check(g)
}
