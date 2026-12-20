package loader

import "noether/internal/ast"

// Module represents a loaded, parsed Noether source module.
type Module struct {
	Path    string
	File    *ast.File
	Source  string
	Imports []string
}

// Graph holds the acyclic module dependency graph in topological order.
type Graph struct {
	Entry   string
	Order   []string
	Modules map[string]*Module
	Sources map[string]string
}
