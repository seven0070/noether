package repair

import (
	"testing"

	"noether/internal/loader"
	"noether/internal/parser"
	"noether/internal/types"
)

// checkProg parses and type-checks one in-memory source (tests only).
func checkProg(t *testing.T, src string) *types.TypedProgram {
	t.Helper()
	file, pbag := parser.Parse("t.noe", src)
	if pbag.HasErrors() {
		t.Fatalf("parse: %s", pbag.Render(map[string]string{"t.noe": src}))
	}
	g := &loader.Graph{
		Entry: "t.noe", Order: []string{"t.noe"},
		Modules: map[string]*loader.Module{"t.noe": {Path: "t.noe", File: file, Source: src}},
		Sources: map[string]string{"t.noe": src},
	}
	prog, bag := types.CheckProgram(g, types.Options{})
	if bag != nil && bag.HasErrors() {
		t.Fatalf("check: %s", bag.Render(g.Sources))
	}
	return prog
}
