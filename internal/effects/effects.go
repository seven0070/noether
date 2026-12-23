package effects

import (
	"fmt"
	"sort"

	"noether/internal/ast"
	"noether/internal/eval"
	"noether/internal/kernel"
	"noether/internal/ledger"
	"noether/internal/loader"
)

const FFISchemaV1 = "noether.ffi/v1"

// FnEffect describes the statically inferred effects of one top-level item.
type FnEffect struct {
	Name       string   `json:"name"`
	Kind       string   `json:"kind"` // fn, theorem, script
	Effects    []string `json:"effects"`
	Params     []string `json:"params,omitempty"`
	Pure       bool     `json:"pure"`
	Violations []string `json:"violations,omitempty"`
}

// AuditReport is the Level 9 honest effect boundary + FFI manifest for a .noe file.
type AuditReport struct {
	Schema       string        `json:"schema"`
	File         string        `json:"file"`
	SourceSHA256 string        `json:"source_sha256"`
	Status       kernel.Status `json:"status"`
	FileEffects  []string      `json:"file_effects"`
	Items        []FnEffect    `json:"items"`
}

// stdoutBuiltins write to the process's stdout (an io effect, but not a host-state write).
var stdoutBuiltins = map[string]bool{"println": true, "print": true}

// isIOBuiltin: a builtin has an io effect if it writes stdout or is declared in the evaluator's
// host-effect table (internal/eval/host_effects.go), the same table the runtime sandbox denial and
// the repair escape screen derive from. There is no separate list here to drift: the old hardcoded
// names (read_file, write_file, env, now, http_get, exec) were never registered builtins.
func isIOBuiltin(name string) bool {
	return stdoutBuiltins[name] || eval.IsHostEffectBuiltin(name)
}

var aiBuiltins = map[string]bool{
	"llm": true, "conjecture": true, "ask_ai": true, "verify_ai": true,
}

// Audit statically inspects a .noe file's AST for pure/io/ai effect boundaries.
// Hard Level 9 rule: theorem blocks MUST be strictly pure (any io/ai call -> REFUTED).
func Audit(file string) (AuditReport, error) {
	rep := AuditReport{
		Schema:       FFISchemaV1,
		File:         file,
		SourceSHA256: ledger.FileSHA256(file),
		Status:       kernel.StatusChecked,
	}
	g, lbag := loader.Load(file)
	if lbag != nil && lbag.HasErrors() {
		rep.Status = kernel.StatusRefuted
		return rep, fmt.Errorf("effects: load errors in %s", file)
	}
	var f *ast.File
	for _, name := range g.Order {
		if m := g.Modules[name]; m != nil && m.File != nil {
			f = m.File
		}
	}
	if f == nil {
		return rep, fmt.Errorf("effects: empty AST for %s", file)
	}

	fileEff := map[string]bool{}
	for _, item := range f.Items {
		switch x := item.(type) {
		case *ast.FnDecl:
			eff := map[string]bool{}
			scanBlock(x.Body, eff)
			list := effList(eff)
			for _, e := range list {
				if e != "pure" {
					fileEff[e] = true
				}
			}
			var ps []string
			for _, p := range x.Params {
				ps = append(ps, p.Name)
			}
			rep.Items = append(rep.Items, FnEffect{
				Name:    x.Name,
				Kind:    "fn",
				Effects: list,
				Params:  ps,
				Pure:    len(list) == 1 && list[0] == "pure",
			})
		case *ast.TheoremDecl:
			eff := map[string]bool{}
			scanExpr(x.Requires, eff)
			scanExpr(x.Body, eff)
			list := effList(eff)
			fe := FnEffect{
				Name:    x.Name,
				Kind:    "theorem",
				Effects: list,
				Pure:    len(list) == 1 && list[0] == "pure",
			}
			if !fe.Pure {
				fe.Violations = append(fe.Violations, fmt.Sprintf("theorem %s must be pure, found %v", x.Name, list))
				rep.Status = kernel.StatusRefuted
			}
			rep.Items = append(rep.Items, fe)
		case *ast.ExprStmt:
			eff := map[string]bool{}
			scanExpr(x.Expr, eff)
			for k := range eff {
				fileEff[k] = true
			}
		}
	}
	rep.FileEffects = effList(fileEff)
	return rep, nil
}

func effList(m map[string]bool) []string {
	if len(m) == 0 {
		return []string{"pure"}
	}
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

func scanBlock(b *ast.Block, eff map[string]bool) {
	if b == nil {
		return
	}
	for _, st := range b.Stmts {
		switch s := st.(type) {
		case *ast.LetDecl:
			scanExpr(s.Value, eff)
		case *ast.AssignStmt:
			scanExpr(s.Target, eff)
			scanExpr(s.Value, eff)
		case *ast.ReturnStmt:
			scanExpr(s.Value, eff)
		case *ast.WhileStmt:
			scanExpr(s.Cond, eff)
			scanBlock(s.Body, eff)
		case *ast.ExprStmt:
			scanExpr(s.Expr, eff)
		}
	}
	scanExpr(b.Tail, eff)
}

func scanExpr(e ast.Expr, eff map[string]bool) {
	if e == nil {
		return
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		scanExpr(x.Operand, eff)
	case *ast.BinaryExpr:
		scanExpr(x.Left, eff)
		scanExpr(x.Right, eff)
	case *ast.CallExpr:
		if id, ok := x.Callee.(*ast.IdentExpr); ok {
			if isIOBuiltin(id.Name) {
				eff["io"] = true
			}
			if aiBuiltins[id.Name] {
				eff["ai"] = true
			}
		}
		for _, a := range x.Args {
			scanExpr(a, eff)
		}
	case *ast.IfExpr:
		scanExpr(x.Cond, eff)
		scanBlock(x.Then, eff)
		if b, ok := x.Else.(*ast.Block); ok {
			scanBlock(b, eff)
		} else if ie, ok := x.Else.(*ast.IfExpr); ok {
			scanExpr(ie, eff)
		}
	}
}
