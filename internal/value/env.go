package value

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
)

// Binding stores a lexical variable binding with mutability and const flags.
type Binding struct {
	Val     Value
	Mutable bool
	IsConst bool
}

func (e *Env) ensureMap() {
	if e.bindings == nil {
		e.bindings = make(map[string]Binding)
	}
}

// IsFrozen reports whether this scope is an immutable snapshot produced by Snapshot.
func (e *Env) IsFrozen() bool {
	return e != nil && e.frozen
}

// Define binds a variable in the current lexical scope (allowing shadowing).
func (e *Env) Define(name string, val Value, mutable, isConst bool) {
	if e.frozen {
		panic(fmt.Sprintf("internal error: cannot define binding %q in frozen snapshot Env", name))
	}
	e.ensureMap()
	e.bindings[name] = Binding{
		Val:     val,
		Mutable: mutable,
		IsConst: isConst,
	}
}

// DefineConst binds an immutable constant in the current scope.
func (e *Env) DefineConst(name string, val Value) {
	e.Define(name, val, false, true)
}

// DefineLet binds a let variable (mutable only if explicitly declared `let mut`).
func (e *Env) DefineLet(name string, val Value, mutable bool) {
	e.Define(name, val, mutable, false)
}

// Assign updates an existing mutable variable in the nearest enclosing scope.
// Emits E_UNDEFINED if missing, or E_IMMUTABLE if binding is immutable/const or snapshot-frozen.
func (e *Env) Assign(name string, val Value, span diag.Span) error {
	for cur := e; cur != nil; cur = cur.Parent {
		if cur.bindings == nil {
			continue
		}
		b, ok := cur.bindings[name]
		if !ok {
			continue
		}
		if cur.frozen {
			return &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_IMMUTABLE",
					Severity: "error",
					Span:     span,
					Message:  fmt.Sprintf("cannot assign to binding %q in immutable snapshot", name),
					Hint:     "parallel workers cannot mutate outer bindings; bind a local `let mut` inside the closure",
				},
			}
		}
		if b.IsConst || !b.Mutable {
			return &diag.RuntimeError{
				Diag: diag.Diagnostic{
					Code:     "E_IMMUTABLE",
					Severity: "error",
					Span:     span,
					Message:  fmt.Sprintf("cannot assign to immutable binding %q", name),
					Hint:     "declare with `let mut` to allow reassignment",
				},
			}
		}
		b.Val = val
		cur.bindings[name] = b
		return nil
	}
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_UNDEFINED",
			Severity: "error",
			Span:     span,
			Message:  fmt.Sprintf("undefined variable %q", name),
		},
	}
}

// Lookup searches the lexical scope chain for name.
func (e *Env) Lookup(name string) (Value, bool) {
	for cur := e; cur != nil; cur = cur.Parent {
		if cur.bindings == nil {
			continue
		}
		if b, ok := cur.bindings[name]; ok {
			return b.Val, true
		}
	}
	return nil, false
}

// LookupBinding returns the full Binding from the nearest enclosing scope.
func (e *Env) LookupBinding(name string) (Binding, bool) {
	for cur := e; cur != nil; cur = cur.Parent {
		if cur.bindings == nil {
			continue
		}
		if b, ok := cur.bindings[name]; ok {
			return b, true
		}
	}
	return Binding{}, false
}

// HasMutBinding reports whether the nearest visible binding for name is mutable (and non-const).
func (e *Env) HasMutBinding(name string) bool {
	b, ok := e.LookupBinding(name)
	return ok && b.Mutable && !b.IsConst
}

// Snapshot deep-clones the lexical scope chain, binding maps, mutable containers,
// and closure environments into a fresh frozen root chain so parallel workers never
// race on Env maps or shared mutable containers. Original Binding.Mutable flags are
// preserved for inspection via LookupBinding / HasMutBinding, while Assign rejects
// writes to snapshot scopes with E_IMMUTABLE.
func (e *Env) Snapshot() *Env {
	if e == nil {
		return nil
	}
	envMemo := make(map[*Env]*Env)
	fnMemo := make(map[*FnVal]*FnVal)
	ptrMemo := make(map[any]any)
	return snapshotEnvMemo(e, envMemo, fnMemo, ptrMemo)
}

func snapshotEnvMemo(e *Env, envMemo map[*Env]*Env, fnMemo map[*FnVal]*FnVal, ptrMemo map[any]any) *Env {
	if e == nil {
		return nil
	}
	if cp, ok := envMemo[e]; ok {
		return cp
	}
	cp := &Env{
		frozen: true,
	}
	envMemo[e] = cp
	if e.Parent != nil {
		cp.Parent = snapshotEnvMemo(e.Parent, envMemo, fnMemo, ptrMemo)
	}
	if len(e.bindings) > 0 {
		cp.bindings = make(map[string]Binding, len(e.bindings))
		for k, b := range e.bindings {
			cp.bindings[k] = Binding{
				Val:     cloneValueMemo(b.Val, envMemo, fnMemo, ptrMemo),
				Mutable: b.Mutable,
				IsConst: b.IsConst,
			}
		}
	}
	return cp
}

func cloneValueMemo(v Value, envMemo map[*Env]*Env, fnMemo map[*FnVal]*FnVal, ptrMemo map[any]any) Value {
	if v == nil {
		return nil
	}
	switch x := v.(type) {
	case ListVal:
		if x.Items == nil {
			return x
		}
		items := make([]Value, len(x.Items))
		for i, it := range x.Items {
			items[i] = cloneValueMemo(it, envMemo, fnMemo, ptrMemo)
		}
		return ListVal{Items: items}
	case TupleVal:
		if x.Items == nil {
			return x
		}
		items := make([]Value, len(x.Items))
		for i, it := range x.Items {
			items[i] = cloneValueMemo(it, envMemo, fnMemo, ptrMemo)
		}
		return TupleVal{Items: items}
	case *MapVal:
		if x == nil {
			return (*MapVal)(nil)
		}
		if cp, ok := ptrMemo[x]; ok {
			return cp.(*MapVal)
		}
		out := &MapVal{
			Entries: make(map[string]Value, len(x.Entries)),
			Keys:    make(map[string]Value, len(x.Keys)),
			Order:   make([]string, len(x.Order)),
		}
		ptrMemo[x] = out
		copy(out.Order, x.Order)
		for k, mv := range x.Entries {
			out.Entries[k] = cloneValueMemo(mv, envMemo, fnMemo, ptrMemo)
		}
		for k, kv := range x.Keys {
			out.Keys[k] = cloneValueMemo(kv, envMemo, fnMemo, ptrMemo)
		}
		return out
	case *RecordVal:
		if x == nil {
			return (*RecordVal)(nil)
		}
		if cp, ok := ptrMemo[x]; ok {
			return cp.(*RecordVal)
		}
		out := &RecordVal{
			TypeName: x.TypeName,
			Fields:   make(map[string]Value, len(x.Fields)),
			Order:    make([]string, len(x.Order)),
		}
		ptrMemo[x] = out
		copy(out.Order, x.Order)
		for k, fv := range x.Fields {
			out.Fields[k] = cloneValueMemo(fv, envMemo, fnMemo, ptrMemo)
		}
		return out
	case *ADTVal:
		if x == nil {
			return (*ADTVal)(nil)
		}
		if cp, ok := ptrMemo[x]; ok {
			return cp.(*ADTVal)
		}
		out := &ADTVal{
			TypeName: x.TypeName,
			Variant:  x.Variant,
		}
		ptrMemo[x] = out
		if x.Fields != nil {
			out.Fields = make([]Value, len(x.Fields))
			for i, fv := range x.Fields {
				out.Fields[i] = cloneValueMemo(fv, envMemo, fnMemo, ptrMemo)
			}
		}
		if x.FieldNames != nil {
			out.FieldNames = make([]string, len(x.FieldNames))
			copy(out.FieldNames, x.FieldNames)
		}
		if x.Named != nil {
			out.Named = make(map[string]Value, len(x.Named))
			for k, fv := range x.Named {
				out.Named[k] = cloneValueMemo(fv, envMemo, fnMemo, ptrMemo)
			}
		}
		return out
	case TensorVal:
		if x.T == nil {
			return x
		}
		return TensorVal{T: x.T.Clone()}
	case QtyVal:
		out := QtyVal{
			Mag:           cloneValueMemo(x.Mag, envMemo, fnMemo, ptrMemo),
			Dim:           x.Dim,
			Unit:          x.Unit,
			DisplayFactor: x.DisplayFactor,
		}
		if x.DisplayScale != nil {
			out.DisplayScale = new(big.Rat).Set(x.DisplayScale)
		}
		return out
	case DualVal:
		return DualVal{
			Val:     cloneValueMemo(x.Val, envMemo, fnMemo, ptrMemo),
			Deriv:   cloneValueMemo(x.Deriv, envMemo, fnMemo, ptrMemo),
			DimVal:  x.DimVal,
			DimSeed: x.DimSeed,
		}
	case SymVal:
		if x.DimEnv == nil {
			return x
		}
		de := make(map[string]dim.Vec, len(x.DimEnv))
		for k, dv := range x.DimEnv {
			de[k] = dv
		}
		return SymVal{Expr: x.Expr, DimEnv: de}
	case *FnVal:
		if x == nil {
			return (*FnVal)(nil)
		}
		if cp, ok := fnMemo[x]; ok {
			return cp
		}
		out := &FnVal{
			Name:      x.Name,
			BlockBody: x.BlockBody,
			ExprBody:  x.ExprBody,
			Decl:      x.Decl,
			IsLambda:  x.IsLambda,
			Span:      x.Span,
		}
		if x.Params != nil {
			out.Params = make([]string, len(x.Params))
			copy(out.Params, x.Params)
		}
		fnMemo[x] = out
		if x.Closure != nil {
			out.Closure = snapshotEnvMemo(x.Closure, envMemo, fnMemo, ptrMemo)
		}
		return out
	default:
		return v
	}
}

// Names returns sorted binding names defined directly in this scope.
func (e *Env) Names() []string {
	if e == nil || len(e.bindings) == 0 {
		return nil
	}
	names := make([]string, 0, len(e.bindings))
	for k := range e.bindings {
		names = append(names, k)
	}
	sort.Strings(names)
	return names
}

// AllNames returns sorted unique binding names visible across the lexical chain.
func (e *Env) AllNames() []string {
	seen := make(map[string]bool)
	for cur := e; cur != nil; cur = cur.Parent {
		for k := range cur.bindings {
			seen[k] = true
		}
	}
	names := make([]string, 0, len(seen))
	for k := range seen {
		names = append(names, k)
	}
	sort.Strings(names)
	return names
}

// --- Closure capture helpers for par_* safety ---

// ClosureFreeVars returns the sorted unique free variable names referenced (read or assigned)
// by fn's AST body, excluding fn's parameters and locally bound/shadowed names.
func ClosureFreeVars(fn *FnVal) []string {
	if fn == nil {
		return nil
	}
	bound := make(map[string]bool, len(fn.Params)+1)
	if fn.Name != "" && !fn.IsLambda {
		bound[fn.Name] = true
	}
	for _, p := range fn.Params {
		bound[p] = true
	}
	free := make(map[string]bool)
	if fn.BlockBody != nil {
		collectBlockFreeVars(fn.BlockBody, bound, free)
	}
	if fn.ExprBody != nil {
		collectExprFreeVars(fn.ExprBody, bound, free)
	}
	if len(free) == 0 {
		return nil
	}
	out := make([]string, 0, len(free))
	for k := range free {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// ClosureMutCaptures returns the sorted unique names of outer mutable bindings
// captured (read or assigned) directly or transitively by fn (including through
// closures returned by factories or stored inside containers).
func ClosureMutCaptures(fn *FnVal) []string {
	if fn == nil || fn.Closure == nil {
		return nil
	}
	seenFn := make(map[*FnVal]bool)
	seenPtr := make(map[any]bool)
	found := make(map[string]bool)
	closureMutCapturesRec(fn, seenFn, seenPtr, found)
	if len(found) == 0 {
		return nil
	}
	muts := make([]string, 0, len(found))
	for k := range found {
		muts = append(muts, k)
	}
	sort.Strings(muts)
	return muts
}

func closureMutCapturesRec(fn *FnVal, seenFn map[*FnVal]bool, seenPtr map[any]bool, out map[string]bool) {
	if fn == nil || fn.Closure == nil || seenFn[fn] {
		return
	}
	seenFn[fn] = true
	for _, name := range ClosureFreeVars(fn) {
		b, ok := fn.Closure.LookupBinding(name)
		if !ok {
			continue
		}
		if b.Mutable && !b.IsConst {
			out[name] = true
		}
		valueMutCapturesRec(b.Val, seenFn, seenPtr, out)
	}
}

func valueMutCapturesRec(v Value, seenFn map[*FnVal]bool, seenPtr map[any]bool, out map[string]bool) {
	if v == nil {
		return
	}
	switch x := v.(type) {
	case *FnVal:
		closureMutCapturesRec(x, seenFn, seenPtr, out)
	case ListVal:
		for _, it := range x.Items {
			valueMutCapturesRec(it, seenFn, seenPtr, out)
		}
	case TupleVal:
		for _, it := range x.Items {
			valueMutCapturesRec(it, seenFn, seenPtr, out)
		}
	case *MapVal:
		if x == nil || seenPtr[x] {
			return
		}
		seenPtr[x] = true
		for _, k := range x.Order {
			if kv, ok := x.Keys[k]; ok {
				valueMutCapturesRec(kv, seenFn, seenPtr, out)
			}
			if mv, ok := x.Entries[k]; ok {
				valueMutCapturesRec(mv, seenFn, seenPtr, out)
			}
		}
	case *RecordVal:
		if x == nil || seenPtr[x] {
			return
		}
		seenPtr[x] = true
		for _, k := range x.Order {
			if fv, ok := x.Fields[k]; ok {
				valueMutCapturesRec(fv, seenFn, seenPtr, out)
			}
		}
		for k, fv := range x.Fields {
			_ = k
			valueMutCapturesRec(fv, seenFn, seenPtr, out)
		}
	case *ADTVal:
		if x == nil || seenPtr[x] {
			return
		}
		seenPtr[x] = true
		for _, fv := range x.Fields {
			valueMutCapturesRec(fv, seenFn, seenPtr, out)
		}
		for _, fv := range x.Named {
			valueMutCapturesRec(fv, seenFn, seenPtr, out)
		}
	case QtyVal:
		valueMutCapturesRec(x.Mag, seenFn, seenPtr, out)
	case DualVal:
		valueMutCapturesRec(x.Val, seenFn, seenPtr, out)
		valueMutCapturesRec(x.Deriv, seenFn, seenPtr, out)
	}
}

// CheckParCapture rejects any closure passed to par_* that captures or writes
// an outer `let mut` binding with E_PAR_MUTABLE_CAPTURE.
func CheckParCapture(fn *FnVal, span diag.Span) error {
	muts := ClosureMutCaptures(fn)
	if len(muts) == 0 {
		return nil
	}
	return &diag.RuntimeError{
		Diag: diag.Diagnostic{
			Code:     "E_PAR_MUTABLE_CAPTURE",
			Severity: "error",
			Span:     span,
			Message:  fmt.Sprintf("closure passed to parallel primitive captures outer mutable binding(s): %s", strings.Join(muts, ", ")),
			Hint:     "copy needed values into immutable `let` bindings before calling par_*",
		},
	}
}

func cloneBound(bound map[string]bool) map[string]bool {
	out := make(map[string]bool, len(bound)+4)
	for k, v := range bound {
		out[k] = v
	}
	return out
}

func collectPatBindings(p ast.Pattern, dst map[string]bool) {
	if p == nil {
		return
	}
	switch pt := p.(type) {
	case *ast.IdentPat:
		if pt.Name != "" && pt.Name != "_" {
			dst[pt.Name] = true
		}
	case *ast.VariantPat:
		for _, a := range pt.Args {
			collectPatBindings(a, dst)
		}
	case *ast.RecordPat:
		for _, f := range pt.Fields {
			if f.Pattern == nil {
				if f.Name != "" && f.Name != "_" {
					dst[f.Name] = true
				}
			} else {
				collectPatBindings(f.Pattern, dst)
			}
		}
	case *ast.ListPat:
		for _, el := range pt.Elems {
			collectPatBindings(el, dst)
		}
		if pt.HasRest && pt.Rest != "" && pt.Rest != "_" {
			dst[pt.Rest] = true
		}
	case *ast.TuplePat:
		for _, el := range pt.Elems {
			collectPatBindings(el, dst)
		}
	case *ast.OrPat:
		for _, alt := range pt.Alts {
			collectPatBindings(alt, dst)
		}
	}
}

func collectBlockFreeVars(b *ast.Block, bound, free map[string]bool) {
	if b == nil {
		return
	}
	local := cloneBound(bound)
	for _, st := range b.Stmts {
		collectStmtFreeVars(st, local, free)
	}
	if b.Tail != nil {
		collectExprFreeVars(b.Tail, local, free)
	}
}

func collectStmtFreeVars(st ast.Stmt, local, free map[string]bool) {
	if st == nil {
		return
	}
	switch s := st.(type) {
	case *ast.ConstDecl:
		collectExprFreeVars(s.Value, local, free)
		if s.Name != "" {
			local[s.Name] = true
		}
	case *ast.LetDecl:
		collectExprFreeVars(s.Value, local, free)
		if s.Name != "" {
			local[s.Name] = true
		}
	case *ast.SymDecl:
		for _, name := range s.Names {
			if name != "" {
				local[name] = true
			}
		}
	case *ast.FnDecl:
		if s.Name != "" {
			local[s.Name] = true
		}
		fb := cloneBound(local)
		for _, p := range s.Params {
			fb[p.Name] = true
		}
		for _, cl := range s.Clauses {
			collectExprFreeVars(cl.Expr, fb, free)
		}
		collectBlockFreeVars(s.Body, fb, free)
	case *ast.TypeDecl:
		if s.Name != "" {
			local[s.Name] = true
		}
		for _, v := range s.Variants {
			if v.Name != "" {
				local[v.Name] = true
			}
		}
	case *ast.AssignStmt:
		collectLValueFreeVars(s.Target, local, free)
		collectExprFreeVars(s.Value, local, free)
	case *ast.ExprStmt:
		collectExprFreeVars(s.Expr, local, free)
	case *ast.ReturnStmt:
		collectExprFreeVars(s.Value, local, free)
	case *ast.WhileStmt:
		collectExprFreeVars(s.Cond, local, free)
		for _, cl := range s.Clauses {
			collectExprFreeVars(cl.Expr, local, free)
		}
		collectBlockFreeVars(s.Body, local, free)
	case *ast.ForStmt:
		collectExprFreeVars(s.Iter, local, free)
		fb := cloneBound(local)
		if s.Var != "" {
			fb[s.Var] = true
		}
		collectBlockFreeVars(s.Body, fb, free)
	}
}

func collectLValueFreeVars(target ast.Expr, bound, free map[string]bool) {
	if target == nil {
		return
	}
	switch t := target.(type) {
	case *ast.IdentExpr:
		if t.Name != "" && !bound[t.Name] {
			free[t.Name] = true
		}
	case *ast.IndexExpr:
		collectLValueFreeVars(t.Target, bound, free)
		collectExprFreeVars(t.Index, bound, free)
	case *ast.FieldExpr:
		collectLValueFreeVars(t.Target, bound, free)
	default:
		collectExprFreeVars(target, bound, free)
	}
}

func collectExprFreeVars(expr ast.Expr, bound, free map[string]bool) {
	if expr == nil {
		return
	}
	switch e := expr.(type) {
	case *ast.IdentExpr:
		if e.Name != "" && !bound[e.Name] {
			free[e.Name] = true
		}
	case *ast.Block:
		collectBlockFreeVars(e, bound, free)
	case *ast.UnaryExpr:
		collectExprFreeVars(e.Operand, bound, free)
	case *ast.BinaryExpr:
		collectExprFreeVars(e.Left, bound, free)
		collectExprFreeVars(e.Right, bound, free)
	case *ast.UnitConvExpr:
		collectExprFreeVars(e.Expr, bound, free)
	case *ast.CallExpr:
		collectExprFreeVars(e.Callee, bound, free)
		for _, a := range e.Args {
			collectExprFreeVars(a, bound, free)
		}
	case *ast.IndexExpr:
		collectExprFreeVars(e.Target, bound, free)
		collectExprFreeVars(e.Index, bound, free)
	case *ast.FieldExpr:
		collectExprFreeVars(e.Target, bound, free)
	case *ast.ListExpr:
		for _, el := range e.Elems {
			collectExprFreeVars(el, bound, free)
		}
	case *ast.TupleExpr:
		for _, el := range e.Elems {
			collectExprFreeVars(el, bound, free)
		}
	case *ast.MapExpr:
		for _, en := range e.Entries {
			if !en.BareKey {
				collectExprFreeVars(en.Key, bound, free)
			}
			collectExprFreeVars(en.Value, bound, free)
		}
	case *ast.RecordExpr:
		for _, f := range e.Fields {
			if f.Value == nil {
				if f.Name != "" && !bound[f.Name] {
					free[f.Name] = true
				}
			} else {
				collectExprFreeVars(f.Value, bound, free)
			}
		}
	case *ast.IfExpr:
		collectExprFreeVars(e.Cond, bound, free)
		collectBlockFreeVars(e.Then, bound, free)
		collectExprFreeVars(e.Else, bound, free)
	case *ast.MatchExpr:
		collectExprFreeVars(e.Target, bound, free)
		for _, arm := range e.Arms {
			ab := cloneBound(bound)
			collectPatBindings(arm.Pattern, ab)
			collectExprFreeVars(arm.Guard, ab, free)
			collectExprFreeVars(arm.Body, ab, free)
		}
	case *ast.LambdaExpr:
		lb := cloneBound(bound)
		for _, p := range e.Params {
			lb[p.Name] = true
		}
		collectExprFreeVars(e.Body, lb, free)
	case *ast.QuantExpr:
		collectExprFreeVars(e.Domain, bound, free)
		qb := cloneBound(bound)
		if e.Var != "" {
			qb[e.Var] = true
		}
		collectExprFreeVars(e.Body, qb, free)
	case *ast.MechExpr:
		collectExprFreeVars(e.Coords, bound, free)
		collectExprFreeVars(e.Momenta, bound, free)
		collectBlockFreeVars(e.Body, bound, free)
	case *ast.ReasonExpr:
		if e.ForRange != nil {
			collectExprFreeVars(e.ForRange, bound, free)
			rb := cloneBound(bound)
			if e.ForVar != "" {
				rb[e.ForVar] = true
			}
			collectExprFreeVars(e.Goal, rb, free)
		} else {
			collectExprFreeVars(e.Goal, bound, free)
		}
	case *ast.SolveExpr:
		sb := cloneBound(bound)
		for _, st := range e.Stmts {
			if st.Domain != nil {
				collectExprFreeVars(st.Domain, sb, free)
			}
			for _, name := range st.Names {
				sb[name] = true
			}
			if st.VarName != "" {
				sb[st.VarName] = true
			}
		}
		collectExprFreeVars(e.Formula, sb, free)
	case *ast.SimulateExpr:
		collectExprFreeVars(e.System, bound, free)
		for _, f := range e.Fields {
			if f.Value == nil {
				if f.Name != "" && !bound[f.Name] {
					free[f.Name] = true
				}
			} else {
				collectExprFreeVars(f.Value, bound, free)
			}
		}
	case *ast.QtyLit:
		collectExprFreeVars(e.Value, bound, free)
	}
}
