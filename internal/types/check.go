package types

import (
	"fmt"
	"math/big"
	"path/filepath"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/pde"
)

type binding struct {
	Type    Type
	Mutable bool
	IsConst bool
}

type scope struct {
	parent *scope
	vars   map[string]*binding
}

func newScope(parent *scope) *scope {
	return &scope{parent: parent, vars: make(map[string]*binding)}
}

func (s *scope) define(name string, t Type, mutable, isConst bool) {
	s.vars[name] = &binding{Type: t, Mutable: mutable, IsConst: isConst}
}

func (s *scope) lookup(name string) (*binding, bool) {
	for cur := s; cur != nil; cur = cur.parent {
		if b, ok := cur.vars[name]; ok {
			return b, true
		}
	}
	return nil, false
}

type fnContract struct {
	Params   []string
	Requires []ast.Expr
	Ensures  []ast.Expr
}

type checkState struct {
	opts                Options
	bag                 *diag.Bag
	dims                *DimEnv
	subst               Subst
	nextTVar            int
	nextVCID            int
	nextTemp            int
	entryDir            string
	typeInfo            map[ast.Node]TypeInfo
	typeDefs            map[string]Type      // nominal ADTs and type aliases
	adts                map[string]*ADTType  // nominal ADTs by name
	ctors               map[string]*ctorInfo // ADT variant constructor -> ADT + variant
	vcs                 []VC
	obs                 []kernel.Obligation
	exports             map[string]map[string]Type
	curRet              Type
	curEnsures          []ast.Expr
	inLoop              int
	moduleMap           map[string]map[string]Type // module path -> exported symbols
	fnContracts         map[string]*fnContract
	fnMutates           map[string]map[string]bool
	nodeMutates         map[ast.Node]map[string]bool
	fnCapturesMut       map[string]string
	fnReturnsMutClosure map[string]string
	nodeCapturesMut     map[ast.Node]string
}

type ctorInfo struct {
	ADT     *ADTType
	Variant VariantDef
}

func newCheckState(opts Options) *checkState {
	st := &checkState{
		opts:                opts,
		bag:                 &diag.Bag{},
		dims:                NewDimEnv(),
		subst:               Subst{},
		typeInfo:            make(map[ast.Node]TypeInfo),
		typeDefs:            make(map[string]Type),
		adts:                make(map[string]*ADTType),
		ctors:               make(map[string]*ctorInfo),
		exports:             make(map[string]map[string]Type),
		moduleMap:           make(map[string]map[string]Type),
		fnContracts:         make(map[string]*fnContract),
		fnMutates:           make(map[string]map[string]bool),
		nodeMutates:         make(map[ast.Node]map[string]bool),
		fnCapturesMut:       make(map[string]string),
		fnReturnsMutClosure: make(map[string]string),
		nodeCapturesMut:     make(map[ast.Node]string),
	}
	// Predeclare built-in Option[T] and Result[T, E] constructors.
	tOpt := &TypeVar{ID: -100, Name: "T"}
	optADT := &ADTType{
		Name:     "Option",
		TypeArgs: []Type{tOpt},
		Variants: []VariantDef{
			{Name: "Some", Tuple: []Type{tOpt}},
			{Name: "None"},
		},
	}
	st.adts["Option"] = optADT
	st.ctors["Some"] = &ctorInfo{ADT: optADT, Variant: optADT.Variants[0]}
	st.ctors["None"] = &ctorInfo{ADT: optADT, Variant: optADT.Variants[1]}

	tOk := &TypeVar{ID: -101, Name: "T"}
	tErr := &TypeVar{ID: -102, Name: "E"}
	resADT := &ADTType{
		Name:     "Result",
		TypeArgs: []Type{tOk, tErr},
		Variants: []VariantDef{
			{Name: "Ok", Tuple: []Type{tOk}},
			{Name: "Err", Tuple: []Type{tErr}},
		},
	}
	st.adts["Result"] = resADT
	st.ctors["Ok"] = &ctorInfo{ADT: resADT, Variant: resADT.Variants[0]}
	st.ctors["Err"] = &ctorInfo{ADT: resADT, Variant: resADT.Variants[1]}
	return st
}

func (s *checkState) freshTVar(name string) *TypeVar {
	s.nextTVar++
	return &TypeVar{ID: s.nextTVar, Name: name}
}

func (s *checkState) freshTempName(base string) string {
	s.nextTemp++
	if base == "" {
		base = "t"
	}
	return fmt.Sprintf("__%s_%d", base, s.nextTemp)
}

func (s *checkState) nextVC(span diag.Span, kind VCKind, ctx *PathContext, goal PropExpr, goalText, strategy string, strict bool) VC {
	s.nextVCID++
	assumps := make([]PropExpr, len(ctx.Assumptions))
	copy(assumps, ctx.Assumptions)
	var intVars map[string]bool
	if len(ctx.IntVars) > 0 {
		intVars = make(map[string]bool, len(ctx.IntVars))
		for k, v := range ctx.IntVars {
			intVars[k] = v
		}
	}
	return VC{
		ID:          fmt.Sprintf("vc_%d", s.nextVCID),
		Span:        span,
		Kind:        kind,
		Assumptions: assumps,
		Goal:        goal,
		GoalText:    goalText,
		Strategy:    strategy,
		Strict:      strict,
		IntVars:     intVars,
		Weakened:    ctx.Weakened,
	}
}

func (s *checkState) record(n ast.Node, t Type) Type {
	if n == nil || t == nil {
		return t
	}
	resolved := s.subst.Apply(t)
	_, d := UnwrapQty(resolved)
	s.typeInfo[n] = TypeInfo{Type: resolved, Dim: d}
	return resolved
}

func (s *checkState) emitPromoErr(span diag.Span, perr *PromoError, expected, actual Type) {
	if perr == nil {
		return
	}
	d := diag.Diagnostic{
		Code:     perr.Code,
		Severity: "error",
		Span:     span,
		Message:  perr.Message,
		DimDiff:  perr.DimDiff,
		Hint:     perr.Hint,
	}
	if expected != nil {
		d.Expected = expected.String()
	}
	if actual != nil {
		d.Actual = actual.String()
	}
	s.bag.Add(d)
}

func (s *checkState) dischargeAndRecord(vc VC) {
	s.vcs = append(s.vcs, vc)
	res := DischargeVC(vc)

	switch {
	case res.Discharged:
		s.obs = append(s.obs, res.Obligation)
	case res.Refuted:
		s.obs = append(s.obs, res.Obligation)
		s.bag.Add(diag.Diagnostic{
			Code:           "E_VC_REFUTED",
			Severity:       "error",
			Span:           vc.Span,
			Message:        fmt.Sprintf("verification condition (%s) refuted: %s", vc.Kind, goalLabel(vc)),
			Counterexample: res.Counterexample,
			ProofStatus:    string(kernel.StatusRefuted),
		})
	default:
		// Tier D: honest UNKNOWN.
		if vc.Strict || s.opts.Strict || vc.Kind == VCTheorem || vc.Kind == VCProve {
			s.obs = append(s.obs, res.Obligation)
			s.bag.Add(diag.Diagnostic{
				Code:        "E_VC_UNPROVED",
				Severity:    "error",
				Span:        vc.Span,
				Message:     fmt.Sprintf("unable to statically prove %s obligation: %s", vc.Kind, goalLabel(vc)),
				ProofStatus: string(kernel.StatusUnknown),
				Hint:        "add stronger hypotheses/invariants or narrow the strategy",
			})
		} else {
			// Non-strict runtime-guarded contract: warn honestly as CHECKED, never PROVED.
			ob := res.Obligation
			ob.Status = kernel.StatusChecked
			ob.Rule = kernel.RuleRuntimeCheck
			if len(ob.Evidence) == 0 {
				contract := goalLabel(vc)
				if contract == "" {
					contract = ob.ID
				}
				ob.Evidence = kernel.MustMarshalEvidence(kernel.RuntimeCheckEvidence{
					Contract: contract,
					Passed:   true,
				})
			}
			s.obs = append(s.obs, ob)
			s.bag.Add(diag.Diagnostic{
				Code:        "W_VC_RUNTIME_GUARD",
				Severity:    "warning",
				Span:        vc.Span,
				Message:     fmt.Sprintf("runtime guard inserted for unproved %s obligation: %s", vc.Kind, goalLabel(vc)),
				ProofStatus: string(kernel.StatusChecked),
			})
		}
	}
}

// Check runs full type, dimension, immutability, exhaustiveness, and VC checking on g.
func (c *Checker) Check(g *loader.Graph) (*TypedProgram, *diag.Bag) {
	st := newCheckState(c.Opts)
	if g == nil {
		return &TypedProgram{Graph: g, TypeInfo: st.typeInfo, Dims: st.dims, Exports: st.exports}, st.bag
	}
	if g.Entry != "" {
		st.entryDir = filepath.Dir(g.Entry)
	}

	order := g.Order
	if len(order) == 0 && len(g.Modules) > 0 {
		order = sortedMapKeys(g.Modules)
	}

	for _, modPath := range order {
		mod, ok := g.Modules[modPath]
		if !ok || mod == nil || mod.File == nil {
			continue
		}
		st.checkModule(modPath, mod)
	}

	return &TypedProgram{
		Graph:       g,
		Obligations: st.obs,
		TypeInfo:    st.typeInfo,
		Dims:        st.dims,
		VCs:         st.vcs,
		Exports:     st.exports,
	}, st.bag
}

func (s *checkState) registerFnContract(fn *ast.FnDecl) {
	if fn == nil {
		return
	}
	var fc fnContract
	fc.Params = make([]string, len(fn.Params))
	paramSet := make(map[string]bool, len(fn.Params))
	for i, p := range fn.Params {
		fc.Params[i] = p.Name
		paramSet[p.Name] = true
	}
	for _, cl := range fn.Clauses {
		switch cl.Kind {
		case "requires":
			fc.Requires = append(fc.Requires, cl.Expr)
		case "ensures":
			fc.Ensures = append(fc.Ensures, cl.Expr)
		}
	}
	if len(fc.Requires) > 0 || len(fc.Ensures) > 0 {
		s.fnContracts[fn.Name] = &fc
	}
	muts := collectMutatedVarsExcluding(fn.Body, paramSet, nil)
	if len(muts) > 0 {
		s.fnMutates[fn.Name] = muts
	}
}

func (s *checkState) resolveImportExports(modPath string, imp ast.ImportDecl) (map[string]Type, bool) {
	baseDir := filepath.Dir(modPath)
	resolved, ok := loader.ResolveImport(baseDir, s.entryDir, imp)
	if ok {
		if depExp, found := s.moduleMap[resolved]; found {
			return depExp, true
		}
	}
	// Fallback matching for synthetic graphs constructed directly in unit tests.
	cleanImp := strings.TrimPrefix(filepath.ToSlash(imp.Path), "./")
	cleanImpNoExt := strings.TrimSuffix(cleanImp, ".noe")
	for depPath, depExp := range s.moduleMap {
		depSlash := filepath.ToSlash(depPath)
		depNoExt := strings.TrimSuffix(depSlash, ".noe")
		if depPath == imp.Path || depSlash == cleanImp ||
			strings.HasSuffix(depSlash, "/"+cleanImp) ||
			strings.HasSuffix(depNoExt, "/"+cleanImpNoExt) ||
			depNoExt == cleanImpNoExt {
			return depExp, true
		}
	}
	return nil, false
}

func (s *checkState) checkModule(modPath string, mod *loader.Module) {
	file := mod.File
	sc := newScope(nil)
	ctx := NewPathContext()
	exports := make(map[string]Type)

	// Bring imported module bindings into scope.
	for _, imp := range file.Imports {
		depExp, found := s.resolveImportExports(modPath, imp)
		if !found {
			continue
		}
		if len(imp.Names) > 0 {
			for _, name := range imp.Names {
				if t, ok := depExp[name]; ok {
					sc.define(name, t, false, true)
				} else {
					s.bag.Error("E_UNDEFINED", imp.Span, fmt.Sprintf("module %q has no exported symbol %q", imp.Path, name))
				}
			}
		} else if imp.Alias != "" {
			fields := make([]RecordField, 0, len(depExp))
			for _, name := range sortedMapKeys(depExp) {
				fields = append(fields, RecordField{Name: name, Type: depExp[name]})
			}
			sc.define(imp.Alias, &RecordType{Fields: fields, Open: true}, false, true)
		} else {
			for name, t := range depExp {
				sc.define(name, t, false, true)
			}
		}
	}

	// Pass 1: hoist type, dimension, unit, and function signatures for mutual recursion.
	for _, item := range file.Items {
		switch d := item.(type) {
		case *ast.DimDecl:
			s.registerDimDecl(d)
		case *ast.UnitDecl:
			s.registerUnitDecl(d)
		case *ast.TypeDecl:
			s.registerTypeDecl(d)
		}
	}
	for _, item := range file.Items {
		if fn, ok := item.(*ast.FnDecl); ok {
			ft := s.buildFnType(fn)
			sc.define(fn.Name, ft, false, true)
			s.registerFnContract(fn)
			if fn.Pub {
				exports[fn.Name] = ft
			}
		}
	}

	// Pass 2: check all top-level items in order.
	for _, item := range file.Items {
		switch n := item.(type) {
		case *ast.ModuleDecl, *ast.ImportDecl, *ast.DimDecl, *ast.UnitDecl, *ast.TypeDecl:
			// Already registered.
		case *ast.ConstDecl:
			t := s.checkConstDecl(n, sc, ctx)
			if n.Pub {
				exports[n.Name] = t
			}
		case *ast.LetDecl:
			t := s.checkLetDecl(n, sc, ctx)
			if n.Pub {
				exports[n.Name] = t
			}
		case *ast.SymDecl:
			t := s.checkSymDecl(n, sc, ctx)
			if n.Pub {
				for _, name := range n.Names {
					exports[name] = t
				}
			}
		case *ast.FnDecl:
			s.checkFnDecl(n, sc, ctx)
		case *ast.TheoremDecl:
			s.checkTheoremDecl(n, sc, ctx)
		case *ast.TestDecl:
			sub := newScope(sc)
			s.checkBlock(n.Body, sub, ctx.Clone())
		case *ast.BenchDecl:
			sub := newScope(sc)
			s.checkBlock(n.Body, sub, ctx.Clone())
		case ast.Stmt:
			s.checkStmt(n, sc, ctx)
		case ast.Expr:
			s.checkExpr(n, sc, ctx)
		}
	}

	// Export all top-level bindings if no explicit pub items (module convenience for imports).
	if len(exports) == 0 {
		for name, b := range sc.vars {
			exports[name] = s.subst.Apply(b.Type)
		}
	}
	s.exports[modPath] = exports
	s.moduleMap[modPath] = exports
}

// --- Dimensions, Units & Type Declarations ---

func (s *checkState) registerDimDecl(d *ast.DimDecl) {
	if d.Dim == nil {
		s.dims.DeclareBaseDim(d.Name)
		return
	}
	// Self-referential declaration like `dimension Money = Money;` defines a new base dimension.
	if atom, ok := d.Dim.(*ast.DimAtom); ok && atom.Name == d.Name && atom.Exp == nil {
		s.dims.DeclareBaseDim(d.Name)
		return
	}
	v, ok := s.evalDimExpr(d.Dim)
	if !ok {
		s.dims.DeclareBaseDim(d.Name)
		return
	}
	s.dims.DeclareDimAlias(d.Name, v)
}

func (s *checkState) registerUnitDecl(d *ast.UnitDecl) {
	if d.Def == nil {
		return
	}
	v, ok := s.evalUnitExpr(d.Def, d.Span)
	if !ok {
		return
	}
	s.dims.DeclareUnit(d.Name, v)
}

func (s *checkState) evalDimExpr(expr ast.DimExpr) (dim.Vec, bool) {
	if expr == nil {
		return dim.Dimensionless(), true
	}
	switch d := expr.(type) {
	case *ast.DimAtom:
		var base dim.Vec
		if d.Name == "1" {
			base = dim.Dimensionless()
		} else {
			v, ok := s.dims.LookupDimName(d.Name)
			if !ok {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_DIM_UNKNOWN_UNIT",
					Severity: "error",
					Span:     d.Span,
					Message:  fmt.Sprintf("unknown dimension %q", d.Name),
				})
				return dim.Dimensionless(), false
			}
			base = v
		}
		if d.Exp != nil {
			r, ok := signedRatToBig(d.Exp)
			if !ok {
				s.bag.Error("E_DIM_NONCONST_EXP", d.Exp.Span, "invalid rational exponent in dimension expression")
				return dim.Dimensionless(), false
			}
			base = DimScale(base, r)
		}
		return base, true
	case *ast.DimBinary:
		l, ok1 := s.evalDimExpr(d.Left)
		r, ok2 := s.evalDimExpr(d.Right)
		if !ok1 || !ok2 {
			return dim.Dimensionless(), false
		}
		if d.Op == "*" {
			return DimAdd(l, r), true
		}
		return DimSub(l, r), true
	default:
		return dim.Dimensionless(), false
	}
}

func (s *checkState) evalUnitExpr(expr ast.UnitExpr, span diag.Span) (dim.Vec, bool) {
	if expr == nil {
		return dim.Dimensionless(), true
	}
	switch u := expr.(type) {
	case *ast.UnitAtom:
		if u.IsNum || u.Name == "1" {
			return dim.Dimensionless(), true
		}
		base, ok := s.dims.LookupUnit(u.Name)
		if !ok {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_UNKNOWN_UNIT",
				Severity: "error",
				Span:     u.Span,
				Message:  fmt.Sprintf("unknown unit %q", u.Name),
				Hint:     "declare custom units with `unit Name = ...`",
			})
			return dim.Dimensionless(), false
		}
		if u.Exp != nil {
			r, ok := signedRatToBig(u.Exp)
			if !ok {
				s.bag.Error("E_DIM_NONCONST_EXP", u.Exp.Span, "invalid rational exponent in unit expression")
				return dim.Dimensionless(), false
			}
			base = DimScale(base, r)
		}
		return base, true
	case *ast.UnitBinary:
		l, ok1 := s.evalUnitExpr(u.Left, span)
		r, ok2 := s.evalUnitExpr(u.Right, span)
		if !ok1 || !ok2 {
			return dim.Dimensionless(), false
		}
		if u.Op == "*" {
			return DimAdd(l, r), true
		}
		return DimSub(l, r), true
	default:
		return dim.Dimensionless(), false
	}
}

func signedRatToBig(sr *ast.SignedRat) (*big.Rat, bool) {
	if sr == nil {
		return big.NewRat(1, 1), true
	}
	num, ok := new(big.Int).SetString(strings.ReplaceAll(sr.Num, "_", ""), 10)
	if !ok {
		return nil, false
	}
	if sr.Neg {
		num.Neg(num)
	}
	den := big.NewInt(1)
	if sr.Den != "" {
		den, ok = new(big.Int).SetString(strings.ReplaceAll(sr.Den, "_", ""), 10)
		if !ok || den.Sign() == 0 {
			return nil, false
		}
	}
	return new(big.Rat).SetFrac(num, den), true
}

func (s *checkState) registerTypeDecl(d *ast.TypeDecl) {
	if len(d.Variants) > 0 {
		targs := make([]Type, len(d.TypeParams))
		tparamMap := make(map[string]Type, len(d.TypeParams))
		for i, tp := range d.TypeParams {
			tv := s.freshTVar(tp.Name)
			targs[i] = tv
			tparamMap[tp.Name] = tv
		}
		adt := &ADTType{Name: d.Name, TypeArgs: targs}
		s.adts[d.Name] = adt
		s.typeDefs[d.Name] = adt

		variants := make([]VariantDef, len(d.Variants))
		for i, v := range d.Variants {
			vd := VariantDef{Name: v.Name}
			if v.IsTuple {
				vd.Tuple = make([]Type, len(v.TupleTypes))
				for j, te := range v.TupleTypes {
					vd.Tuple[j] = s.resolveTypeExprWithParams(te, tparamMap)
				}
			} else if v.IsRecord {
				vd.Fields = make([]RecordField, len(v.Fields))
				for j, f := range v.Fields {
					vd.Fields[j] = RecordField{Name: f.Name, Type: s.resolveTypeExprWithParams(f.Type, tparamMap)}
				}
			}
			variants[i] = vd
			s.ctors[v.Name] = &ctorInfo{ADT: adt, Variant: vd}
		}
		adt.Variants = variants
		return
	}
	if d.Alias != nil {
		s.typeDefs[d.Name] = s.resolveTypeExpr(d.Alias)
	}
}

func (s *checkState) resolveTypeExpr(te ast.TypeExpr) Type {
	return s.resolveTypeExprWithParams(te, nil)
}

func (s *checkState) resolveTypeExprWithParams(te ast.TypeExpr, params map[string]Type) Type {
	if te == nil {
		return s.freshTVar("")
	}
	switch t := te.(type) {
	case *ast.NamedType:
		if params != nil {
			if pt, ok := params[t.Name]; ok {
				return pt
			}
		}
		switch t.Name {
		case "Never":
			return TyNever
		case "Unit":
			return TyUnit
		case "Bool":
			return TyBool
		case "TriBool":
			return TyTriBool
		case "Int":
			return TyInt
		case "Rat":
			return TyRat
		case "Float":
			return TyFloat
		case "Interval":
			return TyInterval
		case "Sym":
			return TySym
		case "String":
			return TyString
		case "ProofStatus":
			return TyProofStatus
		case "Cert":
			return TyCert
		case "Var":
			return TyTapeVar
		case "Complex":
			if len(t.Args) == 0 {
				return TyComplex
			}
			if len(t.Args) == 1 {
				return &ComplexType{Elem: s.resolveTypeArg(t.Args[0], params)}
			}
			s.bag.Error("E_ARITY", t.Span, "Complex expects 0 or 1 type argument: Complex or Complex[T]")
			return TyComplex
		case "Tensor":
			if len(t.Args) == 0 {
				return TyTensor
			}
			return &TensorType{Elem: s.resolveTypeArg(t.Args[0], params)}
		case "Qty":
			if len(t.Args) == 1 {
				d := s.resolveDimArg(t.Args[0])
				return MakeQty(s.freshTVar("T"), d)
			}
			if len(t.Args) == 2 {
				elem := s.resolveTypeArg(t.Args[0], params)
				d := s.resolveDimArg(t.Args[1])
				return MakeQty(elem, d)
			}
			s.bag.Error("E_ARITY", t.Span, "Qty expects 1 or 2 arguments: Qty[D] or Qty[T, D]")
			return s.freshTVar("")
		case "Dual":
			if len(t.Args) == 1 {
				return &DualType{Elem: s.resolveTypeArg(t.Args[0], params)}
			}
			if len(t.Args) == 2 {
				return &DualType{Elem: s.resolveTypeArg(t.Args[0], params), Dim: s.resolveDimArg(t.Args[1])}
			}
			if len(t.Args) == 3 {
				return &DualType{Elem: s.resolveTypeArg(t.Args[0], params), Dim: s.resolveDimArg(t.Args[1]), Seed: s.resolveDimArg(t.Args[2])}
			}
			s.bag.Error("E_ARITY", t.Span, "Dual expects 1 to 3 arguments")
			return s.freshTVar("")
		case "List":
			if len(t.Args) == 1 {
				return &ListType{Elem: s.resolveTypeArg(t.Args[0], params)}
			}
			s.bag.Error("E_ARITY", t.Span, "List expects 1 type argument")
			return &ListType{Elem: s.freshTVar("")}
		case "Vec":
			if len(t.Args) >= 1 {
				return &VecType{Elem: s.resolveTypeArg(t.Args[0], params), Len: -1}
			}
			return &VecType{Elem: s.freshTVar(""), Len: -1}
		case "Mat":
			if len(t.Args) >= 1 {
				return &MatType{Elem: s.resolveTypeArg(t.Args[0], params), Rows: -1, Cols: -1}
			}
			return &MatType{Elem: s.freshTVar(""), Rows: -1, Cols: -1}
		case "Map":
			if len(t.Args) == 2 {
				k := s.resolveTypeArg(t.Args[0], params)
				v := s.resolveTypeArg(t.Args[1], params)
				if !IsValidMapKey(k) {
					s.bag.Error("E_TYPE_MISMATCH", t.Span, fmt.Sprintf("invalid Map key type %s (Float, Interval, Sym, and Fn are excluded)", k))
				}
				return &MapType{Key: k, Val: v}
			}
			s.bag.Error("E_ARITY", t.Span, "Map expects 2 type arguments: Map[K, V]")
			return &MapType{Key: s.freshTVar("K"), Val: s.freshTVar("V")}
		case "Option":
			if len(t.Args) == 1 {
				return &OptionType{Elem: s.resolveTypeArg(t.Args[0], params)}
			}
			return &OptionType{Elem: s.freshTVar("T")}
		case "Result":
			if len(t.Args) == 2 {
				return &ResultType{Ok: s.resolveTypeArg(t.Args[0], params), Err: s.resolveTypeArg(t.Args[1], params)}
			}
			return &ResultType{Ok: s.freshTVar("T"), Err: s.freshTVar("E")}
		default:
			if def, ok := s.typeDefs[t.Name]; ok {
				if adt, isADT := def.(*ADTType); isADT && len(t.Args) > 0 {
					args := make([]Type, len(t.Args))
					for i, a := range t.Args {
						args[i] = s.resolveTypeArg(a, params)
					}
					return &ADTType{Name: adt.Name, TypeArgs: args, Variants: adt.Variants}
				}
				return def
			}
			s.bag.Error("E_UNDEFINED", t.Span, fmt.Sprintf("unknown type %q", t.Name))
			return s.freshTVar("")
		}
	case *ast.TupleType:
		if len(t.Elems) == 0 {
			return TyUnit
		}
		elems := make([]Type, len(t.Elems))
		for i, e := range t.Elems {
			elems[i] = s.resolveTypeExprWithParams(e, params)
		}
		return &TupleType{Elems: elems}
	case *ast.ListType:
		return &ListType{Elem: s.resolveTypeExprWithParams(t.Elem, params)}
	case *ast.FnType:
		ps := make([]Type, len(t.Params))
		for i, p := range t.Params {
			ps[i] = s.resolveTypeExprWithParams(p, params)
		}
		return &FnType{Params: ps, Ret: s.resolveTypeExprWithParams(t.Return, params)}
	case *ast.RecordType:
		fields := make([]RecordField, len(t.Fields))
		for i, f := range t.Fields {
			fields[i] = RecordField{Name: f.Name, Type: s.resolveTypeExprWithParams(f.Type, params)}
		}
		return &RecordType{Fields: fields}
	case *ast.RefineType:
		base := s.resolveTypeExprWithParams(t.Base, params)
		return &RefinedType{
			Binder:  t.Var,
			Base:    base,
			Pred:    t.Pred,
			PredStr: ast.PrintNode(t.Pred),
		}
	default:
		return s.freshTVar("")
	}
}

func (s *checkState) resolveTypeArg(a ast.TypeArg, params map[string]Type) Type {
	if te, ok := a.(ast.TypeExpr); ok {
		return s.resolveTypeExprWithParams(te, params)
	}
	return s.freshTVar("")
}

func (s *checkState) resolveDimArg(a ast.TypeArg) dim.Vec {
	switch d := a.(type) {
	case ast.DimExpr:
		v, ok := s.evalDimExpr(d)
		if ok {
			return v
		}
		return dim.Dimensionless()
	case *ast.NamedType:
		if v, ok := s.dims.LookupDimName(d.Name); ok {
			return v
		}
		s.bag.Add(diag.Diagnostic{
			Code:     "E_DIM_UNKNOWN_UNIT",
			Severity: "error",
			Span:     d.Span,
			Message:  fmt.Sprintf("unknown dimension or unit %q", d.Name),
		})
		return dim.Dimensionless()
	default:
		return dim.Dimensionless()
	}
}

// --- Declarations & Statements ---

func (s *checkState) isIntType(t Type) bool {
	if t == nil {
		return false
	}
	elem, _ := UnwrapQty(s.subst.Apply(t))
	p, ok := elem.(*PrimType)
	return ok && p.Kind == KindInt
}

func (s *checkState) mutCaptureFromValue(val ast.Expr) string {
	if val == nil {
		return ""
	}
	if capName, ok := s.nodeCapturesMut[val]; ok && capName != "" {
		return capName
	}
	switch e := val.(type) {
	case *ast.IdentExpr:
		if capName, ok := s.fnCapturesMut[e.Name]; ok && capName != "" {
			return capName
		}
		if muts, ok := s.fnMutates[e.Name]; ok && len(muts) > 0 {
			for mv := range muts {
				return mv
			}
		}
	case *ast.CallExpr:
		if id, ok := e.Callee.(*ast.IdentExpr); ok {
			if capName, ok := s.fnReturnsMutClosure[id.Name]; ok && capName != "" {
				return capName
			}
			if _, isCtor := s.ctors[id.Name]; isCtor {
				for _, arg := range e.Args {
					if c := s.mutCaptureFromValue(arg); c != "" {
						return c
					}
				}
			}
			if id.Name == "push" || id.Name == "concat" || id.Name == "append" || id.Name == "insert" || id.Name == "set" {
				for _, arg := range e.Args {
					if c := s.mutCaptureFromValue(arg); c != "" {
						return c
					}
				}
			}
		}
	case *ast.IndexExpr:
		return s.mutCaptureFromValue(e.Target)
	case *ast.FieldExpr:
		return s.mutCaptureFromValue(e.Target)
	case *ast.ListExpr:
		for _, el := range e.Elems {
			if c := s.mutCaptureFromValue(el); c != "" {
				return c
			}
		}
	case *ast.TupleExpr:
		for _, el := range e.Elems {
			if c := s.mutCaptureFromValue(el); c != "" {
				return c
			}
		}
	case *ast.MapExpr:
		for _, ent := range e.Entries {
			if c := s.mutCaptureFromValue(ent.Value); c != "" {
				return c
			}
		}
	case *ast.RecordExpr:
		for _, f := range e.Fields {
			if f.Value != nil {
				if c := s.mutCaptureFromValue(f.Value); c != "" {
					return c
				}
			} else if c, ok := s.fnCapturesMut[f.Name]; ok && c != "" {
				return c
			}
		}
	case *ast.Block:
		if c := s.findReturnedMutCapture(e); c != "" {
			return c
		}
	case *ast.IfExpr:
		if c := s.findReturnedMutCapture(e.Then); c != "" {
			return c
		}
		if c := s.mutCaptureFromValue(e.Else); c != "" {
			return c
		}
	case *ast.MatchExpr:
		for _, arm := range e.Arms {
			if c := s.mutCaptureFromValue(arm.Body); c != "" {
				return c
			}
		}
	}
	return ""
}

func (s *checkState) findReturnedMutCapture(blk *ast.Block) string {
	if blk == nil {
		return ""
	}
	for _, st := range blk.Stmts {
		switch x := st.(type) {
		case *ast.ReturnStmt:
			if c := s.mutCaptureFromValue(x.Value); c != "" {
				return c
			}
		case *ast.ExprStmt:
			if ie, ok := x.Expr.(*ast.IfExpr); ok {
				if c := s.findReturnedMutCapture(ie.Then); c != "" {
					return c
				}
				if eb, ok := ie.Else.(*ast.Block); ok {
					if c := s.findReturnedMutCapture(eb); c != "" {
						return c
					}
				} else if ei, ok := ie.Else.(*ast.IfExpr); ok {
					if c := s.mutCaptureFromValue(ei); c != "" {
						return c
					}
				}
			}
		case *ast.WhileStmt:
			if c := s.findReturnedMutCapture(x.Body); c != "" {
				return c
			}
		case *ast.ForStmt:
			if c := s.findReturnedMutCapture(x.Body); c != "" {
				return c
			}
		}
	}
	if blk.Tail != nil {
		return s.mutCaptureFromValue(blk.Tail)
	}
	return ""
}

func (s *checkState) propagateClosureMut(name string, val ast.Expr) {
	if muts, ok := s.nodeMutates[val]; ok && len(muts) > 0 {
		s.fnMutates[name] = muts
	} else if id, ok := val.(*ast.IdentExpr); ok {
		if muts, ok := s.fnMutates[id.Name]; ok && len(muts) > 0 {
			s.fnMutates[name] = muts
		} else {
			delete(s.fnMutates, name)
		}
	} else {
		delete(s.fnMutates, name)
	}
	if capName := s.mutCaptureFromValue(val); capName != "" {
		s.fnCapturesMut[name] = capName
	} else {
		delete(s.fnCapturesMut, name)
	}
}

func (s *checkState) rebindAssumeEquality(ctx *PathContext, name string, val ast.Expr, valType Type) {
	var sideAxioms []PropExpr
	var newIntVars []string
	rhsArith, ok := s.astToArithLower(val, ctx.IntVars, &sideAxioms, &newIntVars)
	oldName := s.freshTempName(name)
	ctx.RenameVar(name, oldName)
	ctx.SetIntVar(name, s.isIntType(valType))
	for _, iv := range newIntVars {
		ctx.SetIntVar(iv, true)
	}
	for _, ax := range sideAxioms {
		if renamedAx, aok := renamePropVarSafe(ax, name, oldName); aok {
			ctx.Assume(renamedAx)
		}
	}
	if ok {
		if renamed, rok := renameArithVarSafe(rhsArith, name, oldName); rok {
			ctx.Assume(&PropCmp{Op: "==", LHS: &ArithVar{Name: name}, RHS: renamed})
			if call, isCall := val.(*ast.CallExpr); isCall {
				if id, isID := call.Callee.(*ast.IdentExpr); isID && id.Name == "len" {
					ctx.Assume(&PropCmp{Op: ">=", LHS: renamed, RHS: &ArithConst{Val: big.NewRat(0, 1)}})
				}
			}
		}
	} else if lst, isList := val.(*ast.ListExpr); isList {
		lenAtom := &ArithCall{Name: "len(" + name + ")", Deps: map[string]bool{name: true}}
		ctx.Assume(&PropCmp{Op: "==", LHS: lenAtom, RHS: &ArithConst{Val: big.NewRat(int64(len(lst.Elems)), 1)}})
	} else if q, isQty := val.(*ast.QtyLit); isQty {
		if r, rok := evalConstArithRat(q.Value); rok {
			zero := &ArithConst{Val: big.NewRat(0, 1)}
			switch r.Sign() {
			case 0:
				ctx.Assume(&PropCmp{Op: "==", LHS: &ArithVar{Name: name}, RHS: zero})
			case 1:
				ctx.Assume(&PropCmp{Op: ">", LHS: &ArithVar{Name: name}, RHS: zero})
			case -1:
				ctx.Assume(&PropCmp{Op: "<", LHS: &ArithVar{Name: name}, RHS: zero})
			}
		}
	}
	// If valType is refined, assume its predicate holds for the newly bound name.
	if ref, isRef := s.subst.Apply(valType).(*RefinedType); isRef && ref.Pred != nil {
		if pe, isExpr := ref.Pred.(ast.Expr); isExpr {
			ctx.Assume(substPropVar(astToProp(pe), ref.Binder, &ArithVar{Name: name}))
		}
	}
}

// isIntArithExpr checks whether an ArithExpr is guaranteed integer-valued under intVars.
func isIntArithExpr(a ArithExpr, intVars map[string]bool) bool {
	if a == nil {
		return false
	}
	switch t := a.(type) {
	case *ArithConst:
		return t.Val != nil && t.Val.IsInt()
	case *ArithVar:
		return intVars[t.Name]
	case *ArithCall:
		return (strings.HasPrefix(t.Name, "len(") && strings.HasSuffix(t.Name, ")")) || intVars[t.Name]
	case *ArithNeg:
		return isIntArithExpr(t.X, intVars)
	case *ArithBin:
		switch t.Op {
		case "+", "-", "*":
			return isIntArithExpr(t.LHS, intVars) && isIntArithExpr(t.RHS, intVars)
		}
	}
	return false
}

// astToArithLower lowers an AST expression to ArithExpr while converting idiv(a, d)
// (for positive integer constant d > 0) into a fresh Int variable q with exact
// floor-division axioms: d*q <= a && a < d*(q+1) (tightened to a <= d*q + (d-1) for
// Int expressions), plus the sound integer corollary (a >= 1 => q <= a - 1) for d >= 2.
// Also records len(x) >= 0 axioms for any len(...) call encountered.
func (s *checkState) astToArithLower(e ast.Expr, intVars map[string]bool, axioms *[]PropExpr, newIntVars *[]string) (ArithExpr, bool) {
	if e == nil {
		return nil, false
	}
	switch t := e.(type) {
	case *ast.UnaryExpr:
		if t.Op == "-" {
			x, ok := s.astToArithLower(t.Operand, intVars, axioms, newIntVars)
			if !ok {
				return nil, false
			}
			return &ArithNeg{X: x}, true
		}
	case *ast.BinaryExpr:
		switch t.Op {
		case "+", "-", "*", "/", "^":
			l, ok1 := s.astToArithLower(t.Left, intVars, axioms, newIntVars)
			r, ok2 := s.astToArithLower(t.Right, intVars, axioms, newIntVars)
			if ok1 && ok2 {
				return &ArithBin{Op: t.Op, LHS: l, RHS: r}, true
			}
		}
	case *ast.TupleExpr:
		if len(t.Elems) == 1 {
			return s.astToArithLower(t.Elems[0], intVars, axioms, newIntVars)
		}
	case *ast.CallExpr:
		if id, ok := t.Callee.(*ast.IdentExpr); ok {
			if id.Name == "idiv" && len(t.Args) == 2 {
				if dRat, dok := evalConstArithRat(t.Args[1]); dok && dRat.IsInt() && dRat.Sign() > 0 {
					aExpr, aok := s.astToArithLower(t.Args[0], intVars, axioms, newIntVars)
					if aok {
						qName := s.freshTempName("idiv")
						qVar := &ArithVar{Name: qName}
						dConst := &ArithConst{Val: new(big.Rat).Set(dRat)}
						dq := &ArithBin{Op: "*", LHS: dConst, RHS: qVar}
						// d * q <= a
						*axioms = append(*axioms, &PropCmp{Op: "<=", LHS: dq, RHS: aExpr})
						if isIntArithExpr(aExpr, intVars) {
							// Exact integer floor-division upper bound: a <= d*q + (d - 1)
							dm1 := new(big.Rat).Sub(dRat, big.NewRat(1, 1))
							*axioms = append(*axioms, &PropCmp{
								Op:  "<=",
								LHS: aExpr,
								RHS: &ArithBin{Op: "+", LHS: dq, RHS: &ArithConst{Val: dm1}},
							})
							// Sound integer corollary for d >= 2: a >= 1 => q <= a - 1
							// (Proof: if q >= a >= 1 then d*q >= 2*a > a, contradicting d*q <= a.)
							if dRat.Cmp(big.NewRat(2, 1)) >= 0 {
								*axioms = append(*axioms, &PropImplies{
									A: &PropCmp{Op: ">=", LHS: aExpr, RHS: &ArithConst{Val: big.NewRat(1, 1)}},
									B: &PropCmp{Op: "<=", LHS: qVar, RHS: &ArithBin{Op: "-", LHS: aExpr, RHS: &ArithConst{Val: big.NewRat(1, 1)}}},
								})
							}
						} else {
							// General strict upper bound: a < d * (q + 1)
							qp1 := &ArithBin{Op: "+", LHS: qVar, RHS: &ArithConst{Val: big.NewRat(1, 1)}}
							*axioms = append(*axioms, &PropCmp{Op: "<", LHS: aExpr, RHS: &ArithBin{Op: "*", LHS: dConst, RHS: qp1}})
						}
						*newIntVars = append(*newIntVars, qName)
						return qVar, true
					}
				}
			}
			if id.Name == "len" && len(t.Args) == 1 {
				deps := make(map[string]bool)
				collectExprVars(t, deps)
				lenAtom := &ArithCall{Name: ast.PrintNode(t), Deps: deps}
				*axioms = append(*axioms, &PropCmp{Op: ">=", LHS: lenAtom, RHS: &ArithConst{Val: big.NewRat(0, 1)}})
				return lenAtom, true
			}
		}
	}
	return astToArith(e)
}

func (s *checkState) checkConstDecl(d *ast.ConstDecl, sc *scope, ctx *PathContext) Type {
	valType := s.checkExpr(d.Value, sc, ctx)
	var finalType Type = valType
	if d.Type != nil {
		ann := s.resolveTypeExpr(d.Type)
		s.checkAssignableAndEmitVCs(d.Span, VCRefinement, ctx, ann, valType, d.Value)
		finalType = ann
	}
	sc.define(d.Name, finalType, false, true)
	s.record(d, finalType)
	s.propagateClosureMut(d.Name, d.Value)
	s.rebindAssumeEquality(ctx, d.Name, d.Value, finalType)
	return finalType
}

func (s *checkState) checkLetDecl(d *ast.LetDecl, sc *scope, ctx *PathContext) Type {
	valType := s.checkExpr(d.Value, sc, ctx)
	var finalType Type = valType
	if d.Type != nil {
		ann := s.resolveTypeExpr(d.Type)
		s.checkAssignableAndEmitVCs(d.Span, VCRefinement, ctx, ann, valType, d.Value)
		finalType = ann
	}
	sc.define(d.Name, finalType, d.Mutable, false)
	s.record(d, finalType)
	s.propagateClosureMut(d.Name, d.Value)
	s.rebindAssumeEquality(ctx, d.Name, d.Value, finalType)
	return finalType
}

func (s *checkState) checkSymDecl(d *ast.SymDecl, sc *scope, ctx *PathContext) Type {
	var symType Type = TySym
	if d.Type != nil {
		ann := s.resolveTypeExpr(d.Type)
		_, dimVec := UnwrapQty(ann)
		for _, name := range d.Names {
			s.dims.SymDims[name] = DimClone(dimVec)
		}
		if !DimIsDimensionless(dimVec) {
			symType = MakeQty(TySym, dimVec)
		}
	}
	shadowed := make(map[string]bool, len(d.Names))
	for _, name := range d.Names {
		sc.define(name, symType, false, false)
		shadowed[name] = true
		if ctx != nil {
			ctx.SetIntVar(name, false)
		}
	}
	if ctx != nil {
		ctx.Havoc(shadowed)
	}
	s.record(d, symType)
	return symType
}

func (s *checkState) buildFnType(fn *ast.FnDecl) *FnType {
	tparams := make([]string, len(fn.TypeParams))
	tparamMap := make(map[string]Type, len(fn.TypeParams))
	for i, tp := range fn.TypeParams {
		tparams[i] = tp.Name
		tparamMap[tp.Name] = s.freshTVar(tp.Name)
	}
	params := make([]Type, len(fn.Params))
	for i, p := range fn.Params {
		if p.Type != nil {
			params[i] = s.resolveTypeExprWithParams(p.Type, tparamMap)
		} else {
			params[i] = s.freshTVar(p.Name)
		}
	}
	var ret Type
	if fn.ReturnType != nil {
		ret = s.resolveTypeExprWithParams(fn.ReturnType, tparamMap)
	} else {
		ret = s.freshTVar("ret")
	}
	return &FnType{TypeParams: tparams, Params: params, Ret: ret}
}

func (s *checkState) checkFnDecl(fn *ast.FnDecl, outer *scope, outerCtx *PathContext) {
	b, ok := outer.lookup(fn.Name)
	var ft *FnType
	if ok {
		ft, _ = b.Type.(*FnType)
	}
	if ft == nil {
		ft = s.buildFnType(fn)
		outer.define(fn.Name, ft, false, true)
	}
	s.registerFnContract(fn)

	sub := newScope(outer)
	ctx := outerCtx.Clone()

	// Shadow outer assumptions for parameter names and any vars mutated in the body.
	shadowed := make(map[string]bool, len(fn.Params))
	for _, p := range fn.Params {
		shadowed[p.Name] = true
	}
	for mv := range collectMutatedVarsExcluding(fn.Body, shadowed, s.fnMutates) {
		shadowed[mv] = true
	}
	ctx.Havoc(shadowed)

	for i, p := range fn.Params {
		pt := ft.Params[i]
		sub.define(p.Name, pt, false, false)
		ctx.SetIntVar(p.Name, s.isIntType(pt))
		if ref, ok := pt.(*RefinedType); ok && ref.Pred != nil {
			if pe, ok := ref.Pred.(ast.Expr); ok {
				ctx.Assume(substPropVar(astToProp(pe), ref.Binder, &ArithVar{Name: p.Name}))
			}
		}
	}

	var ensuresClauses []ast.Clause
	var ensuresExprs []ast.Expr
	for _, cl := range fn.Clauses {
		if cl.Kind == "ensures" {
			ensuresClauses = append(ensuresClauses, cl)
			ensuresExprs = append(ensuresExprs, cl.Expr)
			continue
		}
		ct := s.checkExpr(cl.Expr, sub, ctx)
		switch cl.Kind {
		case "requires":
			if !IsBool(ct) && !isTVar(ct) {
				if IsTriBool(ct) {
					s.bag.Error("E_INTERVAL_COERCE", cl.Span, "requires clause cannot silently coerce TriBool to Bool")
				} else {
					s.bag.Error("E_TYPE_MISMATCH", cl.Span, fmt.Sprintf("requires clause must be Bool, got %s", ct))
				}
			}
			ctx.Assume(astToProp(cl.Expr))
		case "decreases":
			// decreases expression should be numeric (Int).
			if !IsNumeric(ct) && !isTVar(ct) {
				s.bag.Error("E_TYPE_MISMATCH", cl.Span, fmt.Sprintf("decreases measure must be numeric, got %s", ct))
			}
		}
	}

	prevRet := s.curRet
	prevEns := s.curEnsures
	s.curRet = ft.Ret
	s.curEnsures = ensuresExprs
	bodyCtx := ctx.Clone()
	bodyType := s.checkBlockInCtx(fn.Body, sub, bodyCtx, false)
	s.curRet = prevRet
	s.curEnsures = prevEns

	hasTail := fn.Body != nil && fn.Body.Tail != nil
	alwaysRet := blockAlwaysReturns(fn.Body)
	if fn.ReturnType != nil && !IsNever(bodyType) {
		if hasTail {
			s.checkAssignableAndEmitVCs(fn.Body.Tail.GetSpan(), VCRefinement, bodyCtx, ft.Ret, bodyType, fn.Body.Tail)
		} else if !alwaysRet {
			// Non-Unit function with no tail expression and a fallthrough path.
			s.checkAssignableAndEmitVCs(fn.Body.Span, VCRefinement, bodyCtx, ft.Ret, TyUnit, nil)
		}
	}

	// Verify ensures clauses with `result` bound in scope.
	if len(ensuresClauses) > 0 {
		ensScope := newScope(sub)
		ensScope.define("result", ft.Ret, false, false)
		ensCtx := bodyCtx.Clone()
		ensCtx.Havoc(map[string]bool{"result": true})
		ensCtx.SetIntVar("result", s.isIntType(ft.Ret))
		if hasTail {
			s.rebindAssumeEquality(ensCtx, "result", fn.Body.Tail, ft.Ret)
		}
		for _, cl := range ensuresClauses {
			s.checkExpr(cl.Expr, ensScope, ensCtx)
			if hasTail || !alwaysRet {
				goal := astToProp(cl.Expr)
				vc := s.nextVC(cl.Span, VCEnsures, ensCtx, goal, ast.PrintNode(cl.Expr), "auto", s.opts.Strict)
				s.dischargeAndRecord(vc)
			}
		}
	}
	paramSet := make(map[string]bool, len(fn.Params))
	for _, p := range fn.Params {
		paramSet[p.Name] = true
	}
	if capName := findCapturedMutVarBlock(fn.Body, paramSet, outer, s.fnMutates, s.fnCapturesMut); capName != "" {
		s.fnCapturesMut[fn.Name] = capName
	} else {
		delete(s.fnCapturesMut, fn.Name)
	}
	if retCap := s.findReturnedMutCapture(fn.Body); retCap != "" {
		s.fnReturnsMutClosure[fn.Name] = retCap
	} else {
		delete(s.fnReturnsMutClosure, fn.Name)
	}
	s.record(fn, ft)
}

func (s *checkState) checkTheoremDecl(th *ast.TheoremDecl, outer *scope, outerCtx *PathContext) {
	sub := newScope(outer)
	ctx := outerCtx.Clone()

	// Shadow outer assumptions for all theorem parameter names.
	shadowed := make(map[string]bool, len(th.Params))
	for _, p := range th.Params {
		shadowed[p.Name] = true
	}
	ctx.Havoc(shadowed)

	for _, p := range th.Params {
		var pt Type = TyInt
		if p.Type != nil {
			pt = s.resolveTypeExpr(p.Type)
		}
		sub.define(p.Name, pt, false, false)
		ctx.SetIntVar(p.Name, s.isIntType(pt))
		if ref, ok := pt.(*RefinedType); ok && ref.Pred != nil {
			if pe, ok := ref.Pred.(ast.Expr); ok {
				ctx.Assume(substPropVar(astToProp(pe), ref.Binder, &ArithVar{Name: p.Name}))
			}
		}
	}
	if th.Requires != nil {
		rt := s.checkExpr(th.Requires, sub, ctx)
		if IsTriBool(rt) {
			s.bag.Error("E_INTERVAL_COERCE", th.Requires.GetSpan(), "theorem requires clause cannot silently coerce TriBool to Bool")
		}
		ctx.Assume(astToProp(th.Requires))
	}
	bt := s.checkExpr(th.Body, sub, ctx)
	if IsTriBool(bt) {
		s.bag.Error("E_INTERVAL_COERCE", th.Body.GetSpan(), "theorem body cannot silently coerce TriBool to Bool")
		return
	}
	goal := astToProp(th.Body)
	goalText := fmt.Sprintf("theorem %s: %s", th.Name, ast.PrintNode(th.Body))
	vc := s.nextVC(th.Span, VCTheorem, ctx, goal, goalText, th.Strategy, true)
	s.dischargeAndRecord(vc)
}

func (s *checkState) checkBlock(b *ast.Block, sc *scope, ctx *PathContext) Type {
	return s.checkBlockInCtx(b, sc, ctx, true)
}

func (s *checkState) checkBlockInCtx(b *ast.Block, sc *scope, ctx *PathContext, havocCaller bool) Type {
	if b == nil {
		return TyUnit
	}
	sub := newScope(sc)
	localCtx := ctx.Clone()
	for _, stmt := range b.Stmts {
		s.checkStmt(stmt, sub, localCtx)
	}
	var ret Type = TyUnit
	if b.Tail != nil {
		ret = s.checkExpr(b.Tail, sub, localCtx)
	}
	if havocCaller {
		muts := collectMutatedVarsExcluding(b, nil, s.fnMutates)
		ctx.HavocAbstract(muts)
	} else {
		// Copy updated assumptions/intvars/weakened back to caller context (used by fn body & loop body).
		ctx.Assumptions = localCtx.Assumptions
		ctx.IntVars = localCtx.IntVars
		ctx.Weakened = localCtx.Weakened
	}
	return s.record(b, ret)
}

func blockAlwaysReturns(b *ast.Block) bool {
	if b == nil {
		return false
	}
	for _, st := range b.Stmts {
		if stmtAlwaysReturns(st) {
			return true
		}
	}
	if b.Tail != nil {
		return exprAlwaysReturns(b.Tail)
	}
	return false
}

func stmtAlwaysReturns(st ast.Stmt) bool {
	switch s := st.(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.ExprStmt:
		return exprAlwaysReturns(s.Expr)
	}
	return false
}

func exprAlwaysReturns(e ast.Expr) bool {
	switch ex := e.(type) {
	case *ast.Block:
		return blockAlwaysReturns(ex)
	case *ast.IfExpr:
		if ex.Else == nil {
			return false
		}
		return blockAlwaysReturns(ex.Then) && exprAlwaysReturns(ex.Else)
	}
	return false
}

func (s *checkState) checkStmt(stmt ast.Stmt, sc *scope, ctx *PathContext) {
	if stmt == nil {
		return
	}
	switch st := stmt.(type) {
	case *ast.LetDecl:
		s.checkLetDecl(st, sc, ctx)
	case *ast.ConstDecl:
		s.checkConstDecl(st, sc, ctx)
	case *ast.SymDecl:
		s.checkSymDecl(st, sc, ctx)
	case *ast.FnDecl:
		ft := s.buildFnType(st)
		sc.define(st.Name, ft, false, true)
		s.checkFnDecl(st, sc, ctx)
	case *ast.TypeDecl:
		s.registerTypeDecl(st)
	case *ast.DimDecl:
		s.registerDimDecl(st)
	case *ast.UnitDecl:
		s.registerUnitDecl(st)
	case *ast.ReturnStmt:
		if st.Value != nil {
			vt := s.checkExpr(st.Value, sc, ctx)
			if s.curRet != nil {
				s.checkAssignableAndEmitVCs(st.Span, VCRefinement, ctx, s.curRet, vt, st.Value)
			}
		} else if s.curRet != nil {
			s.checkAssignableAndEmitVCs(st.Span, VCRefinement, ctx, s.curRet, TyUnit, nil)
		}
		if len(s.curEnsures) > 0 {
			ensCtx := ctx.Clone()
			ensCtx.Havoc(map[string]bool{"result": true})
			ensCtx.SetIntVar("result", s.isIntType(s.curRet))
			if st.Value != nil {
				s.rebindAssumeEquality(ensCtx, "result", st.Value, s.curRet)
			}
			for _, ensExpr := range s.curEnsures {
				goal := astToProp(ensExpr)
				vc := s.nextVC(st.Span, VCEnsures, ensCtx, goal, ast.PrintNode(ensExpr), "auto", s.opts.Strict)
				s.dischargeAndRecord(vc)
			}
		}
	case *ast.BreakStmt, *ast.ContinueStmt:
		if s.inLoop == 0 {
			s.bag.Error("E_TYPE_MISMATCH", st.GetSpan(), "break/continue outside loop")
		}
	case *ast.WhileStmt:
		s.checkWhileStmt(st, sc, ctx)
	case *ast.ForStmt:
		s.checkForStmt(st, sc, ctx)
	case *ast.AssignStmt:
		s.checkAssignStmt(st, sc, ctx)
	case *ast.ExprStmt:
		s.checkExpr(st.Expr, sc, ctx)
	}
}

func (s *checkState) checkWhileStmt(w *ast.WhileStmt, sc *scope, ctx *PathContext) {
	// Identify all variables mutated inside the loop body (and condition) for sound loop havoc.
	mutated := collectMutatedVarsExcluding(w.Body, nil, s.fnMutates)
	for mv := range collectMutatedVarsExpr(w.Cond, s.fnMutates) {
		mutated[mv] = true
	}

	condType := s.checkExpr(w.Cond, sc, ctx)
	if IsTriBool(condType) {
		s.bag.Error("E_INTERVAL_COERCE", w.Cond.GetSpan(), "while condition cannot silently coerce TriBool to Bool")
	} else if !IsBool(condType) && !isTVar(condType) {
		s.bag.Error("E_TYPE_MISMATCH", w.Cond.GetSpan(), fmt.Sprintf("while condition must be Bool, got %s", condType))
	}

	// Havoc mutated variables before entering the loop body so only invariants,
	// loop guard, and unmodified outer assumptions survive.
	loopCtx := ctx.Clone()
	loopCtx.HavocAbstract(mutated)

	var invariants []ast.Clause
	var decreases []ast.Clause
	for _, cl := range w.Clauses {
		ct := s.checkExpr(cl.Expr, sc, loopCtx)
		switch cl.Kind {
		case "invariant":
			if IsTriBool(ct) {
				s.bag.Error("E_INTERVAL_COERCE", cl.Span, "invariant cannot silently coerce TriBool to Bool")
			}
			// Base case: check invariant entry holds from outer ctx.
			invProp := astToProp(cl.Expr)
			vc := s.nextVC(cl.Span, VCInvariant, ctx, invProp, ast.PrintNode(cl.Expr), "auto", s.opts.Strict)
			s.dischargeAndRecord(vc)
			loopCtx.Assume(invProp)
			invariants = append(invariants, cl)
		case "decreases":
			if !IsNumeric(ct) && !isTVar(ct) {
				s.bag.Error("E_TYPE_MISMATCH", cl.Span, fmt.Sprintf("decreases measure must be numeric, got %s", ct))
			}
			decreases = append(decreases, cl)
		}
	}

	loopCtx.Assume(astToProp(w.Cond))

	// Check decreases non-negativity on loop entry (under invariants && cond) and
	// snapshot entry variant values so post-body checks prove variant' < variant.
	variantOldNames := make([]string, len(decreases))
	variantAriths := make([]ArithExpr, len(decreases))
	for i, cl := range decreases {
		vArith, vok := astToArith(cl.Expr)
		variantAriths[i] = vArith
		if vok {
			nnGoal := &PropCmp{Op: ">=", LHS: vArith, RHS: &ArithConst{Val: big.NewRat(0, 1)}}
			vc := s.nextVC(cl.Span, VCDecreases, loopCtx, nnGoal, "decreases non-neg: "+ast.PrintNode(cl.Expr)+" >= 0", "auto", s.opts.Strict)
			s.dischargeAndRecord(vc)
			oldName := s.freshTempName("variant")
			variantOldNames[i] = oldName
			loopCtx.SetIntVar(oldName, isIntArithExpr(vArith, loopCtx.IntVars))
			loopCtx.Assume(&PropCmp{Op: "==", LHS: &ArithVar{Name: oldName}, RHS: vArith})
		} else {
			vc := s.nextVC(cl.Span, VCDecreases, loopCtx, &PropOpaque{Text: ast.PrintNode(cl.Expr) + " >= 0"}, "decreases non-neg: "+ast.PrintNode(cl.Expr)+" >= 0", "auto", s.opts.Strict)
			s.dischargeAndRecord(vc)
		}
	}

	bodyCtx := loopCtx.Clone()
	s.inLoop++
	livePaths := s.checkLoopBlock(w.Body, sc, bodyCtx)
	s.inLoop--

	// Inductive & termination checks across every non-returning exit path through the loop body.
	for pi, exitCtx := range livePaths {
		branchSuffix := ""
		if len(livePaths) > 1 {
			branchSuffix = fmt.Sprintf(" [path %d/%d]", pi+1, len(livePaths))
		}
		for _, cl := range invariants {
			invProp := astToProp(cl.Expr)
			vc := s.nextVC(cl.Span, VCInvariant, exitCtx, invProp, "inductive"+branchSuffix+": "+ast.PrintNode(cl.Expr), "auto", s.opts.Strict)
			s.dischargeAndRecord(vc)
		}
		for i, cl := range decreases {
			vArith := variantAriths[i]
			oldName := variantOldNames[i]
			if vArith != nil && oldName != "" {
				decGoal := &PropCmp{Op: "<", LHS: vArith, RHS: &ArithVar{Name: oldName}}
				vc := s.nextVC(cl.Span, VCDecreases, exitCtx, decGoal, "decreases step"+branchSuffix+": "+ast.PrintNode(cl.Expr)+" < "+oldName, "auto", s.opts.Strict)
				s.dischargeAndRecord(vc)
				nnAfter := &PropCmp{Op: ">=", LHS: vArith, RHS: &ArithConst{Val: big.NewRat(0, 1)}}
				vcNN := s.nextVC(cl.Span, VCDecreases, exitCtx, nnAfter, "decreases non-neg after"+branchSuffix+": "+ast.PrintNode(cl.Expr)+" >= 0", "auto", s.opts.Strict)
				s.dischargeAndRecord(vcNN)
			}
		}
	}

	// After the loop exits, havoc mutated vars in caller ctx, re-assume invariants and !cond.
	ctx.HavocAbstract(mutated)
	for _, cl := range invariants {
		ctx.Assume(astToProp(cl.Expr))
	}
	if np := negatePropSimple(astToProp(w.Cond)); np != nil {
		ctx.Assume(np)
	}
}

const maxLoopPaths = 16

// checkLoopBlock checks a loop body block path-sensitively, returning the list of
// PathContexts for all non-returning exit paths (capped at maxLoopPaths; falls back
// to conservative havoc when exceeded).
func (s *checkState) checkLoopBlock(b *ast.Block, sc *scope, entryCtx *PathContext) []*PathContext {
	if b == nil {
		return []*PathContext{entryCtx}
	}
	sub := newScope(sc)
	live := []*PathContext{entryCtx.Clone()}
	for _, stmt := range b.Stmts {
		if len(live) == 0 {
			break
		}
		if es, isExpr := stmt.(*ast.ExprStmt); isExpr {
			if ife, isIf := es.Expr.(*ast.IfExpr); isIf && len(live) <= maxLoopPaths {
				var next []*PathContext
				for _, lc := range live {
					next = append(next, s.checkLoopIf(ife, sub, lc)...)
					if len(next) > maxLoopPaths {
						// Too many paths: collapse conservatively.
						merged := lc.Clone()
						merged.HavocAbstract(collectMutatedVarsExcluding(b, nil, s.fnMutates))
						next = []*PathContext{merged}
						break
					}
				}
				live = next
				continue
			}
		}
		if _, isRet := stmt.(*ast.ReturnStmt); isRet {
			for _, lc := range live {
				s.checkStmt(stmt, sub, lc)
			}
			live = nil
			continue
		}
		if _, isBrk := stmt.(*ast.BreakStmt); isBrk {
			for _, lc := range live {
				s.checkStmt(stmt, sub, lc)
			}
			live = nil
			continue
		}
		for _, lc := range live {
			s.checkStmt(stmt, sub, lc)
		}
	}
	if b.Tail != nil && len(live) > 0 {
		if ife, isIf := b.Tail.(*ast.IfExpr); isIf && len(live) <= maxLoopPaths {
			var next []*PathContext
			for _, lc := range live {
				next = append(next, s.checkLoopIf(ife, sub, lc)...)
				if len(next) > maxLoopPaths {
					merged := lc.Clone()
					merged.HavocAbstract(collectMutatedVarsExcluding(b, nil, s.fnMutates))
					next = []*PathContext{merged}
					break
				}
			}
			live = next
		} else {
			for _, lc := range live {
				s.checkExpr(b.Tail, sub, lc)
			}
		}
	}
	return live
}

func (s *checkState) checkLoopIf(e *ast.IfExpr, sc *scope, ctx *PathContext) []*PathContext {
	ct := s.subst.Apply(s.checkExpr(e.Cond, sc, ctx))
	if IsTriBool(ct) {
		s.bag.Add(diag.Diagnostic{
			Code:     "E_INTERVAL_COERCE",
			Severity: "error",
			Span:     e.Cond.GetSpan(),
			Message:  "cannot silently coerce TriBool (interval comparison) to Bool in `if` condition",
			Expected: "Bool",
			Actual:   "TriBool",
			Hint:     "match on TriBool or compare explicit lo(iv)/hi(iv) bounds",
		})
	} else if !IsBool(ct) && !isTVar(ct) {
		s.bag.Error("E_TYPE_MISMATCH", e.Cond.GetSpan(), fmt.Sprintf("if condition must be Bool, got %s", ct))
	}

	condProp := astToProp(e.Cond)
	thenCtx := ctx.Clone()
	thenCtx.Assume(condProp)
	thenLive := s.checkLoopBlock(e.Then, sc, thenCtx)

	if e.Else == nil {
		elseCtx := ctx.Clone()
		if np := negatePropSimple(condProp); np != nil {
			elseCtx.Assume(np)
		}
		return append(thenLive, elseCtx)
	}

	elseCtx := ctx.Clone()
	if np := negatePropSimple(condProp); np != nil {
		elseCtx.Assume(np)
	}
	var elseLive []*PathContext
	switch el := e.Else.(type) {
	case *ast.Block:
		elseLive = s.checkLoopBlock(el, sc, elseCtx)
	case *ast.IfExpr:
		elseLive = s.checkLoopIf(el, sc, elseCtx)
	default:
		s.checkExpr(el, sc, elseCtx)
		elseLive = []*PathContext{elseCtx}
	}
	return append(thenLive, elseLive...)
}

func (s *checkState) checkForStmt(f *ast.ForStmt, sc *scope, ctx *PathContext) {
	iterType := s.checkExpr(f.Iter, sc, ctx)
	var elemType Type = s.freshTVar(f.Var)
	switch it := UnwrapRefined(iterType).(type) {
	case *ListType:
		elemType = it.Elem
	case *VecType:
		elemType = it.Elem
	}
	sub := newScope(sc)
	sub.define(f.Var, elemType, false, false)

	mutated := collectMutatedVarsExcluding(f.Body, nil, s.fnMutates)
	loopCtx := ctx.Clone()
	loopCtx.HavocAbstract(mutated)
	loopCtx.HavocAbstract(map[string]bool{f.Var: true})
	loopCtx.SetIntVar(f.Var, s.isIntType(elemType))
	s.inLoop++
	s.checkBlock(f.Body, sub, loopCtx)
	s.inLoop--
	ctx.HavocAbstract(mutated)
}

func (s *checkState) checkAssignStmt(a *ast.AssignStmt, sc *scope, ctx *PathContext) {
	valType := s.checkExpr(a.Value, sc, ctx)
	switch tgt := a.Target.(type) {
	case *ast.IdentExpr:
		b, ok := sc.lookup(tgt.Name)
		if !ok {
			s.bag.Error("E_UNDEFINED", tgt.Span, fmt.Sprintf("undefined variable %q", tgt.Name))
			return
		}
		if !b.Mutable {
			code := "E_IMMUTABLE"
			msg := fmt.Sprintf("cannot assign to immutable variable %q", tgt.Name)
			if b.IsConst {
				msg = fmt.Sprintf("cannot assign to const %q", tgt.Name)
			}
			s.bag.Add(diag.Diagnostic{
				Code:     code,
				Severity: "error",
				Span:     tgt.Span,
				Message:  msg,
				Hint:     fmt.Sprintf("declare with `let mut %s = ...` if mutation is intended", tgt.Name),
			})
			return
		}
		s.checkAssignableAndEmitVCs(a.Span, VCRefinement, ctx, b.Type, valType, a.Value)
		s.propagateClosureMut(tgt.Name, a.Value)
		// Alpha-rename prior variable assumptions so inductive steps like `i = i - 5`
		// retain `i_old` bounds without leaking stale facts onto the new `i`.
		s.rebindAssumeEquality(ctx, tgt.Name, a.Value, b.Type)
	case *ast.IndexExpr:
		s.checkExpr(tgt.Target, sc, ctx)
		s.checkExpr(tgt.Index, sc, ctx)
		s.bag.Error("E_IMMUTABLE", a.Span, "index assignment is not supported on immutable collections; use set(...) instead")
	case *ast.FieldExpr:
		s.checkExpr(tgt.Target, sc, ctx)
		s.bag.Error("E_IMMUTABLE", a.Span, "field assignment is not supported on immutable records")
	default:
		s.bag.Error("E_TYPE_MISMATCH", a.Target.GetSpan(), "invalid assignment target")
	}
}

// --- Expressions ---

func (s *checkState) checkExpr(expr ast.Expr, sc *scope, ctx *PathContext) Type {
	if expr == nil {
		return TyUnit
	}
	var t Type
	switch e := expr.(type) {
	case *ast.IntLit:
		t = TyInt
	case *ast.DecLit:
		t = TyRat
	case *ast.FloatLit:
		t = TyFloat
	case *ast.QtyLit:
		valType := s.checkExpr(e.Value, sc, ctx)
		d, _ := s.evalUnitExpr(e.Unit, e.Span)
		t = MakeQty(valType, d)
	case *ast.StringLit:
		t = TyString
	case *ast.BoolLit:
		t = TyBool
	case *ast.StatusLit:
		t = TyProofStatus
	case *ast.IdentExpr:
		t = s.checkIdent(e, sc)
	case *ast.UnaryExpr:
		t = s.checkUnary(e, sc, ctx)
	case *ast.BinaryExpr:
		t = s.checkBinary(e, sc, ctx)
	case *ast.UnitConvExpr:
		t = s.checkUnitConv(e, sc, ctx)
	case *ast.CallExpr:
		t = s.checkCall(e, sc, ctx)
	case *ast.IndexExpr:
		t = s.checkIndex(e, sc, ctx)
	case *ast.FieldExpr:
		t = s.checkField(e, sc, ctx)
	case *ast.ListExpr:
		t = s.checkList(e, sc, ctx)
	case *ast.MapExpr:
		t = s.checkMap(e, sc, ctx)
	case *ast.TupleExpr:
		if len(e.Elems) == 0 {
			t = TyUnit
		} else if len(e.Elems) == 1 {
			t = s.checkExpr(e.Elems[0], sc, ctx)
		} else {
			elems := make([]Type, len(e.Elems))
			for i, el := range e.Elems {
				elems[i] = s.checkExpr(el, sc, ctx)
			}
			t = &TupleType{Elems: elems}
		}
	case *ast.RecordExpr:
		t = s.checkRecord(e, sc, ctx)
	case *ast.Block:
		t = s.checkBlock(e, sc, ctx)
	case *ast.IfExpr:
		t = s.checkIf(e, sc, ctx)
	case *ast.MatchExpr:
		t = s.checkMatch(e, sc, ctx)
	case *ast.LambdaExpr:
		t = s.checkLambda(e, sc, ctx)
	case *ast.QuantExpr:
		t = s.checkQuant(e, sc, ctx)
	case *ast.MechExpr:
		t = s.checkMech(e, sc, ctx)
	case *ast.ReasonExpr:
		t = s.checkReason(e, sc, ctx)
	case *ast.SolveExpr:
		t = s.checkSolve(e, sc, ctx)
	case *ast.SimulateExpr:
		t = s.checkSimulate(e, sc, ctx)
	default:
		t = s.freshTVar("")
	}
	return s.record(expr, t)
}

func (s *checkState) checkIdent(e *ast.IdentExpr, sc *scope) Type {
	if b, ok := sc.lookup(e.Name); ok {
		return s.subst.Apply(b.Type)
	}
	if _, ok := BuiltinSigs[e.Name]; ok {
		return s.freshTVar(e.Name)
	}
	if ci, ok := s.ctors[e.Name]; ok {
		if len(ci.Variant.Tuple) == 0 && len(ci.Variant.Fields) == 0 {
			return s.instantiateADT(ci.ADT)
		}
		// Constructor used as value.
		return s.freshTVar(e.Name)
	}
	s.bag.Error("E_UNDEFINED", e.Span, fmt.Sprintf("undefined identifier %q", e.Name))
	return s.freshTVar("")
}

func (s *checkState) instantiateADT(adt *ADTType) *ADTType {
	if len(adt.TypeArgs) == 0 {
		return adt
	}
	args := make([]Type, len(adt.TypeArgs))
	for i := range adt.TypeArgs {
		args[i] = s.freshTVar("")
	}
	return &ADTType{Name: adt.Name, TypeArgs: args, Variants: adt.Variants}
}

func (s *checkState) checkUnary(e *ast.UnaryExpr, sc *scope, ctx *PathContext) Type {
	op := s.checkExpr(e.Operand, sc, ctx)
	switch e.Op {
	case "-":
		if IsSym(op) || IsComplex(op) || IsTensor(op) || IsTapeVar(op) {
			return op
		}
		if IsNumeric(op) || isTVar(op) {
			return op
		}
		s.bag.Error("E_TYPE_MISMATCH", e.Span, fmt.Sprintf("unary '-' expects numeric or Sym operand, got %s", op))
		return op
	case "!":
		if IsTriBool(op) {
			return TyTriBool
		}
		if IsBool(op) || isTVar(op) {
			return TyBool
		}
		s.bag.Error("E_TYPE_MISMATCH", e.Span, fmt.Sprintf("unary '!' expects Bool or TriBool operand, got %s", op))
		return TyBool
	default:
		return op
	}
}

func (s *checkState) checkBinary(e *ast.BinaryExpr, sc *scope, ctx *PathContext) Type {
	lt := s.subst.Apply(s.checkExpr(e.Left, sc, ctx))
	rt := s.subst.Apply(s.checkExpr(e.Right, sc, ctx))

	// If either side is an unresolved type variable, propagate softly (preserving TriBool!).
	if isTVar(lt) || isTVar(rt) {
		switch e.Op {
		case "&&", "||", "=>", "<=>":
			if IsTriBool(lt) || IsTriBool(rt) {
				return TyTriBool
			}
			return TyBool
		case "==", "!=", "<", "<=", ">", ">=", "in":
			return TyBool
		case "..", "..=":
			return &ListType{Elem: TyInt}
		default:
			if !isTVar(lt) {
				return lt
			}
			return rt
		}
	}

	switch e.Op {
	case "&&", "||", "=>", "<=>":
		if !IsBool(lt) && !IsTriBool(lt) {
			s.bag.Error("E_TYPE_MISMATCH", e.Left.GetSpan(), fmt.Sprintf("operator %q expects Bool or TriBool, got %s", e.Op, lt))
		}
		if !IsBool(rt) && !IsTriBool(rt) {
			s.bag.Error("E_TYPE_MISMATCH", e.Right.GetSpan(), fmt.Sprintf("operator %q expects Bool or TriBool, got %s", e.Op, rt))
		}
		if IsTriBool(lt) || IsTriBool(rt) {
			return TyTriBool
		}
		return TyBool

	case "in":
		return TyBool

	case "..", "..=":
		return &ListType{Elem: TyInt}

	case "+", "-":
		lElem, lDim := UnwrapQty(lt)
		rElem, rDim := UnwrapQty(rt)
		if tt, ok := lElem.(*TensorType); ok && DimIsDimensionless(lDim) {
			lDim = tt.Dim
		}
		if tt, ok := rElem.(*TensorType); ok && DimIsDimensionless(rDim) {
			rDim = tt.Dim
		}
		if !DimEqual(lDim, rDim) {
			diff := DimDiff(lDim, rDim)
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("cannot apply %q to incompatible dimensions %s and %s", e.Op, DimString(lDim, s.dims), DimString(rDim, s.dims)),
				Expected: DimString(lDim, s.dims),
				Actual:   DimString(rDim, s.dims),
				DimDiff:  diff,
				Hint:     dimMismatchHint(diff),
			})
			return lt
		}
		if e.Op == "+" && lElem.Equal(TyString) && rElem.Equal(TyString) {
			return TyString
		}
		resElem, perr := PromoteScalarBinary(lElem, rElem)
		if perr != nil {
			s.emitPromoErr(e.Span, perr, lElem, rElem)
			return lElem
		}
		if tt, ok := resElem.(*TensorType); ok {
			return &TensorType{Elem: tt.Elem, Shape: tt.Shape, Dim: DimClone(lDim)}
		}
		return MakeQty(resElem, lDim)

	case "*":
		lElem, lDim := UnwrapQty(lt)
		rElem, rDim := UnwrapQty(rt)
		if tt, ok := lElem.(*TensorType); ok && DimIsDimensionless(lDim) {
			lDim = tt.Dim
		}
		if tt, ok := rElem.(*TensorType); ok && DimIsDimensionless(rDim) {
			rDim = tt.Dim
		}
		resElem, perr := PromoteScalarBinary(lElem, rElem)
		if perr != nil {
			s.emitPromoErr(e.Span, perr, lElem, rElem)
			return lElem
		}
		newDim := DimAdd(lDim, rDim)
		if tt, ok := resElem.(*TensorType); ok {
			return &TensorType{Elem: tt.Elem, Shape: tt.Shape, Dim: newDim}
		}
		return MakeQty(resElem, newDim)

	case "/":
		lElem, lDim := UnwrapQty(lt)
		rElem, rDim := UnwrapQty(rt)
		if tt, ok := lElem.(*TensorType); ok && DimIsDimensionless(lDim) {
			lDim = tt.Dim
		}
		if tt, ok := rElem.(*TensorType); ok && DimIsDimensionless(rDim) {
			rDim = tt.Dim
		}
		resElem, perr := PromoteScalarBinary(lElem, rElem)
		if perr != nil {
			s.emitPromoErr(e.Span, perr, lElem, rElem)
			return lElem
		}
		// Per ARCHITECTURE.md §3.2: Int / Int -> exact Rat.
		if resElem.Equal(TyInt) {
			resElem = TyRat
		}
		// Static division-by-zero & partial-op denom VC.
		if isConstZeroExpr(e.Right) {
			s.bag.Error("E_VC_REFUTED", e.Right.GetSpan(), "division by zero")
		} else if IsExactNumeric(rElem) && !isTVar(rElem) {
			if _, isConst := evalConstArithRat(e.Right); !isConst {
				if rArith, ok := astToArith(e.Right); ok {
					goal := &PropCmp{Op: "!=", LHS: rArith, RHS: &ArithConst{Val: big.NewRat(0, 1)}}
					vc := s.nextVC(e.Right.GetSpan(), VCPartialOp, ctx, goal, ast.PrintNode(e.Right)+" != 0", "auto", s.opts.Strict)
					s.dischargeAndRecord(vc)
				}
			}
		}
		newDim := DimSub(lDim, rDim)
		if tt, ok := resElem.(*TensorType); ok {
			return &TensorType{Elem: tt.Elem, Shape: tt.Shape, Dim: newDim}
		}
		return MakeQty(resElem, newDim)

	case "%":
		lElem, lDim := UnwrapQty(lt)
		rElem, rDim := UnwrapQty(rt)
		if !DimEqual(lDim, rDim) {
			diff := DimDiff(lDim, rDim)
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("remainder %% requires matching dimensions, got %s and %s", DimString(lDim, s.dims), DimString(rDim, s.dims)),
				DimDiff:  diff,
			})
		}
		resElem, perr := PromoteScalarBinary(lElem, rElem)
		if perr != nil {
			s.emitPromoErr(e.Span, perr, lElem, rElem)
			return lElem
		}
		if isConstZeroExpr(e.Right) {
			s.bag.Error("E_VC_REFUTED", e.Right.GetSpan(), "remainder by zero")
		} else if IsExactNumeric(rElem) && !isTVar(rElem) {
			if _, isConst := evalConstArithRat(e.Right); !isConst {
				if rArith, ok := astToArith(e.Right); ok {
					goal := &PropCmp{Op: "!=", LHS: rArith, RHS: &ArithConst{Val: big.NewRat(0, 1)}}
					vc := s.nextVC(e.Right.GetSpan(), VCPartialOp, ctx, goal, ast.PrintNode(e.Right)+" != 0", "auto", s.opts.Strict)
					s.dischargeAndRecord(vc)
				}
			}
		}
		return MakeQty(resElem, lDim)

	case "^":
		lElem, lDim := UnwrapQty(lt)
		rElem, rDim := UnwrapQty(rt)
		if !DimIsDimensionless(rDim) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_NOT_DIMENSIONLESS",
				Severity: "error",
				Span:     e.Right.GetSpan(),
				Message:  fmt.Sprintf("exponent must be dimensionless, got %s", DimString(rDim, s.dims)),
			})
			return lElem
		}
		expRat, isConstExp := evalConstArithRat(e.Right)
		if isConstZeroExpr(e.Left) && isConstExp && expRat.Sign() < 0 {
			s.bag.Error("E_VC_REFUTED", e.Span, "zero raised to a negative power")
		}
		if !DimIsDimensionless(lDim) {
			if !isConstExp {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_DIM_NONCONST_EXP",
					Severity: "error",
					Span:     e.Right.GetSpan(),
					Message:  "raising a dimensionful quantity to a non-constant exponent is forbidden",
					Hint:     "exponent must be a compile-time rational literal",
				})
				return lElem
			}
			if !expRat.IsInt() && (lElem.Equal(TyInt) || lElem.Equal(TyRat)) {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_TYPE_MISMATCH",
					Severity: "error",
					Span:     e.Span,
					Message:  fmt.Sprintf("fractional exponent %s on exact %s is not supported at runtime", expRat.RatString(), lElem),
					Hint:     "use an Interval or Float base for fractional exponents",
				})
			}
			newDim := DimScale(lDim, expRat)
			resElem := lElem
			if expRat.Sign() < 0 && lElem.Equal(TyInt) {
				resElem = TyRat
			}
			return MakeQty(resElem, newDim)
		}
		if IsSym(lElem) || IsSym(rElem) {
			return TySym
		}
		if isConstExp && !expRat.IsInt() && (lElem.Equal(TyInt) || lElem.Equal(TyRat)) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_TYPE_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("fractional exponent %s on exact %s is not supported at runtime", expRat.RatString(), lElem),
				Hint:     "use an Interval or Float base for fractional exponents",
			})
		}
		if isConstExp && expRat.Sign() < 0 && lElem.Equal(TyInt) {
			return TyRat
		}
		if lElem.Equal(TyInt) && rElem.Equal(TyInt) {
			return TyInt
		}
		resElem, perr := PromoteScalarBinary(lElem, rElem)
		if perr != nil {
			s.emitPromoErr(e.Span, perr, lElem, rElem)
			return lElem
		}
		return resElem

	case "==", "!=", "<", "<=", ">", ">=":
		lElem, lDim := UnwrapQty(lt)
		rElem, rDim := UnwrapQty(rt)
		if !DimEqual(lDim, rDim) {
			diff := DimDiff(lDim, rDim)
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("cannot compare incompatible dimensions %s and %s", DimString(lDim, s.dims), DimString(rDim, s.dims)),
				Expected: DimString(lDim, s.dims),
				Actual:   DimString(rDim, s.dims),
				DimDiff:  diff,
				Hint:     dimMismatchHint(diff),
			})
			return TyBool
		}
		// Reject mixed (Interval, Float) and (Int|Rat, Float) comparisons.
		if IsNumeric(lElem) && IsNumeric(rElem) {
			promoted, perr := PromoteScalarBinary(lElem, rElem)
			if perr != nil {
				s.emitPromoErr(e.Span, perr, lElem, rElem)
				return TyBool
			}
			// Sound interval comparisons yield TriBool (never Bool!).
			if promoted.Equal(TyInterval) {
				return TyTriBool
			}
			return TyBool
		}
		if e.Op == "<" || e.Op == "<=" || e.Op == ">" || e.Op == ">=" {
			if lElem.Equal(TyString) && rElem.Equal(TyString) {
				return TyBool
			}
			if _, perr := PromoteScalarBinary(lElem, rElem); perr != nil {
				s.bag.Error("E_TYPE_MISMATCH", e.Span, fmt.Sprintf("cannot order-compare %s and %s", lt, rt))
			}
		}
		return TyBool

	default:
		return lt
	}
}

func (s *checkState) checkUnitConv(e *ast.UnitConvExpr, sc *scope, ctx *PathContext) Type {
	srcType := s.subst.Apply(s.checkExpr(e.Expr, sc, ctx))
	dstDim, ok := s.evalUnitExpr(e.Unit, e.Span)
	if !ok {
		return srcType
	}
	srcElem, srcDim := UnwrapQty(srcType)
	if !DimEqual(srcDim, dstDim) {
		diff := DimDiff(dstDim, srcDim)
		s.bag.Add(diag.Diagnostic{
			Code:     "E_DIM_MISMATCH",
			Severity: "error",
			Span:     e.Span,
			Message:  fmt.Sprintf("cannot convert dimension %s to %s", DimString(srcDim, s.dims), DimString(dstDim, s.dims)),
			Expected: DimString(dstDim, s.dims),
			Actual:   DimString(srcDim, s.dims),
			DimDiff:  diff,
			Hint:     dimMismatchHint(diff),
		})
		return srcType
	}
	return MakeQty(srcElem, dstDim)
}

func (s *checkState) checkCall(e *ast.CallExpr, sc *scope, ctx *PathContext) Type {
	argTypes := make([]Type, len(e.Args))
	for i, arg := range e.Args {
		argTypes[i] = s.subst.Apply(s.checkExpr(arg, sc, ctx))
	}

	if id, ok := e.Callee.(*ast.IdentExpr); ok {
		// Builtin call?
		if sig, isBuiltin := BuiltinSigs[id.Name]; isBuiltin {
			if fnArgIdx, isPar := ParBuiltinFnArg[id.Name]; isPar && fnArgIdx < len(e.Args) {
				s.checkParMutableCapture(id.Name, e.Args[fnArgIdx], sc)
			}
			ret := s.checkBuiltinCall(id.Name, sig, e, argTypes)
			for _, arg := range e.Args {
				if m, ok := s.nodeMutates[arg]; ok {
					ctx.Havoc(m)
				}
				if aid, ok := arg.(*ast.IdentExpr); ok {
					if m, ok := s.fnMutates[aid.Name]; ok {
						ctx.Havoc(m)
					}
				}
			}
			return ret
		}
		// ADT variant constructor?
		if ci, isCtor := s.ctors[id.Name]; isCtor {
			adt := s.instantiateADT(ci.ADT)
			localSubst := Subst{}
			for k, v := range s.subst {
				localSubst[k] = v
			}
			tSubst := Subst{}
			for i, orig := range ci.ADT.TypeArgs {
				if tv, ok := orig.(*TypeVar); ok {
					tSubst[tv.ID] = adt.TypeArgs[i]
				}
			}
			var variant VariantDef
			for _, v := range adt.Variants {
				if v.Name == id.Name {
					variant = v
					break
				}
			}
			if len(variant.Tuple) != len(e.Args) {
				s.bag.Error("E_ARITY", e.Span, fmt.Sprintf("constructor %s expects %d argument(s), got %d", id.Name, len(variant.Tuple), len(e.Args)))
			} else {
				for i, paramT := range variant.Tuple {
					instParam := tSubst.Apply(paramT)
					s.checkAssignableAndEmitVCsWithSubst(e.Args[i].GetSpan(), VCRefinement, ctx, instParam, argTypes[i], e.Args[i], localSubst)
				}
			}
			return localSubst.Apply(adt)
		}
		// User-defined function or variable holding Fn?
		if b, found := sc.lookup(id.Name); found {
			ret := s.checkFnCall(b.Type, e, argTypes, ctx)
			if fc, hasC := s.fnContracts[id.Name]; hasC && len(fc.Requires) > 0 && len(fc.Params) == len(e.Args) {
				s.emitCallRequiresVCs(e, ctx, fc)
			}
			if muts, hasM := s.fnMutates[id.Name]; hasM {
				ctx.Havoc(muts)
			}
			return ret
		}
		s.bag.Error("E_UNDEFINED", id.Span, fmt.Sprintf("undefined function %q", id.Name))
		return s.freshTVar("")
	}

	calleeType := s.subst.Apply(s.checkExpr(e.Callee, sc, ctx))
	ret := s.checkFnCall(calleeType, e, argTypes, ctx)
	if muts, hasM := s.nodeMutates[e.Callee]; hasM {
		ctx.Havoc(muts)
	}
	return ret
}

func (s *checkState) emitCallRequiresVCs(e *ast.CallExpr, ctx *PathContext, fc *fnContract) {
	substMap := make(map[string]ArithExpr, len(fc.Params))
	propSubstMap := make(map[string]PropExpr, len(fc.Params))
	for i, pname := range fc.Params {
		if a, ok := astToArith(e.Args[i]); ok {
			substMap[pname] = a
		} else {
			substMap[pname] = &ArithVar{Name: s.freshTempName(pname)}
		}
		propSubstMap[pname] = astToProp(e.Args[i])
	}
	for _, reqExpr := range fc.Requires {
		reqProp := astToProp(reqExpr)
		// Avoid substituting outer variables of the same name when arg isn't convertible.
		reqProp = substPropVars(reqProp, substMap, propSubstMap)
		vc := s.nextVC(e.Span, VCRequires, ctx, reqProp, ast.PrintNode(reqExpr), "auto", s.opts.Strict)
		s.dischargeAndRecord(vc)
	}
}

func (s *checkState) checkFnCall(callee Type, e *ast.CallExpr, argTypes []Type, ctx *PathContext) Type {
	ft, ok := UnwrapRefined(callee).(*FnType)
	if !ok {
		return s.freshTVar("")
	}
	if len(ft.Params) != len(argTypes) {
		s.bag.Error("E_ARITY", e.Span, fmt.Sprintf("expected %d argument(s), got %d", len(ft.Params), len(argTypes)))
		return ft.Ret
	}
	// Fresh substitution for generic functions so calls don't pollute each other.
	localSubst := Subst{}
	for k, v := range s.subst {
		localSubst[k] = v
	}
	for i := range ft.Params {
		s.checkAssignableAndEmitVCsWithSubst(e.Args[i].GetSpan(), VCRefinement, ctx, ft.Params[i], argTypes[i], e.Args[i], localSubst)
	}
	return localSubst.Apply(ft.Ret)
}

func (s *checkState) checkBuiltinCall(name string, sig builtinSig, e *ast.CallExpr, argTypes []Type) Type {
	n := len(argTypes)
	if n < sig.MinArity || (sig.MaxArity >= 0 && n > sig.MaxArity) {
		var exp string
		if sig.MaxArity < 0 {
			exp = fmt.Sprintf("at least %d", sig.MinArity)
		} else if sig.MinArity == sig.MaxArity {
			exp = fmt.Sprintf("%d", sig.MinArity)
		} else {
			exp = fmt.Sprintf("%d..%d", sig.MinArity, sig.MaxArity)
		}
		s.bag.Error("E_ARITY", e.Span, fmt.Sprintf("builtin %q expects %s argument(s), got %d", name, exp, n))
		if sig.Ret != nil {
			return sig.Ret
		}
		return s.freshTVar("")
	}

	// Dimension-critical transcendental functions.
	if TranscendentalBuiltins[name] && n == 1 {
		elem, d := UnwrapQty(argTypes[0])
		if !DimIsDimensionless(d) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_NOT_DIMENSIONLESS",
				Severity: "error",
				Span:     e.Args[0].GetSpan(),
				Message:  fmt.Sprintf("transcendental function %q requires a dimensionless argument, got %s", name, DimString(d, s.dims)),
				Expected: "1",
				Actual:   DimString(d, s.dims),
				Hint:     "cancel the unit (e.g., divide by a reference scale) before calling " + name,
			})
		}
		if IsSym(elem) || elem.Equal(TyInterval) || elem.Equal(TyFloat) || IsTapeVar(elem) || IsComplex(elem) {
			return elem
		}
		if _, isDual := elem.(*DualType); isDual {
			return elem
		}
		return TyFloat
	}

	switch name {
	case "idiv", "floor_div", "mod_inv":
		if isConstZeroExpr(e.Args[1]) {
			s.bag.Error("E_VC_REFUTED", e.Args[1].GetSpan(), fmt.Sprintf("%s by zero", name))
		}
		return TyInt

	case "sqrt":
		elem, d := UnwrapQty(argTypes[0])
		half := DimScale(d, big.NewRat(1, 2))
		if IsSym(elem) || elem.Equal(TyInterval) || elem.Equal(TyFloat) || IsTapeVar(elem) || IsComplex(elem) {
			return MakeQty(elem, half)
		}
		// Runtime sqrt on exact Int/Rat returns an outward-rounded Interval.
		if elem.Equal(TyInt) || elem.Equal(TyRat) {
			return MakeQty(TyInterval, half)
		}
		return MakeQty(elem, half)

	case "pow":
		lElem, lDim := UnwrapQty(argTypes[0])
		_, rDim := UnwrapQty(argTypes[1])
		if !DimIsDimensionless(rDim) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_NOT_DIMENSIONLESS",
				Severity: "error",
				Span:     e.Args[1].GetSpan(),
				Message:  fmt.Sprintf("exponent must be dimensionless, got %s", DimString(rDim, s.dims)),
			})
			return lElem
		}
		expRat, isConstExp := evalConstArithRat(e.Args[1])
		if isConstZeroExpr(e.Args[0]) && isConstExp && expRat.Sign() < 0 {
			s.bag.Error("E_VC_REFUTED", e.Span, "zero raised to a negative power")
		}
		if !DimIsDimensionless(lDim) {
			if !isConstExp {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_DIM_NONCONST_EXP",
					Severity: "error",
					Span:     e.Args[1].GetSpan(),
					Message:  "pow on a dimensionful quantity requires a compile-time rational exponent",
				})
				return argTypes[0]
			}
			if !expRat.IsInt() && (lElem.Equal(TyInt) || lElem.Equal(TyRat)) {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_TYPE_MISMATCH",
					Severity: "error",
					Span:     e.Span,
					Message:  fmt.Sprintf("fractional exponent %s on exact %s is not supported at runtime", expRat.RatString(), lElem),
					Hint:     "use an Interval or Float base for fractional exponents",
				})
			}
			resElem := lElem
			if expRat.Sign() < 0 && lElem.Equal(TyInt) {
				resElem = TyRat
			}
			return MakeQty(resElem, DimScale(lDim, expRat))
		}
		if IsSym(lElem) {
			return TySym
		}
		if isConstExp && !expRat.IsInt() && (lElem.Equal(TyInt) || lElem.Equal(TyRat)) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_TYPE_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("fractional exponent %s on exact %s is not supported at runtime", expRat.RatString(), lElem),
				Hint:     "use an Interval or Float base for fractional exponents",
			})
		}
		if isConstExp && expRat.Sign() < 0 && lElem.Equal(TyInt) {
			return TyRat
		}
		return lElem

	case "atan2":
		_, d0 := UnwrapQty(argTypes[0])
		_, d1 := UnwrapQty(argTypes[1])
		if !DimEqual(d0, d1) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("atan2 requires equal dimensions, got %s and %s", DimString(d0, s.dims), DimString(d1, s.dims)),
				DimDiff:  DimDiff(d0, d1),
			})
		}
		return TyFloat

	case "abs":
		return argTypes[0]

	case "min", "max":
		lElem, lDim := UnwrapQty(argTypes[0])
		rElem, rDim := UnwrapQty(argTypes[1])
		if !DimEqual(lDim, rDim) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("%s requires equal dimensions, got %s and %s", name, DimString(lDim, s.dims), DimString(rDim, s.dims)),
				DimDiff:  DimDiff(lDim, rDim),
			})
			return argTypes[0]
		}
		res, perr := PromoteScalarBinary(lElem, rElem)
		if perr != nil {
			s.emitPromoErr(e.Span, perr, lElem, rElem)
			return argTypes[0]
		}
		return MakeQty(res, lDim)

	case "diff":
		_, df := UnwrapQty(argTypes[0])
		_, dx := UnwrapQty(argTypes[1])
		if !DimIsDimensionless(df) || !DimIsDimensionless(dx) {
			return MakeQty(TySym, DimSub(df, dx))
		}
		return TySym

	case "dual":
		// Matches runtime dual(val, deriv): DimSeed = DimVal - DimDeriv,
		// so dual_deriv(d) recovers DimVal - DimSeed = DimDeriv.
		vElem, vDim := UnwrapQty(argTypes[0])
		_, dDim := UnwrapQty(argTypes[1])
		return &DualType{Elem: vElem, Dim: vDim, Seed: DimSub(vDim, dDim)}

	case "dual_val":
		if dt, ok := UnwrapRefined(argTypes[0]).(*DualType); ok {
			return MakeQty(dt.Elem, dt.Dim)
		}
		return s.freshTVar("")

	case "dual_deriv":
		if dt, ok := UnwrapRefined(argTypes[0]).(*DualType); ok {
			return MakeQty(dt.Elem, DimSub(dt.Dim, dt.Seed))
		}
		return s.freshTVar("")

	case "push":
		if lt, ok := UnwrapRefined(argTypes[0]).(*ListType); ok {
			return lt
		}
		return &ListType{Elem: argTypes[1]}

	case "slice":
		return argTypes[0]

	case "map":
		if ft, ok := UnwrapRefined(argTypes[1]).(*FnType); ok {
			return &ListType{Elem: ft.Ret}
		}
		return &ListType{Elem: s.freshTVar("")}

	case "filter":
		return argTypes[0]

	case "fold":
		return argTypes[1]

	case "keys":
		if mt, ok := UnwrapRefined(argTypes[0]).(*MapType); ok {
			return &ListType{Elem: mt.Key}
		}
		return &ListType{Elem: s.freshTVar("")}

	case "values":
		if mt, ok := UnwrapRefined(argTypes[0]).(*MapType); ok {
			return &ListType{Elem: mt.Val}
		}
		return &ListType{Elem: s.freshTVar("")}

	case "get":
		if mt, ok := UnwrapRefined(argTypes[0]).(*MapType); ok {
			return mt.Val
		}
		if n == 3 {
			return argTypes[2]
		}
		return s.freshTVar("")

	case "set":
		return argTypes[0]

	case "assert":
		if IsTriBool(argTypes[0]) {
			s.bag.Error("E_INTERVAL_COERCE", e.Args[0].GetSpan(), "assert condition cannot silently coerce TriBool to Bool")
		}
		return TyUnit

	// --- v2 Parallel builtins ---
	case "par_map":
		if ft, ok := UnwrapRefined(argTypes[1]).(*FnType); ok {
			return &ListType{Elem: ft.Ret}
		}
		return &ListType{Elem: s.freshTVar("")}

	case "par_filter":
		return argTypes[0]

	case "par_reduce":
		return argTypes[1]

	case "par_range":
		if ft, ok := UnwrapRefined(argTypes[2]).(*FnType); ok {
			return &ListType{Elem: ft.Ret}
		}
		return &ListType{Elem: s.freshTVar("")}

	// --- v2 Complex & certified inverse-trig/hyperbolic ---
	case "complex":
		reElem, reDim := UnwrapQty(argTypes[0])
		imElem, imDim := UnwrapQty(argTypes[1])
		if !DimEqual(reDim, imDim) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("complex real and imaginary parts must have equal dimensions, got %s and %s", DimString(reDim, s.dims), DimString(imDim, s.dims)),
				DimDiff:  DimDiff(reDim, imDim),
			})
		}
		for i, ae := range []Type{reElem, imElem} {
			if ae.Equal(TyFloat) {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_PROMO_UNCERTIFIED",
					Severity: "error",
					Span:     e.Args[i].GetSpan(),
					Message:  "cannot silently coerce Float to Complex[Rat]",
					Hint:     "use complex_f64(re, im) for IEEE-754 complex numbers, or rat_exact_ieee(x)",
				})
			} else if ae.Equal(TyInterval) {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_TYPE_MISMATCH",
					Severity: "error",
					Span:     e.Args[i].GetSpan(),
					Message:  "cannot construct exact Complex[Rat] from Interval",
					Hint:     "use complex_iv(re, im) for certified interval complex numbers",
				})
			} else if !isTVar(ae) && !ae.Equal(TyInt) && !ae.Equal(TyRat) {
				s.bag.Error("E_TYPE_MISMATCH", e.Args[i].GetSpan(), fmt.Sprintf("complex expects Int or Rat argument, got %s", ae))
			}
		}
		return MakeQty(&ComplexType{Elem: TyRat}, reDim)

	case "complex_iv":
		reElem, reDim := UnwrapQty(argTypes[0])
		imElem, imDim := UnwrapQty(argTypes[1])
		if !DimEqual(reDim, imDim) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("complex_iv real and imaginary parts must have equal dimensions, got %s and %s", DimString(reDim, s.dims), DimString(imDim, s.dims)),
				DimDiff:  DimDiff(reDim, imDim),
			})
		}
		for i, ae := range []Type{reElem, imElem} {
			if ae.Equal(TyFloat) {
				s.bag.Add(diag.Diagnostic{
					Code:     "E_PROMO_UNCERTIFIED",
					Severity: "error",
					Span:     e.Args[i].GetSpan(),
					Message:  "cannot silently coerce Float to Complex[Interval]",
					Hint:     "use interval_from_float(x)/interval_ulp(x) or complex_f64(re, im)",
				})
			}
		}
		return MakeQty(&ComplexType{Elem: TyInterval}, reDim)

	case "complex_f64":
		_, reDim := UnwrapQty(argTypes[0])
		_, imDim := UnwrapQty(argTypes[1])
		if !DimEqual(reDim, imDim) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("complex_f64 real and imaginary parts must have equal dimensions, got %s and %s", DimString(reDim, s.dims), DimString(imDim, s.dims)),
				DimDiff:  DimDiff(reDim, imDim),
			})
		}
		return MakeQty(&ComplexType{Elem: TyFloat}, reDim)

	case "c_re", "c_im":
		elem, d := UnwrapQty(argTypes[0])
		if ce, ok := ComplexElem(elem); ok && ce != nil {
			return MakeQty(ce, d)
		}
		return s.freshTVar("")

	case "c_conj":
		return argTypes[0]

	case "c_abs2":
		elem, d := UnwrapQty(argTypes[0])
		if ce, ok := ComplexElem(elem); ok && ce != nil {
			return MakeQty(ce, DimScale(d, big.NewRat(2, 1)))
		}
		return s.freshTVar("")

	case "c_abs":
		elem, d := UnwrapQty(argTypes[0])
		if ce, ok := ComplexElem(elem); ok && ce != nil {
			if ce.Equal(TyFloat) {
				return MakeQty(TyFloat, d)
			}
			return MakeQty(TyInterval, d)
		}
		return s.freshTVar("")

	case "c_arg":
		elem, d := UnwrapQty(argTypes[0])
		if !DimIsDimensionless(d) {
			s.bag.Error("E_DIM_NOT_DIMENSIONLESS", e.Args[0].GetSpan(), fmt.Sprintf("c_arg requires a dimensionless argument, got %s", DimString(d, s.dims)))
		}
		if ce, ok := ComplexElem(elem); ok && ce != nil && ce.Equal(TyFloat) {
			return TyFloat
		}
		return TyInterval

	case "c_exp":
		_, d := UnwrapQty(argTypes[0])
		if !DimIsDimensionless(d) {
			s.bag.Error("E_DIM_NOT_DIMENSIONLESS", e.Args[0].GetSpan(), fmt.Sprintf("c_exp requires a dimensionless argument, got %s", DimString(d, s.dims)))
		}
		return argTypes[0]

	case "c_sqrt":
		elem, d := UnwrapQty(argTypes[0])
		half := DimScale(d, big.NewRat(1, 2))
		return MakeQty(elem, half)

	case "iv_atan", "iv_tanh":
		elem, d := UnwrapQty(argTypes[0])
		if !DimIsDimensionless(d) {
			s.bag.Error("E_DIM_NOT_DIMENSIONLESS", e.Args[0].GetSpan(), fmt.Sprintf("%s requires a dimensionless argument, got %s", name, DimString(d, s.dims)))
		}
		if elem.Equal(TyFloat) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_PROMO_UNCERTIFIED",
				Severity: "error",
				Span:     e.Args[0].GetSpan(),
				Message:  fmt.Sprintf("%s cannot silently coerce Float to Interval", name),
				Hint:     "use interval_from_float(x) or interval_ulp(x) explicitly",
			})
		}
		return TyInterval

	case "iv_atan2":
		lElem, d0 := UnwrapQty(argTypes[0])
		rElem, d1 := UnwrapQty(argTypes[1])
		if !DimEqual(d0, d1) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_DIM_MISMATCH",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("iv_atan2 requires equal dimensions, got %s and %s", DimString(d0, s.dims), DimString(d1, s.dims)),
				DimDiff:  DimDiff(d0, d1),
			})
		}
		if lElem.Equal(TyFloat) || rElem.Equal(TyFloat) {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_PROMO_UNCERTIFIED",
				Severity: "error",
				Span:     e.Span,
				Message:  "iv_atan2 cannot silently coerce Float to Interval",
			})
		}
		return TyInterval

	// --- v2 Tensor & FFT ---
	case "zeros", "ones":
		shape, ok := extractConstIntList(e.Args[0])
		if ok {
			for _, d := range shape {
				if d < 0 {
					s.bag.Error("E_SHAPE_MISMATCH", e.Args[0].GetSpan(), fmt.Sprintf("%s shape dimensions must be non-negative, got %v", name, shape))
					return &TensorType{Elem: TyFloat}
				}
			}
			return &TensorType{Elem: TyFloat, Shape: shape}
		}
		return &TensorType{Elem: TyFloat}

	case "eye":
		if r, ok := evalConstArithRat(e.Args[0]); ok && r.IsInt() {
			nVal := int(r.Num().Int64())
			if nVal <= 0 {
				s.bag.Error("E_SHAPE_MISMATCH", e.Args[0].GetSpan(), fmt.Sprintf("eye size must be positive, got %d", nVal))
				return &TensorType{Elem: TyFloat}
			}
			return &TensorType{Elem: TyFloat, Shape: []int{nVal, nVal}}
		}
		return &TensorType{Elem: TyFloat}

	case "tensor":
		var shape []int
		var hasShape bool
		if n == 2 {
			if sh, ok := extractConstIntList(e.Args[1]); ok {
				for _, d := range sh {
					if d < 0 {
						s.bag.Error("E_SHAPE_MISMATCH", e.Args[1].GetSpan(), fmt.Sprintf("tensor shape must be non-negative, got %v", sh))
						return &TensorType{Elem: TyFloat}
					}
				}
				shape, hasShape = sh, true
			}
		}
		inferredShape, elemCount, litOk := inferListLiteralShape(e.Args[0])
		if hasShape && litOk {
			if prod, ok := ShapeElemCount(shape); ok && prod != elemCount {
				s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("tensor data has %d element(s), incompatible with shape %v (expected %d)", elemCount, shape, prod))
			}
		} else if !hasShape && litOk {
			shape = inferredShape
		}
		var elemT Type = TyFloat
		tDim := dim.Dimensionless()
		if lt, ok := UnwrapRefined(argTypes[0]).(*ListType); ok {
			inner := lt.Elem
			for {
				if nl, ok := UnwrapRefined(inner).(*ListType); ok {
					inner = nl.Elem
					continue
				}
				break
			}
			unElem, unDim := UnwrapQty(inner)
			if !isTVar(unElem) {
				elemT = unElem
			}
			tDim = unDim
		}
		return &TensorType{Elem: elemT, Shape: shape, Dim: tDim}

	case "reshape":
		tElem, tDim := UnwrapQty(argTypes[0])
		var srcShape []int
		var innerElem Type = TyFloat
		if tt, ok := tElem.(*TensorType); ok {
			srcShape = tt.Shape
			if tt.Elem != nil {
				innerElem = tt.Elem
			}
			if DimIsDimensionless(tDim) {
				tDim = tt.Dim
			}
		}
		dstShape, ok := extractConstIntList(e.Args[1])
		if !ok {
			return &TensorType{Elem: innerElem, Dim: tDim}
		}
		negIdx := -1
		knownProd := 1
		for i, d := range dstShape {
			if d == -1 {
				if negIdx >= 0 {
					s.bag.Error("E_SHAPE_MISMATCH", e.Args[1].GetSpan(), "reshape allows at most one -1 dimension")
					return &TensorType{Elem: innerElem, Dim: tDim}
				}
				negIdx = i
			} else if d < 0 {
				s.bag.Error("E_SHAPE_MISMATCH", e.Args[1].GetSpan(), fmt.Sprintf("reshape dimension must be >= -1, got %d", d))
				return &TensorType{Elem: innerElem, Dim: tDim}
			} else {
				knownProd *= d
			}
		}
		if srcCount, sok := ShapeElemCount(srcShape); sok {
			if negIdx >= 0 {
				if knownProd == 0 || srcCount%knownProd != 0 {
					s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("cannot reshape %v (%d elems) into %v", srcShape, srcCount, dstShape))
					return &TensorType{Elem: innerElem, Dim: tDim}
				}
				dstShape[negIdx] = srcCount / knownProd
			} else if knownProd != srcCount {
				s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("cannot reshape %v (%d elems) into %v (%d elems)", srcShape, srcCount, dstShape, knownProd))
				return &TensorType{Elem: innerElem, Dim: tDim}
			}
		}
		return &TensorType{Elem: innerElem, Shape: dstShape, Dim: tDim}

	case "transpose":
		tElem, tDim := UnwrapQty(argTypes[0])
		tt, ok := tElem.(*TensorType)
		if !ok {
			return &TensorType{Elem: TyFloat}
		}
		if DimIsDimensionless(tDim) {
			tDim = tt.Dim
		}
		if tt.Shape == nil {
			return &TensorType{Elem: tt.Elem, Dim: tDim}
		}
		if n == 1 {
			if len(tt.Shape) == 2 {
				return &TensorType{Elem: tt.Elem, Shape: []int{tt.Shape[1], tt.Shape[0]}, Dim: tDim}
			}
			rev := make([]int, len(tt.Shape))
			for i := range tt.Shape {
				rev[i] = tt.Shape[len(tt.Shape)-1-i]
			}
			return &TensorType{Elem: tt.Elem, Shape: rev, Dim: tDim}
		}
		axes, ok := extractConstIntList(e.Args[1])
		if !ok {
			return &TensorType{Elem: tt.Elem, Dim: tDim}
		}
		if len(axes) != len(tt.Shape) {
			s.bag.Error("E_SHAPE_MISMATCH", e.Args[1].GetSpan(), fmt.Sprintf("transpose axes length %d does not match tensor rank %d", len(axes), len(tt.Shape)))
			return &TensorType{Elem: tt.Elem, Dim: tDim}
		}
		perm := make([]int, len(axes))
		seen := make([]bool, len(axes))
		for i, ax := range axes {
			if ax < 0 || ax >= len(axes) || seen[ax] {
				s.bag.Error("E_SHAPE_MISMATCH", e.Args[1].GetSpan(), fmt.Sprintf("invalid transpose axis permutation %v", axes))
				return &TensorType{Elem: tt.Elem, Dim: tDim}
			}
			seen[ax] = true
			perm[i] = tt.Shape[ax]
		}
		return &TensorType{Elem: tt.Elem, Shape: perm, Dim: tDim}

	case "matmul":
		aElem, aDim := UnwrapQty(argTypes[0])
		bElem, bDim := UnwrapQty(argTypes[1])
		ta, aOk := aElem.(*TensorType)
		tb, bOk := bElem.(*TensorType)
		if aOk && DimIsDimensionless(aDim) {
			aDim = ta.Dim
		}
		if bOk && DimIsDimensionless(bDim) {
			bDim = tb.Dim
		}
		resDim := DimAdd(aDim, bDim)
		resElem := Type(TyFloat)
		if aOk && ta.Elem != nil {
			resElem = ta.Elem
		}
		if aOk && bOk && ta.Shape != nil && tb.Shape != nil {
			if len(ta.Shape) < 2 || len(tb.Shape) < 2 {
				s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("matmul requires rank >= 2 tensors, got shapes %v and %v", ta.Shape, tb.Shape))
				return &TensorType{Elem: resElem, Dim: resDim}
			}
			ak := ta.Shape[len(ta.Shape)-1]
			bk := tb.Shape[len(tb.Shape)-2]
			if ak >= 0 && bk >= 0 && ak != bk {
				s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("matmul inner dimension mismatch: %v vs %v (%d != %d)", ta.Shape, tb.Shape, ak, bk))
				return &TensorType{Elem: resElem, Dim: resDim}
			}
			batchA := ta.Shape[:len(ta.Shape)-2]
			batchB := tb.Shape[:len(tb.Shape)-2]
			batchOut, bok := BroadcastShapes(batchA, batchB)
			if !bok {
				s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("matmul batch shape mismatch: %v vs %v", ta.Shape, tb.Shape))
				return &TensorType{Elem: resElem, Dim: resDim}
			}
			outShape := append(batchOut, ta.Shape[len(ta.Shape)-2], tb.Shape[len(tb.Shape)-1])
			return &TensorType{Elem: resElem, Shape: outShape, Dim: resDim}
		}
		return &TensorType{Elem: resElem, Dim: resDim}

	case "dot":
		aElem, aDim := UnwrapQty(argTypes[0])
		bElem, bDim := UnwrapQty(argTypes[1])
		ta, aOk := aElem.(*TensorType)
		tb, bOk := bElem.(*TensorType)
		if aOk && DimIsDimensionless(aDim) {
			aDim = ta.Dim
		}
		if bOk && DimIsDimensionless(bDim) {
			bDim = tb.Dim
		}
		if aOk && bOk && ta.Shape != nil && tb.Shape != nil {
			if len(ta.Shape) != 1 || len(tb.Shape) != 1 || (ta.Shape[0] >= 0 && tb.Shape[0] >= 0 && ta.Shape[0] != tb.Shape[0]) {
				s.bag.Error("E_SHAPE_MISMATCH", e.Span, fmt.Sprintf("dot requires matching 1D tensor shapes, got %v and %v", ta.Shape, tb.Shape))
			}
		}
		return MakeQty(TyFloat, DimAdd(aDim, bDim))

	case "t_norm", "t_sum", "t_mean":
		elem, d := UnwrapQty(argTypes[0])
		if tt, ok := elem.(*TensorType); ok && DimIsDimensionless(d) {
			d = tt.Dim
		}
		return MakeQty(TyFloat, d)

	case "fft1d", "ifft1d":
		if lst, ok := e.Args[0].(*ast.ListExpr); ok {
			if !isPow2(len(lst.Elems)) {
				s.bag.Error("E_FFT_SIZE", e.Args[0].GetSpan(), fmt.Sprintf("%s length must be a positive power of 2, got %d", name, len(lst.Elems)))
			}
		}
		return sig.Ret

	case "fft2d", "ifft2d":
		for i, label := range []string{"rows", "cols"} {
			if r, ok := evalConstArithRat(e.Args[i+1]); ok && r.IsInt() {
				sz := int(r.Num().Int64())
				if !isPow2(sz) {
					s.bag.Error("E_FFT_SIZE", e.Args[i+1].GetSpan(), fmt.Sprintf("%s %s must be a positive power of 2, got %d", name, label, sz))
				}
			}
		}
		return sig.Ret

	// --- v2 PDE static CFL check (only when spec map literal has constant unstable params) ---
	case "pde_heat_1d", "pde_wave_1d":
		s.checkStaticPDE1DCFL(name, e.Args[0])
		return sig.Ret

	case "navier_stokes_2d":
		s.checkStaticNS2DCFL(e.Args[0])
		return sig.Ret
	}

	if sig.Ret != nil {
		return sig.Ret
	}
	return s.freshTVar("")
}

func (s *checkState) checkIndex(e *ast.IndexExpr, sc *scope, ctx *PathContext) Type {
	tt := s.subst.Apply(s.checkExpr(e.Target, sc, ctx))
	s.checkExpr(e.Index, sc, ctx)
	switch t := UnwrapRefined(tt).(type) {
	case *ListType:
		s.emitIndexBoundsVC(e, ctx)
		return t.Elem
	case *VecType:
		s.emitIndexBoundsVC(e, ctx)
		return t.Elem
	case *MapType:
		return t.Val
	case *TupleType:
		if il, ok := e.Index.(*ast.IntLit); ok {
			if idx, err := strconv.Atoi(strings.ReplaceAll(il.Raw, "_", "")); err == nil && idx >= 0 && idx < len(t.Elems) {
				return t.Elems[idx]
			}
		}
		return s.freshTVar("")
	default:
		return s.freshTVar("")
	}
}

func (s *checkState) checkField(e *ast.FieldExpr, sc *scope, ctx *PathContext) Type {
	tt := s.subst.Apply(s.checkExpr(e.Target, sc, ctx))
	switch t := UnwrapRefined(tt).(type) {
	case *RecordType:
		if ft, ok := t.Field(e.Field); ok {
			return ft
		}
		if t.Open {
			return s.freshTVar("")
		}
		s.bag.Error("E_UNDEFINED", e.Span, fmt.Sprintf("record %s has no field %q", t, e.Field))
		return s.freshTVar("")
	default:
		return s.freshTVar("")
	}
}

func (s *checkState) checkList(e *ast.ListExpr, sc *scope, ctx *PathContext) Type {
	if len(e.Elems) == 0 {
		return &ListType{Elem: s.freshTVar("")}
	}
	elem := s.checkExpr(e.Elems[0], sc, ctx)
	for i := 1; i < len(e.Elems); i++ {
		et := s.checkExpr(e.Elems[i], sc, ctx)
		if !isTVar(elem) && !isTVar(et) && !elem.Equal(et) {
			if promoted, perr := PromoteScalarBinary(elem, et); perr == nil {
				elem = promoted
			}
		}
	}
	return &ListType{Elem: elem}
}

func (s *checkState) checkMap(e *ast.MapExpr, sc *scope, ctx *PathContext) Type {
	if len(e.Entries) == 0 {
		return &MapType{Key: s.freshTVar("K"), Val: s.freshTVar("V")}
	}
	var keyType, valType Type
	for i, ent := range e.Entries {
		kt := s.checkExpr(ent.Key, sc, ctx)
		vt := s.checkExpr(ent.Value, sc, ctx)
		if !IsValidMapKey(kt) {
			s.bag.Error("E_TYPE_MISMATCH", ent.Key.GetSpan(), fmt.Sprintf("invalid Map key type %s (Float, Interval, Sym, and Fn are excluded)", kt))
		}
		if i == 0 {
			keyType, valType = kt, vt
		} else if !valType.Equal(vt) {
			// Heterogeneous map (e.g. buckingham_pi(#{ T: 1.0[s], g: 9.81[m/s^2] })): widen value to fresh var.
			if _, ok1 := valType.(*QtyType); ok1 {
				valType = s.freshTVar("V")
			} else if _, ok2 := vt.(*QtyType); ok2 {
				valType = s.freshTVar("V")
			} else if promoted, perr := PromoteScalarBinary(valType, vt); perr == nil {
				valType = promoted
			} else {
				valType = s.freshTVar("V")
			}
		}
	}
	return &MapType{Key: keyType, Val: valType}
}

func (s *checkState) checkRecord(e *ast.RecordExpr, sc *scope, ctx *PathContext) Type {
	fields := make([]RecordField, len(e.Fields))
	for i, f := range e.Fields {
		var ft Type
		if f.Value != nil {
			ft = s.checkExpr(f.Value, sc, ctx)
		} else if b, ok := sc.lookup(f.Name); ok {
			ft = b.Type
		} else {
			s.bag.Error("E_UNDEFINED", f.Span, fmt.Sprintf("undefined variable %q in record shorthand", f.Name))
			ft = s.freshTVar("")
		}
		fields[i] = RecordField{Name: f.Name, Type: ft}
	}
	if e.TypeName != "" {
		if def, ok := s.typeDefs[e.TypeName]; ok {
			return def
		}
	}
	return &RecordType{Fields: fields, Open: false}
}

func (s *checkState) checkIf(e *ast.IfExpr, sc *scope, ctx *PathContext) Type {
	ct := s.subst.Apply(s.checkExpr(e.Cond, sc, ctx))
	if IsTriBool(ct) {
		s.bag.Add(diag.Diagnostic{
			Code:     "E_INTERVAL_COERCE",
			Severity: "error",
			Span:     e.Cond.GetSpan(),
			Message:  "cannot silently coerce TriBool (interval comparison) to Bool in `if` condition",
			Expected: "Bool",
			Actual:   "TriBool",
			Hint:     "match on TriBool or compare explicit lo(iv)/hi(iv) bounds",
		})
	} else if !IsBool(ct) && !isTVar(ct) {
		s.bag.Error("E_TYPE_MISMATCH", e.Cond.GetSpan(), fmt.Sprintf("if condition must be Bool, got %s", ct))
	}

	condProp := astToProp(e.Cond)
	thenCtx := ctx.Clone()
	thenCtx.Assume(condProp)
	thenType := s.checkBlock(e.Then, sc, thenCtx)

	if e.Else == nil {
		ctx.HavocAbstract(collectMutatedVarsExcluding(e.Then, nil, s.fnMutates))
		return TyUnit
	}
	elseCtx := ctx.Clone()
	if np := negatePropSimple(condProp); np != nil {
		elseCtx.Assume(np)
	}
	var elseType Type
	switch el := e.Else.(type) {
	case *ast.Block:
		elseType = s.checkBlock(el, sc, elseCtx)
	case *ast.IfExpr:
		elseType = s.checkIf(el, sc, elseCtx)
	default:
		elseType = s.checkExpr(el, sc, elseCtx)
	}
	// Propagate mutations from either branch out into the caller's PathContext.
	muts := collectMutatedVarsExcluding(e.Then, nil, s.fnMutates)
	for k := range collectMutatedVarsExpr(e.Else, s.fnMutates) {
		muts[k] = true
	}
	ctx.HavocAbstract(muts)

	if IsNever(thenType) {
		return elseType
	}
	if IsNever(elseType) {
		return thenType
	}
	if promoted, perr := PromoteScalarBinary(thenType, elseType); perr == nil {
		return promoted
	}
	if _, perr := CheckAssignable(thenType, elseType, s.subst); perr == nil {
		return thenType
	}
	if _, perr := CheckAssignable(elseType, thenType, s.subst); perr == nil {
		return elseType
	}
	s.bag.Error("E_TYPE_MISMATCH", e.Span, fmt.Sprintf("if branches have incompatible types %s and %s", thenType, elseType))
	return thenType
}

func (s *checkState) checkMatch(e *ast.MatchExpr, sc *scope, ctx *PathContext) Type {
	targetType := s.subst.Apply(s.checkExpr(e.Target, sc, ctx))
	var resType Type
	hasCatchAll := false
	var unguardedPats []ast.Pattern
	allMutated := make(map[string]bool)

	for _, arm := range e.Arms {
		if hasCatchAll {
			s.bag.Error("E_MATCH_UNREACHABLE", arm.Pattern.GetSpan(), "unreachable match arm after catch-all pattern")
		}
		armScope := newScope(sc)
		armCtx := ctx.Clone()
		bound := make(map[string]bool)
		s.bindPatternCtx(arm.Pattern, targetType, armScope, armCtx, bound)
		if arm.Guard != nil {
			gt := s.checkExpr(arm.Guard, armScope, armCtx)
			if IsTriBool(gt) {
				s.bag.Error("E_INTERVAL_COERCE", arm.Guard.GetSpan(), "match guard cannot silently coerce TriBool to Bool")
			}
			for mv := range collectMutatedVarsExpr(arm.Guard, s.fnMutates) {
				if !bound[mv] {
					allMutated[mv] = true
				}
			}
		} else {
			if patIsCatchAll(arm.Pattern) {
				hasCatchAll = true
			}
			unguardedPats = append(unguardedPats, arm.Pattern)
		}
		at := s.checkExpr(arm.Body, armScope, armCtx)
		for mv := range collectMutatedVarsExpr(arm.Body, s.fnMutates) {
			if !bound[mv] {
				allMutated[mv] = true
			}
		}
		if resType == nil || IsNever(resType) {
			resType = at
		} else if !IsNever(at) {
			if promoted, perr := PromoteScalarBinary(resType, at); perr == nil {
				resType = promoted
			} else if _, perr := CheckAssignable(resType, at, s.subst); perr == nil {
				// keep resType
			} else if _, perr := CheckAssignable(at, resType, s.subst); perr == nil {
				resType = at
			} else {
				s.bag.Error("E_TYPE_MISMATCH", arm.Body.GetSpan(), fmt.Sprintf("match arm type %s is incompatible with previous arm type %s", at, resType))
			}
		}
	}
	ctx.HavocAbstract(allMutated)

	// Recursive exhaustiveness check for ADTs, Option, Result, Bool, TriBool.
	if !hasCatchAll {
		missing := s.missingPatterns(unguardedPats, UnwrapRefined(targetType))
		if len(missing) > 0 {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_MATCH_NONEXHAUSTIVE",
				Severity: "error",
				Span:     e.Span,
				Message:  fmt.Sprintf("non-exhaustive match on %s: missing pattern(s) %s", targetType, strings.Join(missing, ", ")),
				Hint:     "add arms for the missing pattern(s) or a wildcard `_` arm",
			})
		}
	}

	if resType == nil {
		return TyUnit
	}
	return resType
}

func flattenOrPats(pats []ast.Pattern) []ast.Pattern {
	var out []ast.Pattern
	for _, p := range pats {
		if op, ok := p.(*ast.OrPat); ok {
			out = append(out, flattenOrPats(op.Alts)...)
		} else if p != nil {
			out = append(out, p)
		}
	}
	return out
}

func (s *checkState) missingPatterns(pats []ast.Pattern, target Type) []string {
	flat := flattenOrPats(pats)
	for _, p := range flat {
		if patIsCatchAll(p) {
			return nil
		}
	}
	target = s.subst.Apply(UnwrapRefined(target))
	switch tt := target.(type) {
	case *PrimType:
		switch tt.Kind {
		case KindBool:
			var hasTrue, hasFalse bool
			for _, p := range flat {
				if lp, ok := p.(*ast.LitPat); ok {
					if bl, ok := lp.Value.(*ast.BoolLit); ok {
						if bl.Value {
							hasTrue = true
						} else {
							hasFalse = true
						}
					}
				}
			}
			var missing []string
			if !hasTrue {
				missing = append(missing, "true")
			}
			if !hasFalse {
				missing = append(missing, "false")
			}
			return missing
		case KindTriBool:
			var hasTrue, hasFalse, hasUnknown bool
			for _, p := range flat {
				switch pt := p.(type) {
				case *ast.LitPat:
					if bl, ok := pt.Value.(*ast.BoolLit); ok {
						if bl.Value {
							hasTrue = true
						} else {
							hasFalse = true
						}
					} else if sl, ok := pt.Value.(*ast.StatusLit); ok && strings.EqualFold(string(sl.Value), "UNKNOWN") {
						hasUnknown = true
					}
				case *ast.IdentPat:
					if strings.EqualFold(pt.Name, "unknown") {
						hasUnknown = true
					}
				case *ast.VariantPat:
					if strings.EqualFold(pt.Name, "unknown") {
						hasUnknown = true
					}
				}
			}
			var missing []string
			if !hasTrue {
				missing = append(missing, "true")
			}
			if !hasFalse {
				missing = append(missing, "false")
			}
			if !hasUnknown {
				missing = append(missing, "unknown")
			}
			return missing
		}
	case *OptionType:
		return s.missingOptionPatterns(flat, tt.Elem)
	case *ResultType:
		return s.missingResultPatterns(flat, tt.Ok, tt.Err)
	case *ADTType:
		if tt.Name == "Option" && len(tt.TypeArgs) == 1 {
			return s.missingOptionPatterns(flat, tt.TypeArgs[0])
		}
		if tt.Name == "Result" && len(tt.TypeArgs) == 2 {
			return s.missingResultPatterns(flat, tt.TypeArgs[0], tt.TypeArgs[1])
		}
		tSubst := Subst{}
		if origADT, ok := s.adts[tt.Name]; ok && len(origADT.TypeArgs) == len(tt.TypeArgs) {
			for i, orig := range origADT.TypeArgs {
				if tv, ok := orig.(*TypeVar); ok {
					tSubst[tv.ID] = tt.TypeArgs[i]
				}
			}
		}
		var missing []string
		for _, v := range tt.Variants {
			var subPats []ast.Pattern
			covered := false
			for _, p := range flat {
				switch pt := p.(type) {
				case *ast.VariantPat:
					if pt.Name == v.Name {
						covered = true
						if len(v.Tuple) == 1 && len(pt.Args) == 1 {
							subPats = append(subPats, pt.Args[0])
						}
					}
				case *ast.RecordPat:
					if pt.Name == v.Name {
						covered = true
					}
				case *ast.IdentPat:
					if pt.Name == v.Name {
						covered = true
					}
				}
			}
			if !covered {
				missing = append(missing, v.Name)
			} else if len(v.Tuple) == 1 && len(subPats) > 0 {
				innerMiss := s.missingPatterns(subPats, tSubst.Apply(v.Tuple[0]))
				for _, im := range innerMiss {
					missing = append(missing, fmt.Sprintf("%s(%s)", v.Name, im))
				}
			}
		}
		return missing
	}
	return nil
}

func (s *checkState) missingOptionPatterns(flat []ast.Pattern, elem Type) []string {
	var hasNone, hasSome bool
	var someSubs []ast.Pattern
	for _, p := range flat {
		switch pt := p.(type) {
		case *ast.IdentPat:
			if pt.Name == "None" {
				hasNone = true
			}
		case *ast.VariantPat:
			if pt.Name == "None" {
				hasNone = true
			} else if pt.Name == "Some" {
				hasSome = true
				if len(pt.Args) == 1 {
					someSubs = append(someSubs, pt.Args[0])
				}
			}
		}
	}
	var missing []string
	if !hasSome {
		missing = append(missing, "Some")
	} else if len(someSubs) > 0 {
		for _, im := range s.missingPatterns(someSubs, elem) {
			missing = append(missing, fmt.Sprintf("Some(%s)", im))
		}
	}
	if !hasNone {
		missing = append(missing, "None")
	}
	return missing
}

func (s *checkState) missingResultPatterns(flat []ast.Pattern, okType, errType Type) []string {
	var hasOk, hasErr bool
	var okSubs, errSubs []ast.Pattern
	for _, p := range flat {
		if pt, ok := p.(*ast.VariantPat); ok {
			if pt.Name == "Ok" {
				hasOk = true
				if len(pt.Args) == 1 {
					okSubs = append(okSubs, pt.Args[0])
				}
			} else if pt.Name == "Err" {
				hasErr = true
				if len(pt.Args) == 1 {
					errSubs = append(errSubs, pt.Args[0])
				}
			}
		}
	}
	var missing []string
	if !hasOk {
		missing = append(missing, "Ok")
	} else if len(okSubs) > 0 {
		for _, im := range s.missingPatterns(okSubs, okType) {
			missing = append(missing, fmt.Sprintf("Ok(%s)", im))
		}
	}
	if !hasErr {
		missing = append(missing, "Err")
	} else if len(errSubs) > 0 {
		for _, im := range s.missingPatterns(errSubs, errType) {
			missing = append(missing, fmt.Sprintf("Err(%s)", im))
		}
	}
	return missing
}

func (s *checkState) bindPatternCtx(p ast.Pattern, expected Type, sc *scope, ctx *PathContext, bound map[string]bool) {
	if p == nil {
		return
	}
	expected = s.subst.Apply(expected)
	switch pt := p.(type) {
	case *ast.WildcardPat, *ast.LitPat:
		return
	case *ast.IdentPat:
		if _, isCtor := s.ctors[pt.Name]; isCtor {
			return
		}
		sc.define(pt.Name, expected, false, false)
		bound[pt.Name] = true
		if ctx != nil {
			ctx.Havoc(map[string]bool{pt.Name: true})
			ctx.SetIntVar(pt.Name, s.isIntType(expected))
		}
	case *ast.TuplePat:
		if tt, ok := UnwrapRefined(expected).(*TupleType); ok && len(tt.Elems) == len(pt.Elems) {
			for i, el := range pt.Elems {
				s.bindPatternCtx(el, tt.Elems[i], sc, ctx, bound)
			}
			return
		}
		for _, el := range pt.Elems {
			s.bindPatternCtx(el, s.freshTVar(""), sc, ctx, bound)
		}
	case *ast.ListPat:
		var elem Type = s.freshTVar("")
		if lt, ok := UnwrapRefined(expected).(*ListType); ok {
			elem = lt.Elem
		}
		for _, el := range pt.Elems {
			s.bindPatternCtx(el, elem, sc, ctx, bound)
		}
		if pt.HasRest && pt.Rest != "" {
			sc.define(pt.Rest, &ListType{Elem: elem}, false, false)
			bound[pt.Rest] = true
			if ctx != nil {
				ctx.Havoc(map[string]bool{pt.Rest: true})
				ctx.SetIntVar(pt.Rest, false)
			}
		}
	case *ast.VariantPat:
		if opt, ok := UnwrapRefined(expected).(*OptionType); ok && pt.Name == "Some" && len(pt.Args) == 1 {
			s.bindPatternCtx(pt.Args[0], opt.Elem, sc, ctx, bound)
			return
		}
		if res, ok := UnwrapRefined(expected).(*ResultType); ok && len(pt.Args) == 1 {
			if pt.Name == "Ok" {
				s.bindPatternCtx(pt.Args[0], res.Ok, sc, ctx, bound)
				return
			}
			if pt.Name == "Err" {
				s.bindPatternCtx(pt.Args[0], res.Err, sc, ctx, bound)
				return
			}
		}
		if ci, ok := s.ctors[pt.Name]; ok {
			tSubst := Subst{}
			if adt, ok := UnwrapRefined(expected).(*ADTType); ok && adt.Name == ci.ADT.Name && len(adt.TypeArgs) == len(ci.ADT.TypeArgs) {
				for i, orig := range ci.ADT.TypeArgs {
					if tv, ok := orig.(*TypeVar); ok {
						tSubst[tv.ID] = adt.TypeArgs[i]
					}
				}
			}
			for i, arg := range pt.Args {
				var at Type = s.freshTVar("")
				if i < len(ci.Variant.Tuple) {
					at = tSubst.Apply(ci.Variant.Tuple[i])
				}
				s.bindPatternCtx(arg, at, sc, ctx, bound)
			}
			return
		}
		for _, arg := range pt.Args {
			s.bindPatternCtx(arg, s.freshTVar(""), sc, ctx, bound)
		}
	case *ast.RecordPat:
		for _, f := range pt.Fields {
			if f.Pattern != nil {
				s.bindPatternCtx(f.Pattern, s.freshTVar(""), sc, ctx, bound)
			} else {
				sc.define(f.Name, s.freshTVar(""), false, false)
				bound[f.Name] = true
				if ctx != nil {
					ctx.Havoc(map[string]bool{f.Name: true})
					ctx.SetIntVar(f.Name, false)
				}
			}
		}
	case *ast.OrPat:
		for _, alt := range pt.Alts {
			s.bindPatternCtx(alt, expected, sc, ctx, bound)
		}
	}
}

func patIsCatchAll(p ast.Pattern) bool {
	switch pt := p.(type) {
	case *ast.WildcardPat:
		return true
	case *ast.IdentPat:
		// Zero-arg variant constructors and TriBool `unknown` aren't catch-all; variable bindings are.
		return pt.Name != "None" && pt.Name != "True" && pt.Name != "False" &&
			!strings.EqualFold(pt.Name, "unknown") &&
			(len(pt.Name) == 0 || pt.Name[0] < 'A' || pt.Name[0] > 'Z')
	case *ast.OrPat:
		for _, alt := range pt.Alts {
			if patIsCatchAll(alt) {
				return true
			}
		}
	}
	return false
}

func collectCoveredVariants(p ast.Pattern, out map[string]bool) {
	switch pt := p.(type) {
	case *ast.VariantPat:
		out[pt.Name] = true
	case *ast.RecordPat:
		out[pt.Name] = true
	case *ast.IdentPat:
		out[pt.Name] = true
	case *ast.OrPat:
		for _, alt := range pt.Alts {
			collectCoveredVariants(alt, out)
		}
	}
}

func (s *checkState) checkLambda(e *ast.LambdaExpr, sc *scope, ctx *PathContext) Type {
	sub := newScope(sc)
	lamCtx := ctx.Clone()
	params := make([]Type, len(e.Params))
	paramSet := make(map[string]bool, len(e.Params))
	for i, p := range e.Params {
		if p.Type != nil {
			params[i] = s.resolveTypeExpr(p.Type)
		} else {
			params[i] = s.freshTVar(p.Name)
		}
		sub.define(p.Name, params[i], false, false)
		paramSet[p.Name] = true
		lamCtx.Havoc(map[string]bool{p.Name: true})
		lamCtx.SetIntVar(p.Name, s.isIntType(params[i]))
	}
	// Record variables mutated when this closure is invoked.
	muts := collectMutatedVarsExprExcluding(e.Body, paramSet, s.fnMutates)
	if len(muts) > 0 {
		s.nodeMutates[e] = muts
		lamCtx.Havoc(muts)
	}
	if capName := findCapturedMutVarExpr(e.Body, paramSet, sc, s.fnMutates, s.fnCapturesMut); capName != "" {
		s.nodeCapturesMut[e] = capName
	}
	bodyType := s.checkExpr(e.Body, sub, lamCtx)
	ret := bodyType
	if e.ReturnType != nil {
		ret = s.resolveTypeExpr(e.ReturnType)
		s.checkAssignableAndEmitVCs(e.Span, VCRefinement, lamCtx, ret, bodyType, e.Body)
	}
	return &FnType{Params: params, Ret: ret}
}

func (s *checkState) checkQuant(e *ast.QuantExpr, sc *scope, ctx *PathContext) Type {
	s.checkExpr(e.Domain, sc, ctx)
	sub := newScope(sc)
	sub.define(e.Var, TyInt, false, false)
	qCtx := ctx.Clone()
	qCtx.Havoc(map[string]bool{e.Var: true})
	qCtx.SetIntVar(e.Var, true)
	s.checkExpr(e.Body, sub, qCtx)
	return TyBool
}

func (s *checkState) checkMech(e *ast.MechExpr, sc *scope, ctx *PathContext) Type {
	if e.Coords != nil {
		s.checkExpr(e.Coords, sc, ctx)
	}
	if e.Momenta != nil {
		s.checkExpr(e.Momenta, sc, ctx)
	}
	if e.Body != nil {
		s.checkBlock(e.Body, sc, ctx)
	}
	return TySym
}

func (s *checkState) checkReason(e *ast.ReasonExpr, sc *scope, ctx *PathContext) Type {
	if e.ForVar != "" && e.ForRange != nil {
		s.checkExpr(e.ForRange, sc, ctx)
		sub := newScope(sc)
		sub.define(e.ForVar, TyInt, false, false)
		s.checkExpr(e.Goal, sub, ctx.Clone())
	} else {
		gt := s.checkExpr(e.Goal, sc, ctx)
		if IsTriBool(gt) {
			s.bag.Error("E_INTERVAL_COERCE", e.Goal.GetSpan(), fmt.Sprintf("%s goal cannot silently coerce TriBool to Bool", e.Kind))
		}
	}
	if e.Kind == "prove" || e.Kind == "certify" {
		goal := astToProp(e.Goal)
		vc := s.nextVC(e.Span, VCKind(e.Kind), ctx, goal, ast.PrintNode(e.Goal), e.Strategy, e.Kind == "prove" && s.opts.Strict)
		if e.Kind == "prove" {
			vc.Strict = true
		}
		s.dischargeAndRecord(vc)
	}
	return proveResultType
}

func (s *checkState) checkSolve(e *ast.SolveExpr, sc *scope, ctx *PathContext) Type {
	sub := newScope(sc)
	for _, st := range e.Stmts {
		switch st.Kind {
		case "vars":
			for _, name := range st.Names {
				sub.define(name, TyBool, false, false)
			}
		case "var":
			if st.Domain != nil {
				s.checkExpr(st.Domain, sub, ctx)
			}
			sub.define(st.VarName, TyInt, false, false)
		}
	}
	if e.Formula != nil {
		s.checkExpr(e.Formula, sub, ctx)
	}
	if e.Kind == "csp" {
		return cspResultType
	}
	return satResultType
}

func (s *checkState) checkSimulate(e *ast.SimulateExpr, sc *scope, ctx *PathContext) Type {
	s.checkExpr(e.System, sc, ctx)
	for _, f := range e.Fields {
		if f.Value != nil {
			s.checkExpr(f.Value, sc, ctx)
		}
	}
	return simResultType
}

// --- Refinement & VC Translation Helpers ---

func (s *checkState) checkAssignableAndEmitVCs(span diag.Span, kind VCKind, ctx *PathContext, expected, actual Type, valExpr ast.Expr) {
	s.checkAssignableAndEmitVCsWithSubst(span, kind, ctx, expected, actual, valExpr, s.subst)
}

func (s *checkState) checkAssignableAndEmitVCsWithSubst(span diag.Span, kind VCKind, ctx *PathContext, expected, actual Type, valExpr ast.Expr, subst Subst) {
	obs, perr := CheckAssignableAll(expected, actual, subst)
	if perr != nil {
		s.emitPromoErr(span, perr, expected, actual)
		return
	}
	for _, ob := range obs {
		s.emitRefinementVCAtPath(span, kind, ctx, ob.Ref, valExpr, ob.Path)
	}
}

func (s *checkState) emitRefinementVCAtPath(span diag.Span, kind VCKind, ctx *PathContext, ref *RefinedType, valExpr ast.Expr, path []RefPathStep) {
	if len(path) == 0 {
		s.emitRefinementVC(span, kind, ctx, ref, valExpr)
		return
	}
	if valExpr == nil {
		s.emitRefinementVC(span, kind, ctx, ref, nil)
		return
	}
	// Unwrap single-element parenthesized expressions.
	for {
		if te, ok := valExpr.(*ast.TupleExpr); ok && len(te.Elems) == 1 {
			valExpr = te.Elems[0]
			continue
		}
		break
	}
	step := path[0]
	rest := path[1:]
	switch step.Kind {
	case "tuple":
		if te, ok := valExpr.(*ast.TupleExpr); ok && step.Index >= 0 && step.Index < len(te.Elems) {
			s.emitRefinementVCAtPath(te.Elems[step.Index].GetSpan(), kind, ctx, ref, te.Elems[step.Index], rest)
			return
		}
	case "field":
		if re, ok := valExpr.(*ast.RecordExpr); ok {
			for _, f := range re.Fields {
				if f.Name == step.Field {
					if f.Value != nil {
						s.emitRefinementVCAtPath(f.Value.GetSpan(), kind, ctx, ref, f.Value, rest)
					} else {
						s.emitRefinementVCAtPath(f.Span, kind, ctx, ref, &ast.IdentExpr{Name: f.Name, Span: f.Span}, rest)
					}
					return
				}
			}
		}
	case "list":
		if le, ok := valExpr.(*ast.ListExpr); ok {
			for _, el := range le.Elems {
				s.emitRefinementVCAtPath(el.GetSpan(), kind, ctx, ref, el, rest)
			}
			return
		}
	case "mapkey":
		if me, ok := valExpr.(*ast.MapExpr); ok {
			for _, ent := range me.Entries {
				s.emitRefinementVCAtPath(ent.Key.GetSpan(), kind, ctx, ref, ent.Key, rest)
			}
			return
		}
	case "mapval":
		if me, ok := valExpr.(*ast.MapExpr); ok {
			for _, ent := range me.Entries {
				s.emitRefinementVCAtPath(ent.Value.GetSpan(), kind, ctx, ref, ent.Value, rest)
			}
			return
		}
	case "some", "ok", "err":
		if ce, ok := valExpr.(*ast.CallExpr); ok && len(ce.Args) == 1 {
			if id, isID := ce.Callee.(*ast.IdentExpr); isID && strings.EqualFold(id.Name, step.Kind) {
				s.emitRefinementVCAtPath(ce.Args[0].GetSpan(), kind, ctx, ref, ce.Args[0], rest)
				return
			}
		}
	}
	// Unable to destructure valExpr (e.g. opaque var or fn type): check with fresh binder
	// so outer variables sharing ref.Binder are never captured.
	s.emitRefinementVC(span, kind, ctx, ref, nil)
}

func (s *checkState) emitRefinementVC(span diag.Span, kind VCKind, ctx *PathContext, ref *RefinedType, valExpr ast.Expr) {
	if ref == nil || ref.Pred == nil {
		return
	}
	pe, ok := ref.Pred.(ast.Expr)
	if !ok {
		return
	}
	// Unwrap single-element parenthesized expressions.
	for {
		if te, ok := valExpr.(*ast.TupleExpr); ok && len(te.Elems) == 1 {
			valExpr = te.Elems[0]
			continue
		}
		break
	}
	// For conditional expressions, check both branches under their respective path guards.
	if ie, ok := valExpr.(*ast.IfExpr); ok && ie.Else != nil {
		condProp := astToProp(ie.Cond)
		if ie.Then != nil && ie.Then.Tail != nil && len(ie.Then.Stmts) == 0 {
			thenCtx := ctx.Clone()
			thenCtx.Assume(condProp)
			s.emitRefinementVC(ie.Then.Tail.GetSpan(), kind, thenCtx, ref, ie.Then.Tail)
		} else {
			s.emitRefinementVC(span, kind, ctx, ref, nil)
		}
		elseCtx := ctx.Clone()
		if np := negatePropSimple(condProp); np != nil {
			elseCtx.Assume(np)
		}
		switch el := ie.Else.(type) {
		case *ast.Block:
			if el.Tail != nil && len(el.Stmts) == 0 {
				s.emitRefinementVC(el.Tail.GetSpan(), kind, elseCtx, ref, el.Tail)
			} else {
				s.emitRefinementVC(span, kind, elseCtx, ref, nil)
			}
		default:
			s.emitRefinementVC(el.GetSpan(), kind, elseCtx, ref, el)
		}
		return
	}

	predProp := astToProp(pe)
	if valArith, ok := astToArith(valExpr); ok {
		predProp = substPropVar(predProp, ref.Binder, valArith)
	} else {
		// Always alpha-rename the binder to a fresh temp var so non-arith RHS
		// expressions can NEVER capture an outer variable with the same name (e.g. `let v = 10`).
		tmp := s.freshTempName(ref.Binder)
		predProp = substPropVarBoth(predProp, ref.Binder, &ArithVar{Name: tmp}, &PropVar{Name: tmp})
	}
	vc := s.nextVC(span, kind, ctx, predProp, ref.String(), "auto", s.opts.Strict)
	s.dischargeAndRecord(vc)
}

func (s *checkState) assumeEquality(ctx *PathContext, name string, val ast.Expr) {
	s.rebindAssumeEquality(ctx, name, val, nil)
}

func isTVar(t Type) bool {
	_, ok := t.(*TypeVar)
	return ok
}

func isConstZeroExpr(e ast.Expr) bool {
	if e == nil {
		return false
	}
	if r, ok := evalConstArithRat(e); ok && r.Sign() == 0 {
		return true
	}
	switch t := e.(type) {
	case *ast.FloatLit:
		raw := strings.ReplaceAll(strings.TrimSuffix(strings.TrimSuffix(t.Raw, "f"), "F"), "_", "")
		v, err := strconv.ParseFloat(raw, 64)
		return err == nil && v == 0
	case *ast.QtyLit:
		return isConstZeroExpr(t.Value)
	case *ast.UnaryExpr:
		if t.Op == "-" {
			return isConstZeroExpr(t.Operand)
		}
	case *ast.TupleExpr:
		if len(t.Elems) == 1 {
			return isConstZeroExpr(t.Elems[0])
		}
	case *ast.CallExpr:
		if id, ok := t.Callee.(*ast.IdentExpr); ok {
			switch id.Name {
			case "interval":
				if len(t.Args) == 1 {
					return isConstZeroExpr(t.Args[0])
				}
				if len(t.Args) >= 2 {
					return isConstZeroExpr(t.Args[0]) && isConstZeroExpr(t.Args[1])
				}
			case "interval_from_float":
				if len(t.Args) == 1 {
					return isConstZeroExpr(t.Args[0])
				}
			}
		}
	}
	return false
}

func evalConstArithRat(e ast.Expr) (*big.Rat, bool) {
	if e == nil {
		return nil, false
	}
	switch t := e.(type) {
	case *ast.IntLit:
		raw := strings.ReplaceAll(t.Raw, "_", "")
		n, ok := new(big.Int).SetString(raw, 0)
		if !ok {
			return nil, false
		}
		return new(big.Rat).SetInt(n), true
	case *ast.DecLit:
		r, ok := new(big.Rat).SetString(strings.ReplaceAll(t.Raw, "_", ""))
		return r, ok
	case *ast.QtyLit:
		return evalConstArithRat(t.Value)
	case *ast.UnaryExpr:
		if t.Op == "-" {
			r, ok := evalConstArithRat(t.Operand)
			if !ok {
				return nil, false
			}
			return new(big.Rat).Neg(r), true
		}
	case *ast.BinaryExpr:
		l, ok1 := evalConstArithRat(t.Left)
		r, ok2 := evalConstArithRat(t.Right)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch t.Op {
		case "+":
			return new(big.Rat).Add(l, r), true
		case "-":
			return new(big.Rat).Sub(l, r), true
		case "*":
			return new(big.Rat).Mul(l, r), true
		case "/":
			if r.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(l, r), true
		}
	case *ast.TupleExpr:
		if len(t.Elems) == 1 {
			return evalConstArithRat(t.Elems[0])
		}
	}
	return nil, false
}

func astToProp(e ast.Expr) PropExpr {
	if e == nil {
		return &PropOpaque{Text: ""}
	}
	switch t := e.(type) {
	case *ast.BoolLit:
		return &PropBool{Val: t.Value}
	case *ast.IdentExpr:
		return &PropVar{Name: t.Name}
	case *ast.UnaryExpr:
		if t.Op == "!" {
			return &PropNot{X: astToProp(t.Operand)}
		}
	case *ast.BinaryExpr:
		switch t.Op {
		case "&&":
			return &PropAnd{A: astToProp(t.Left), B: astToProp(t.Right)}
		case "||":
			return &PropOr{A: astToProp(t.Left), B: astToProp(t.Right)}
		case "=>":
			return &PropImplies{A: astToProp(t.Left), B: astToProp(t.Right)}
		case "<=>":
			return &PropIff{A: astToProp(t.Left), B: astToProp(t.Right)}
		case "==", "!=", "<", "<=", ">", ">=":
			l, ok1 := astToArith(t.Left)
			r, ok2 := astToArith(t.Right)
			if ok1 && ok2 {
				return &PropCmp{Op: t.Op, LHS: l, RHS: r}
			}
		}
	case *ast.TupleExpr:
		if len(t.Elems) == 1 {
			return astToProp(t.Elems[0])
		}
	}
	return &PropOpaque{Text: ast.PrintNode(e)}
}

func collectExprVars(e ast.Expr, out map[string]bool) {
	if e == nil {
		return
	}
	switch t := e.(type) {
	case *ast.IdentExpr:
		out[t.Name] = true
	case *ast.UnaryExpr:
		collectExprVars(t.Operand, out)
	case *ast.BinaryExpr:
		collectExprVars(t.Left, out)
		collectExprVars(t.Right, out)
	case *ast.CallExpr:
		collectExprVars(t.Callee, out)
		for _, a := range t.Args {
			collectExprVars(a, out)
		}
	case *ast.IndexExpr:
		collectExprVars(t.Target, out)
		collectExprVars(t.Index, out)
	case *ast.FieldExpr:
		collectExprVars(t.Target, out)
	case *ast.TupleExpr:
		for _, el := range t.Elems {
			collectExprVars(el, out)
		}
	case *ast.ListExpr:
		for _, el := range t.Elems {
			collectExprVars(el, out)
		}
	case *ast.MapExpr:
		for _, ent := range t.Entries {
			collectExprVars(ent.Key, out)
			collectExprVars(ent.Value, out)
		}
	case *ast.RecordExpr:
		for _, f := range t.Fields {
			if f.Value != nil {
				collectExprVars(f.Value, out)
			} else {
				out[f.Name] = true
			}
		}
	case *ast.UnitConvExpr:
		collectExprVars(t.Expr, out)
	case *ast.QtyLit:
		collectExprVars(t.Value, out)
	}
}

func astToArith(e ast.Expr) (ArithExpr, bool) {
	if e == nil {
		return nil, false
	}
	switch t := e.(type) {
	case *ast.IntLit:
		raw := strings.ReplaceAll(t.Raw, "_", "")
		n, ok := new(big.Int).SetString(raw, 0)
		if !ok {
			return nil, false
		}
		return &ArithConst{Val: new(big.Rat).SetInt(n)}, true
	case *ast.DecLit:
		r, ok := new(big.Rat).SetString(strings.ReplaceAll(t.Raw, "_", ""))
		if !ok {
			return nil, false
		}
		return &ArithConst{Val: r}, true
	case *ast.IdentExpr:
		return &ArithVar{Name: t.Name}, true
	case *ast.UnaryExpr:
		if t.Op == "-" {
			x, ok := astToArith(t.Operand)
			if !ok {
				return nil, false
			}
			return &ArithNeg{X: x}, true
		}
	case *ast.BinaryExpr:
		switch t.Op {
		case "+", "-", "*", "/", "^":
			l, ok1 := astToArith(t.Left)
			r, ok2 := astToArith(t.Right)
			if ok1 && ok2 {
				return &ArithBin{Op: t.Op, LHS: l, RHS: r}, true
			}
		}
	case *ast.TupleExpr:
		if len(t.Elems) == 1 {
			return astToArith(t.Elems[0])
		}
	case *ast.CallExpr:
		// Treat pure calls like len(a) or f(x) as uninterpreted atoms carrying arg Deps
		// so mutating any argument var automatically havocs derived equalities.
		if id, ok := t.Callee.(*ast.IdentExpr); ok && id.Name == "rat" && len(t.Args) == 2 {
			p, ok1 := evalConstArithRat(t.Args[0])
			q, ok2 := evalConstArithRat(t.Args[1])
			if ok1 && ok2 && q.Sign() != 0 {
				return &ArithConst{Val: new(big.Rat).Quo(p, q)}, true
			}
		}
		deps := make(map[string]bool)
		collectExprVars(t, deps)
		return &ArithCall{Name: ast.PrintNode(t), Deps: deps}, true
	}
	return nil, false
}

func substPropVar(p PropExpr, name string, repl ArithExpr) PropExpr {
	return substPropVarBoth(p, name, repl, nil)
}

func substPropVarBoth(p PropExpr, name string, arithRepl ArithExpr, propRepl PropExpr) PropExpr {
	if p == nil {
		return nil
	}
	switch t := p.(type) {
	case *PropVar:
		if t.Name == name && propRepl != nil {
			return propRepl
		}
		return t
	case *PropNot:
		return &PropNot{X: substPropVarBoth(t.X, name, arithRepl, propRepl)}
	case *PropAnd:
		return &PropAnd{A: substPropVarBoth(t.A, name, arithRepl, propRepl), B: substPropVarBoth(t.B, name, arithRepl, propRepl)}
	case *PropOr:
		return &PropOr{A: substPropVarBoth(t.A, name, arithRepl, propRepl), B: substPropVarBoth(t.B, name, arithRepl, propRepl)}
	case *PropImplies:
		return &PropImplies{A: substPropVarBoth(t.A, name, arithRepl, propRepl), B: substPropVarBoth(t.B, name, arithRepl, propRepl)}
	case *PropIff:
		return &PropIff{A: substPropVarBoth(t.A, name, arithRepl, propRepl), B: substPropVarBoth(t.B, name, arithRepl, propRepl)}
	case *PropCmp:
		return &PropCmp{
			Op:  t.Op,
			LHS: substArithVar(t.LHS, name, arithRepl),
			RHS: substArithVar(t.RHS, name, arithRepl),
		}
	default:
		return p
	}
}

func substPropVars(p PropExpr, arithSubst map[string]ArithExpr, propSubst map[string]PropExpr) PropExpr {
	if p == nil {
		return nil
	}
	switch t := p.(type) {
	case *PropVar:
		if repl, ok := propSubst[t.Name]; ok && repl != nil {
			return repl
		}
		return t
	case *PropNot:
		return &PropNot{X: substPropVars(t.X, arithSubst, propSubst)}
	case *PropAnd:
		return &PropAnd{A: substPropVars(t.A, arithSubst, propSubst), B: substPropVars(t.B, arithSubst, propSubst)}
	case *PropOr:
		return &PropOr{A: substPropVars(t.A, arithSubst, propSubst), B: substPropVars(t.B, arithSubst, propSubst)}
	case *PropImplies:
		return &PropImplies{A: substPropVars(t.A, arithSubst, propSubst), B: substPropVars(t.B, arithSubst, propSubst)}
	case *PropIff:
		return &PropIff{A: substPropVars(t.A, arithSubst, propSubst), B: substPropVars(t.B, arithSubst, propSubst)}
	case *PropCmp:
		return &PropCmp{
			Op:  t.Op,
			LHS: substArithVars(t.LHS, arithSubst),
			RHS: substArithVars(t.RHS, arithSubst),
		}
	default:
		return p
	}
}

func substArithVar(a ArithExpr, name string, repl ArithExpr) ArithExpr {
	return substArithVars(a, map[string]ArithExpr{name: repl})
}

func substArithVars(a ArithExpr, repl map[string]ArithExpr) ArithExpr {
	switch t := a.(type) {
	case *ArithVar:
		if r, ok := repl[t.Name]; ok && r != nil {
			return r
		}
		return t
	case *ArithCall:
		if r, ok := repl[t.Name]; ok && r != nil {
			return r
		}
		return t
	case *ArithNeg:
		return &ArithNeg{X: substArithVars(t.X, repl)}
	case *ArithBin:
		return &ArithBin{Op: t.Op, LHS: substArithVars(t.LHS, repl), RHS: substArithVars(t.RHS, repl)}
	default:
		return a
	}
}

func negatePropSimple(p PropExpr) PropExpr {
	switch t := p.(type) {
	case *PropBool:
		return &PropBool{Val: !t.Val}
	case *PropNot:
		return t.X
	case *PropCmp:
		var neg string
		switch t.Op {
		case "<":
			neg = ">="
		case "<=":
			neg = ">"
		case ">":
			neg = "<="
		case ">=":
			neg = "<"
		case "==":
			neg = "!="
		case "!=":
			neg = "=="
		default:
			return nil
		}
		return &PropCmp{Op: neg, LHS: t.LHS, RHS: t.RHS}
	default:
		return &PropNot{X: p}
	}
}

func collectMutatedVars(b *ast.Block) map[string]bool {
	return collectMutatedVarsExcluding(b, nil, nil)
}

func collectMutatedVarsExcluding(b *ast.Block, exclude map[string]bool, fnMutates map[string]map[string]bool) map[string]bool {
	out := make(map[string]bool)
	locals := make(map[string]bool, len(exclude))
	for k, v := range exclude {
		if v {
			locals[k] = true
		}
	}
	walkMutBlock(b, locals, fnMutates, out)
	return out
}

func collectMutatedVarsExpr(e ast.Expr, fnMutates map[string]map[string]bool) map[string]bool {
	return collectMutatedVarsExprExcluding(e, nil, fnMutates)
}

func collectMutatedVarsExprExcluding(e ast.Expr, exclude map[string]bool, fnMutates map[string]map[string]bool) map[string]bool {
	out := make(map[string]bool)
	locals := make(map[string]bool, len(exclude))
	for k, v := range exclude {
		if v {
			locals[k] = true
		}
	}
	walkMutExpr(e, locals, fnMutates, out)
	return out
}

func cloneBoolSet(m map[string]bool) map[string]bool {
	out := make(map[string]bool, len(m))
	for k, v := range m {
		if v {
			out[k] = true
		}
	}
	return out
}

func walkMutBlock(blk *ast.Block, locals map[string]bool, fnMutates map[string]map[string]bool, out map[string]bool) {
	if blk == nil {
		return
	}
	sub := cloneBoolSet(locals)
	for _, st := range blk.Stmts {
		walkMutStmt(st, sub, fnMutates, out)
	}
	if blk.Tail != nil {
		walkMutExpr(blk.Tail, sub, fnMutates, out)
	}
}

func walkMutStmt(st ast.Stmt, locals map[string]bool, fnMutates map[string]map[string]bool, out map[string]bool) {
	if st == nil {
		return
	}
	switch s := st.(type) {
	case *ast.LetDecl:
		walkMutExpr(s.Value, locals, fnMutates, out)
		locals[s.Name] = true
	case *ast.ConstDecl:
		walkMutExpr(s.Value, locals, fnMutates, out)
		locals[s.Name] = true
	case *ast.AssignStmt:
		walkMutExpr(s.Value, locals, fnMutates, out)
		if id, ok := s.Target.(*ast.IdentExpr); ok {
			if !locals[id.Name] {
				out[id.Name] = true
			}
		} else {
			walkMutExpr(s.Target, locals, fnMutates, out)
		}
	case *ast.ReturnStmt:
		walkMutExpr(s.Value, locals, fnMutates, out)
	case *ast.WhileStmt:
		walkMutExpr(s.Cond, locals, fnMutates, out)
		walkMutBlock(s.Body, locals, fnMutates, out)
	case *ast.ForStmt:
		walkMutExpr(s.Iter, locals, fnMutates, out)
		sub := cloneBoolSet(locals)
		sub[s.Var] = true
		walkMutBlock(s.Body, sub, fnMutates, out)
	case *ast.ExprStmt:
		walkMutExpr(s.Expr, locals, fnMutates, out)
	case *ast.FnDecl:
		// Defining a nested function doesn't immediately execute its mutations.
		locals[s.Name] = true
	}
}

func walkMutExpr(expr ast.Expr, locals map[string]bool, fnMutates map[string]map[string]bool, out map[string]bool) {
	if expr == nil {
		return
	}
	switch e := expr.(type) {
	case *ast.Block:
		walkMutBlock(e, locals, fnMutates, out)
	case *ast.IfExpr:
		walkMutExpr(e.Cond, locals, fnMutates, out)
		walkMutBlock(e.Then, locals, fnMutates, out)
		if e.Else != nil {
			walkMutExpr(e.Else, locals, fnMutates, out)
		}
	case *ast.MatchExpr:
		walkMutExpr(e.Target, locals, fnMutates, out)
		for _, arm := range e.Arms {
			sub := cloneBoolSet(locals)
			collectPatNames(arm.Pattern, sub)
			if arm.Guard != nil {
				walkMutExpr(arm.Guard, sub, fnMutates, out)
			}
			walkMutExpr(arm.Body, sub, fnMutates, out)
		}
	case *ast.BinaryExpr:
		walkMutExpr(e.Left, locals, fnMutates, out)
		walkMutExpr(e.Right, locals, fnMutates, out)
	case *ast.UnaryExpr:
		walkMutExpr(e.Operand, locals, fnMutates, out)
	case *ast.UnitConvExpr:
		walkMutExpr(e.Expr, locals, fnMutates, out)
	case *ast.CallExpr:
		walkMutExpr(e.Callee, locals, fnMutates, out)
		if id, ok := e.Callee.(*ast.IdentExpr); ok && fnMutates != nil {
			for mv := range fnMutates[id.Name] {
				if !locals[mv] {
					out[mv] = true
				}
			}
		}
		if lam, ok := e.Callee.(*ast.LambdaExpr); ok {
			sub := cloneBoolSet(locals)
			for _, p := range lam.Params {
				sub[p.Name] = true
			}
			walkMutExpr(lam.Body, sub, fnMutates, out)
		}
		for _, arg := range e.Args {
			walkMutExpr(arg, locals, fnMutates, out)
		}
	case *ast.IndexExpr:
		walkMutExpr(e.Target, locals, fnMutates, out)
		walkMutExpr(e.Index, locals, fnMutates, out)
	case *ast.FieldExpr:
		walkMutExpr(e.Target, locals, fnMutates, out)
	case *ast.TupleExpr:
		for _, el := range e.Elems {
			walkMutExpr(el, locals, fnMutates, out)
		}
	case *ast.ListExpr:
		for _, el := range e.Elems {
			walkMutExpr(el, locals, fnMutates, out)
		}
	case *ast.MapExpr:
		for _, ent := range e.Entries {
			walkMutExpr(ent.Key, locals, fnMutates, out)
			walkMutExpr(ent.Value, locals, fnMutates, out)
		}
	case *ast.RecordExpr:
		for _, f := range e.Fields {
			walkMutExpr(f.Value, locals, fnMutates, out)
		}
	case *ast.LambdaExpr:
		// Defining a lambda does not immediately execute its mutations.
	}
}

func collectPatNames(p ast.Pattern, out map[string]bool) {
	if p == nil {
		return
	}
	switch pt := p.(type) {
	case *ast.IdentPat:
		out[pt.Name] = true
	case *ast.TuplePat:
		for _, el := range pt.Elems {
			collectPatNames(el, out)
		}
	case *ast.ListPat:
		for _, el := range pt.Elems {
			collectPatNames(el, out)
		}
		if pt.HasRest && pt.Rest != "" {
			out[pt.Rest] = true
		}
	case *ast.VariantPat:
		for _, a := range pt.Args {
			collectPatNames(a, out)
		}
	case *ast.RecordPat:
		for _, f := range pt.Fields {
			if f.Pattern != nil {
				collectPatNames(f.Pattern, out)
			} else {
				out[f.Name] = true
			}
		}
	case *ast.OrPat:
		for _, alt := range pt.Alts {
			collectPatNames(alt, out)
		}
	}
}

// --- Noether v2.0 Helpers: Mutable-Capture Guard, Bounds VCs, Tensor/FFT/PDE ---

func (s *checkState) checkParMutableCapture(builtinName string, fnArg ast.Expr, sc *scope) {
	var captured string
	switch fn := fnArg.(type) {
	case *ast.LambdaExpr:
		if c, ok := s.nodeCapturesMut[fn]; ok && c != "" {
			captured = c
		} else {
			paramSet := make(map[string]bool, len(fn.Params))
			for _, p := range fn.Params {
				paramSet[p.Name] = true
			}
			captured = findCapturedMutVarExpr(fn.Body, paramSet, sc, s.fnMutates, s.fnCapturesMut)
		}
	case *ast.IdentExpr:
		if c, ok := s.fnCapturesMut[fn.Name]; ok && c != "" {
			captured = c
		} else if muts, ok := s.fnMutates[fn.Name]; ok && len(muts) > 0 {
			for mv := range muts {
				captured = mv
				break
			}
		}
	default:
		if c := s.mutCaptureFromValue(fnArg); c != "" {
			captured = c
		} else {
			captured = findCapturedMutVarExpr(fnArg, nil, sc, s.fnMutates, s.fnCapturesMut)
		}
	}
	if captured != "" {
		s.bag.Add(diag.Diagnostic{
			Code:     "E_PAR_MUTABLE_CAPTURE",
			Severity: "error",
			Span:     fnArg.GetSpan(),
			Message:  fmt.Sprintf("closure passed to %s captures outer mutable binding %q", builtinName, captured),
			Hint:     "use an immutable `let` binding, pass state as a parameter, or use `par_reduce` instead",
		})
	}
}

func findCapturedMutVarBlock(blk *ast.Block, exclude map[string]bool, outer *scope,
	fnMutates map[string]map[string]bool, fnCapturesMut map[string]string) string {
	if blk == nil {
		return ""
	}
	locals := cloneBoolSet(exclude)
	for _, st := range blk.Stmts {
		if name := findCapturedMutVarStmt(st, locals, outer, fnMutates, fnCapturesMut); name != "" {
			return name
		}
	}
	if blk.Tail != nil {
		return findCapturedMutVarExprRec(blk.Tail, locals, outer, fnMutates, fnCapturesMut)
	}
	return ""
}

func findCapturedMutVarExpr(e ast.Expr, exclude map[string]bool, outer *scope,
	fnMutates map[string]map[string]bool, fnCapturesMut map[string]string) string {
	if e == nil {
		return ""
	}
	locals := cloneBoolSet(exclude)
	return findCapturedMutVarExprRec(e, locals, outer, fnMutates, fnCapturesMut)
}

func checkIdentMutCapture(name string, locals map[string]bool, outer *scope) string {
	if locals[name] || outer == nil {
		return ""
	}
	if b, ok := outer.lookup(name); ok && b.Mutable {
		return name
	}
	return ""
}

func findCapturedMutVarStmt(st ast.Stmt, locals map[string]bool, outer *scope,
	fnMutates map[string]map[string]bool, fnCapturesMut map[string]string) string {
	if st == nil {
		return ""
	}
	switch s := st.(type) {
	case *ast.LetDecl:
		if c := findCapturedMutVarExprRec(s.Value, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		locals[s.Name] = true
	case *ast.ConstDecl:
		if c := findCapturedMutVarExprRec(s.Value, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		locals[s.Name] = true
	case *ast.AssignStmt:
		if c := findCapturedMutVarExprRec(s.Value, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		if id, ok := s.Target.(*ast.IdentExpr); ok {
			if c := checkIdentMutCapture(id.Name, locals, outer); c != "" {
				return c
			}
		} else if c := findCapturedMutVarExprRec(s.Target, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
	case *ast.ReturnStmt:
		return findCapturedMutVarExprRec(s.Value, locals, outer, fnMutates, fnCapturesMut)
	case *ast.WhileStmt:
		if c := findCapturedMutVarExprRec(s.Cond, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		return findCapturedMutVarBlock(s.Body, locals, outer, fnMutates, fnCapturesMut)
	case *ast.ForStmt:
		if c := findCapturedMutVarExprRec(s.Iter, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		sub := cloneBoolSet(locals)
		sub[s.Var] = true
		return findCapturedMutVarBlock(s.Body, sub, outer, fnMutates, fnCapturesMut)
	case *ast.ExprStmt:
		return findCapturedMutVarExprRec(s.Expr, locals, outer, fnMutates, fnCapturesMut)
	case *ast.FnDecl:
		sub := cloneBoolSet(locals)
		sub[s.Name] = true
		for _, p := range s.Params {
			sub[p.Name] = true
		}
		if c := findCapturedMutVarBlock(s.Body, sub, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		locals[s.Name] = true
	}
	return ""
}

func findCapturedMutVarExprRec(expr ast.Expr, locals map[string]bool, outer *scope,
	fnMutates map[string]map[string]bool, fnCapturesMut map[string]string) string {
	if expr == nil {
		return ""
	}
	switch e := expr.(type) {
	case *ast.IdentExpr:
		if c := checkIdentMutCapture(e.Name, locals, outer); c != "" {
			return c
		}
		if !locals[e.Name] {
			if c, ok := fnCapturesMut[e.Name]; ok && c != "" {
				return c
			}
			if muts, ok := fnMutates[e.Name]; ok {
				for mv := range muts {
					if !locals[mv] {
						return mv
					}
				}
			}
		}
	case *ast.Block:
		return findCapturedMutVarBlock(e, locals, outer, fnMutates, fnCapturesMut)
	case *ast.IfExpr:
		if c := findCapturedMutVarExprRec(e.Cond, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		if c := findCapturedMutVarBlock(e.Then, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		return findCapturedMutVarExprRec(e.Else, locals, outer, fnMutates, fnCapturesMut)
	case *ast.MatchExpr:
		if c := findCapturedMutVarExprRec(e.Target, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		for _, arm := range e.Arms {
			sub := cloneBoolSet(locals)
			collectPatNames(arm.Pattern, sub)
			if c := findCapturedMutVarExprRec(arm.Guard, sub, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
			if c := findCapturedMutVarExprRec(arm.Body, sub, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
		}
	case *ast.BinaryExpr:
		if c := findCapturedMutVarExprRec(e.Left, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		return findCapturedMutVarExprRec(e.Right, locals, outer, fnMutates, fnCapturesMut)
	case *ast.UnaryExpr:
		return findCapturedMutVarExprRec(e.Operand, locals, outer, fnMutates, fnCapturesMut)
	case *ast.UnitConvExpr:
		return findCapturedMutVarExprRec(e.Expr, locals, outer, fnMutates, fnCapturesMut)
	case *ast.CallExpr:
		if c := findCapturedMutVarExprRec(e.Callee, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		for _, arg := range e.Args {
			if c := findCapturedMutVarExprRec(arg, locals, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
		}
	case *ast.IndexExpr:
		if c := findCapturedMutVarExprRec(e.Target, locals, outer, fnMutates, fnCapturesMut); c != "" {
			return c
		}
		return findCapturedMutVarExprRec(e.Index, locals, outer, fnMutates, fnCapturesMut)
	case *ast.FieldExpr:
		return findCapturedMutVarExprRec(e.Target, locals, outer, fnMutates, fnCapturesMut)
	case *ast.TupleExpr:
		for _, el := range e.Elems {
			if c := findCapturedMutVarExprRec(el, locals, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
		}
	case *ast.ListExpr:
		for _, el := range e.Elems {
			if c := findCapturedMutVarExprRec(el, locals, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
		}
	case *ast.MapExpr:
		for _, ent := range e.Entries {
			if c := findCapturedMutVarExprRec(ent.Key, locals, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
			if c := findCapturedMutVarExprRec(ent.Value, locals, outer, fnMutates, fnCapturesMut); c != "" {
				return c
			}
		}
	case *ast.RecordExpr:
		for _, f := range e.Fields {
			if f.Value != nil {
				if c := findCapturedMutVarExprRec(f.Value, locals, outer, fnMutates, fnCapturesMut); c != "" {
					return c
				}
			} else if c := checkIdentMutCapture(f.Name, locals, outer); c != "" {
				return c
			}
		}
	case *ast.LambdaExpr:
		sub := cloneBoolSet(locals)
		for _, p := range e.Params {
			sub[p.Name] = true
		}
		return findCapturedMutVarExprRec(e.Body, sub, outer, fnMutates, fnCapturesMut)
	}
	return ""
}

func (s *checkState) emitIndexBoundsVC(e *ast.IndexExpr, ctx *PathContext) {
	if ctx == nil {
		return
	}
	idxArith, ok := astToArith(e.Index)
	if !ok {
		return
	}
	tgtDeps := make(map[string]bool)
	collectExprVars(e.Target, tgtDeps)
	lenText := "len(" + ast.PrintNode(e.Target) + ")"
	lenAtom := &ArithCall{Name: lenText, Deps: tgtDeps}
	goal := &PropAnd{
		A: &PropCmp{Op: ">=", LHS: idxArith, RHS: &ArithConst{Val: big.NewRat(0, 1)}},
		B: &PropCmp{Op: "<", LHS: idxArith, RHS: lenAtom},
	}
	goalText := fmt.Sprintf("0 <= %s && %s < %s", ast.PrintNode(e.Index), ast.PrintNode(e.Index), lenText)
	vc := s.nextVC(e.Span, VCPartialOp, ctx, goal, goalText, "auto", s.opts.Strict)
	// Avoid spurious REFUTED counterexamples (e.g. len(results) == 0) when the target's
	// length is an unconstrained uninterpreted call atom rather than a known equality.
	hasExactLen := false
	for _, a := range ctx.Assumptions {
		if cmp, ok := a.(*PropCmp); ok && cmp.Op == "==" {
			if c, ok := cmp.LHS.(*ArithCall); ok && c.Name == lenText {
				hasExactLen = true
				break
			}
			if c, ok := cmp.RHS.(*ArithCall); ok && c.Name == lenText {
				hasExactLen = true
				break
			}
		}
	}
	if !hasExactLen {
		vc.Weakened = true
	}
	s.dischargeAndRecord(vc)
}

func extractConstIntList(e ast.Expr) ([]int, bool) {
	lst, ok := e.(*ast.ListExpr)
	if !ok {
		return nil, false
	}
	out := make([]int, len(lst.Elems))
	for i, el := range lst.Elems {
		r, rok := evalConstArithRat(el)
		if !rok || !r.IsInt() || !r.Num().IsInt64() {
			return nil, false
		}
		out[i] = int(r.Num().Int64())
	}
	return out, true
}

func inferListLiteralShape(e ast.Expr) ([]int, int, bool) {
	lst, ok := e.(*ast.ListExpr)
	if !ok {
		return nil, 0, false
	}
	if len(lst.Elems) == 0 {
		return []int{0}, 0, true
	}
	if _, nested := lst.Elems[0].(*ast.ListExpr); !nested {
		return []int{len(lst.Elems)}, len(lst.Elems), true
	}
	subShape, subCount, ok := inferListLiteralShape(lst.Elems[0])
	if !ok {
		return nil, 0, false
	}
	for i := 1; i < len(lst.Elems); i++ {
		s2, c2, ok2 := inferListLiteralShape(lst.Elems[i])
		if !ok2 || c2 != subCount || len(s2) != len(subShape) {
			return nil, 0, false
		}
		for j := range s2 {
			if s2[j] != subShape[j] {
				return nil, 0, false
			}
		}
	}
	shape := append([]int{len(lst.Elems)}, subShape...)
	return shape, len(lst.Elems) * subCount, true
}

func isPow2(n int) bool {
	return n > 0 && (n&(n-1)) == 0
}

func evalConstFloat(e ast.Expr) (float64, bool) {
	if e == nil {
		return 0, false
	}
	switch t := e.(type) {
	case *ast.FloatLit:
		raw := strings.ReplaceAll(strings.TrimSuffix(strings.TrimSuffix(t.Raw, "f"), "F"), "_", "")
		v, err := strconv.ParseFloat(raw, 64)
		return v, err == nil
	case *ast.QtyLit:
		return evalConstFloat(t.Value)
	case *ast.UnaryExpr:
		if t.Op == "-" {
			v, ok := evalConstFloat(t.Operand)
			return -v, ok
		}
	}
	if r, ok := evalConstArithRat(e); ok {
		v, _ := r.Float64()
		return v, true
	}
	return 0, false
}

func mapLitFloatField(e ast.Expr, key string) (float64, bool) {
	mp, ok := e.(*ast.MapExpr)
	if !ok {
		return 0, false
	}
	for _, ent := range mp.Entries {
		if sl, ok := ent.Key.(*ast.StringLit); ok && sl.Value == key {
			return evalConstFloat(ent.Value)
		}
		if id, ok := ent.Key.(*ast.IdentExpr); ok && id.Name == key {
			return evalConstFloat(ent.Value)
		}
	}
	return 0, false
}

func mapLitStringField(e ast.Expr, key string) (string, bool) {
	mp, ok := e.(*ast.MapExpr)
	if !ok {
		return "", false
	}
	for _, ent := range mp.Entries {
		matched := false
		if sl, ok := ent.Key.(*ast.StringLit); ok && sl.Value == key {
			matched = true
		} else if id, ok := ent.Key.(*ast.IdentExpr); ok && id.Name == key {
			matched = true
		}
		if matched {
			if vs, ok := ent.Value.(*ast.StringLit); ok {
				return vs.Value, true
			}
		}
	}
	return "", false
}

// specKeyExpr returns the value expression of key in a map-literal spec.
func specKeyExpr(spec ast.Expr, key string) (ast.Expr, bool) {
	mp, ok := spec.(*ast.MapExpr)
	if !ok {
		return nil, false
	}
	for _, ent := range mp.Entries {
		if sl, ok := ent.Key.(*ast.StringLit); ok && sl.Value == key {
			return ent.Value, true
		}
		if id, ok := ent.Key.(*ast.IdentExpr); ok && id.Name == key {
			return ent.Value, true
		}
	}
	return nil, false
}

// specFloat resolves a numeric spec parameter exactly as the runtime builtin does: the first of
// keys that is present wins; when none is present the builtin default def applies. ok is false
// when the winning key is not a compile-time constant (the static check then stays silent).
func specFloat(spec ast.Expr, def float64, keys ...string) (float64, bool) {
	for _, k := range keys {
		if ex, present := specKeyExpr(spec, k); present {
			return evalConstFloat(ex)
		}
	}
	return def, true
}

// specGridN resolves the grid size exactly as the runtime builtin does: len(u0) when u0 is given
// (it must be a list literal here), else the `n` key, else the builtin default.
func specGridN(spec ast.Expr) (int, bool) {
	if ex, present := specKeyExpr(spec, "u0"); present {
		if lst, ok := ex.(*ast.ListExpr); ok {
			return len(lst.Elems), true
		}
		return 0, false
	}
	if ex, present := specKeyExpr(spec, "n"); present {
		if r, ok := evalConstArithRat(ex); ok && r.IsInt() && r.Num().IsInt64() && r.Num().Int64() < 1<<31 {
			return int(r.Num().Int64()), true
		}
		return 0, false
	}
	return pde.DefaultGridN, true
}

// specPeriodic resolves the `periodic` flag; an omitted key means the builtin default (periodic).
func specPeriodic(spec ast.Expr) (bool, bool) {
	if ex, present := specKeyExpr(spec, "periodic"); present {
		if bl, ok := ex.(*ast.BoolLit); ok {
			return bl.Value, true
		}
		return false, false
	}
	return pde.DefaultPeriodic, true
}

// checkStaticPDE1DCFL reports E_CFL_VIOLATION for a 1-D PDE call whose spec is a constant map
// literal. The CFL number and limit come from internal/pde (cfl.go) -- the SAME functions the
// runtime solvers use -- and every omitted key takes the runtime's builtin default, so `check` and
// `run` can never disagree on the number (they used to: the checker assumed a closed grid
// dx = L/(n-1) while the runtime defaults to a periodic grid dx = L/n, and the checker honoured a
// `dx` key the runtime ignores).
func (s *checkState) checkStaticPDE1DCFL(name string, spec ast.Expr) {
	if _, ok := spec.(*ast.MapExpr); !ok {
		return
	}
	n, okN := specGridN(spec)
	periodic, okP := specPeriodic(spec)
	length, okL := specFloat(spec, pde.DefaultLength, "l", "length")
	if !okN || !okP || !okL || n < 3 || length <= 0 {
		return
	}
	switch name {
	case "pde_heat_1d":
		if ex, present := specKeyExpr(spec, "scheme"); present {
			sl, ok := ex.(*ast.StringLit)
			if !ok || sl.Value != string(pde.HeatFTCS) {
				return // cn is unconditionally stable; anything else is not a constant FTCS call
			}
		}
		alpha, okA := specFloat(spec, pde.DefaultHeatAlpha, "alpha")
		dt, okD := specFloat(spec, pde.DefaultHeatDt, "dt")
		if !okA || !okD || alpha < 0 || dt <= 0 {
			return
		}
		cfl := pde.HeatFTCSCFL(alpha, dt, length, n, periodic)
		if cfl > pde.HeatFTCSLimit {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_CFL_VIOLATION",
				Severity: "error",
				Span:     spec.GetSpan(),
				Message:  fmt.Sprintf("pde_heat_1d FTCS CFL violated: alpha*dt/dx^2 = %.4g > %.4g", cfl, pde.HeatFTCSLimit),
				Hint:     "reduce dt, increase dx, or switch scheme to \"cn\"",
			})
		}
	case "pde_wave_1d":
		c, okC := specFloat(spec, pde.DefaultWaveC, "c")
		dt, okD := specFloat(spec, pde.DefaultWaveDt, "dt")
		if !okC || !okD || c < 0 || dt <= 0 {
			return
		}
		cfl := pde.WaveCFL(c, dt, length, n, periodic)
		if cfl > pde.WaveLimit {
			s.bag.Add(diag.Diagnostic{
				Code:     "E_CFL_VIOLATION",
				Severity: "error",
				Span:     spec.GetSpan(),
				Message:  fmt.Sprintf("pde_wave_1d leapfrog CFL violated: c*dt/dx = %.4g > %.4g", cfl, pde.WaveLimit),
				Hint:     "reduce dt or increase dx so c*dt/dx <= 1.0",
			})
		}
	}
}

func (s *checkState) checkStaticNS2DCFL(spec ast.Expr) {
	if _, ok := spec.(*ast.MapExpr); !ok {
		return
	}
	nu, okNu := specFloat(spec, pde.DefaultNS2DNu, "nu")
	dt, okDt := specFloat(spec, pde.DefaultNS2DDt, "dt")
	nVal, okN := specFloat(spec, float64(pde.DefaultGridN), "n")
	if !okNu || !okDt || !okN || nu < 0 || dt <= 0 || nVal < 4 || nVal != float64(int(nVal)) {
		return
	}
	// Same shared viscous number and limit as the runtime solver. The runtime applies the viscous
	// bound to every scheme (ab2_cn included), so the static check does too.
	diffCFL := pde.NS2DDiffCFL(nu, dt, int(nVal))
	if diffCFL >= pde.NS2DDiffLimit {
		s.bag.Add(diag.Diagnostic{
			Code:     "E_CFL_VIOLATION",
			Severity: "error",
			Span:     spec.GetSpan(),
			Message:  fmt.Sprintf("navier_stokes_2d diffusion CFL violated: nu*dt/dx^2 = %.4g >= %.4g", diffCFL, pde.NS2DDiffLimit),
			Hint:     "reduce dt, reduce nu, or lower n",
		})
	}
}
