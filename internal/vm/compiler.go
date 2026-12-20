package vm

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/dim"
	"noether/internal/kernel"
	"noether/internal/sym"
	"noether/internal/types"
	"noether/internal/value"
)

// Program is the compiled bytecode bundle for a Noether program (all modules in topological order).
type Program struct {
	Main        *Chunk
	Tests       []NamedChunk
	Benches     []NamedChunk
	GlobalNames []string
	GlobalMeta  []slotMeta
	DomainNodes []DomainNodeEntry
	Dims        *dim.Registry
}

// NamedChunk holds a compiled test or bench declaration body.
type NamedChunk struct {
	Name  string
	Chunk *Chunk
	Span  diag.Span
}

// DomainNodeEntry stores a raw AST node referenced by OpReason/OpTheorem/OpSolve/OpSimulate/OpMech/OpQuant.
type DomainNodeEntry struct {
	Kind string // "reason" | "theorem" | "solve" | "simulate" | "mech" | "quant"
	Node ast.Node
}

type typeHint uint8

const (
	hintNone typeHint = iota
	hintInt
	hintFloat
)

type localVar struct {
	name     string
	slot     uint16
	depth    int
	mutable  bool
	isConst  bool
	captured bool
	hint     typeHint
}

type loopCtx struct {
	startPC      int
	continuePC   int
	hasContPC    bool
	contPatches  []int
	breakPatches []int
	scopeDepth   int
	localBase    int
}

type adtVariantInfo struct {
	typeName string
	variant  ast.Variant
}

type fnCompiler struct {
	parent    *fnCompiler
	chunk     *Chunk
	locals    []localVar
	maxLocals int
	scope     int
	loops     []loopCtx
}

type compiler struct {
	opts          Options
	globalIdx     map[string]uint16
	globalNames   []string
	globalMeta    []slotMeta
	dims          *dim.Registry
	domainNodes   []DomainNodeEntry
	variants      map[string]adtVariantInfo
	zeroVariants  map[string]adtVariantInfo
	typeHints     map[ast.Node]typeHint
	tests         []NamedChunk
	benches       []NamedChunk
	cur           *fnCompiler
	inLoopStmt    bool
	runtimeChecks bool
}

// Compile compiles a typed program into a self-contained bytecode Program.
func Compile(prog *types.TypedProgram, opts Options) (*Program, error) {
	c := &compiler{
		opts:          opts,
		globalIdx:     make(map[string]uint16),
		dims:          dim.NewRegistry(),
		variants:      make(map[string]adtVariantInfo),
		zeroVariants:  make(map[string]adtVariantInfo),
		typeHints:     make(map[ast.Node]typeHint),
		runtimeChecks: opts.RuntimeContracts,
	}
	if prog != nil && prog.TypeInfo != nil {
		for node, ti := range prog.TypeInfo {
			if ti.Type == nil {
				continue
			}
			ts := ti.Type.String()
			switch ts {
			case "Int":
				c.typeHints[node] = hintInt
			case "Float":
				c.typeHints[node] = hintFloat
			}
		}
	}

	mainChunk := &Chunk{Name: "<main>"}
	c.cur = &fnCompiler{chunk: mainChunk}

	if prog == nil || prog.Graph == nil {
		mainChunk.emit(OpUnit, diag.Span{})
		mainChunk.emit(OpReturn, diag.Span{})
		return c.finish(mainChunk), nil
	}

	// Pass 1: hoist dim/unit/type/fn declarations across all modules in topological order.
	for _, path := range prog.Graph.Order {
		mod := prog.Graph.Modules[path]
		if mod == nil || mod.File == nil {
			continue
		}
		for _, item := range mod.File.Items {
			switch d := item.(type) {
			case *ast.DimDecl:
				if err := c.registerDimDecl(d); err != nil {
					return nil, err
				}
			case *ast.UnitDecl:
				if err := c.registerUnitDecl(d); err != nil {
					return nil, err
				}
			case *ast.TypeDecl:
				c.registerTypeDecl(d)
			case *ast.FnDecl:
				c.internGlobal(d.Name, false, true)
			}
		}
	}

	// Pass 2: emit hoisted ADT constructors & top-level functions, then module bodies.
	hasValue := false
	for _, path := range prog.Graph.Order {
		mod := prog.Graph.Modules[path]
		if mod == nil || mod.File == nil {
			continue
		}
		// Emit type variant constructors first so top-level let/const can use them.
		for _, item := range mod.File.Items {
			if td, ok := item.(*ast.TypeDecl); ok {
				c.emitTypeDecl(td, true)
			}
		}
		// Emit top-level functions for mutual recursion.
		for _, item := range mod.File.Items {
			if fd, ok := item.(*ast.FnDecl); ok {
				if err := c.compileFnDecl(fd, true); err != nil {
					return nil, err
				}
			}
		}
		// Emit remaining top-level items in source order.
		for _, item := range mod.File.Items {
			switch d := item.(type) {
			case *ast.ModuleDecl, *ast.ImportDecl, *ast.FnDecl, *ast.TypeDecl, *ast.DimDecl, *ast.UnitDecl:
				continue
			case *ast.TestDecl:
				ch, err := c.compileStandaloneBlock(fmt.Sprintf("test:%s", d.Name), d.Body, d.Span)
				if err != nil {
					return nil, err
				}
				c.tests = append(c.tests, NamedChunk{Name: d.Name, Chunk: ch, Span: d.Span})
			case *ast.BenchDecl:
				ch, err := c.compileStandaloneBlock(fmt.Sprintf("bench:%s", d.Name), d.Body, d.Span)
				if err != nil {
					return nil, err
				}
				c.benches = append(c.benches, NamedChunk{Name: d.Name, Chunk: ch, Span: d.Span})
			case *ast.TheoremDecl:
				if hasValue {
					c.cur.chunk.emit(OpPop, d.Span)
				}
				idx := c.addDomainNode("theorem", d)
				c.cur.chunk.emitU32(OpTheorem, idx, d.Span)
				hasValue = true
			case ast.Stmt:
				produces := c.stmtProducesValue(d)
				if produces && hasValue {
					c.cur.chunk.emit(OpPop, d.GetSpan())
					hasValue = false
				}
				if err := c.compileStmt(d, false); err != nil {
					return nil, err
				}
				if produces {
					hasValue = true
				}
			case ast.Expr:
				if hasValue {
					c.cur.chunk.emit(OpPop, d.GetSpan())
				}
				if err := c.compileExpr(d, false); err != nil {
					return nil, err
				}
				hasValue = true
			default:
				return nil, runtimeErr("E_RUNTIME_DOMAIN", item.GetSpan(), fmt.Sprintf("unhandled top-level node %T", item))
			}
		}
	}

	if !hasValue {
		mainChunk.emit(OpUnit, diag.Span{})
	}
	mainChunk.emit(OpReturn, diag.Span{})
	mainChunk.NumLocals = c.cur.maxLocals
	return c.finish(mainChunk), nil
}

func (c *compiler) finish(main *Chunk) *Program {
	return &Program{
		Main:        main,
		Tests:       c.tests,
		Benches:     c.benches,
		GlobalNames: c.globalNames,
		GlobalMeta:  c.globalMeta,
		DomainNodes: c.domainNodes,
		Dims:        c.dims,
	}
}

func (c *compiler) addDomainNode(kind string, node ast.Node) uint32 {
	idx := uint32(len(c.domainNodes))
	c.domainNodes = append(c.domainNodes, DomainNodeEntry{Kind: kind, Node: node})
	return idx
}

func (c *compiler) internGlobal(name string, mutable, isConst bool) uint16 {
	if idx, ok := c.globalIdx[name]; ok {
		return idx
	}
	idx := uint16(len(c.globalNames))
	c.globalIdx[name] = idx
	c.globalNames = append(c.globalNames, name)
	c.globalMeta = append(c.globalMeta, slotMeta{mutable: mutable, isConst: isConst, name: name})
	return idx
}

func (c *compiler) lookupGlobalOrIntern(name string) uint16 {
	if idx, ok := c.globalIdx[name]; ok {
		return idx
	}
	return c.internGlobal(name, false, true)
}

func (c *compiler) registerDimDecl(d *ast.DimDecl) error {
	if d.Dim == nil {
		_, err := c.dims.DefineCustomBase(d.Name)
		return err
	}
	dv, err := c.evalDimExprAST(d.Dim)
	if err != nil {
		return runtimeErr("E_DIM_UNKNOWN_UNIT", d.Span, err.Error())
	}
	return c.dims.DefineDim(d.Name, dv)
}

func (c *compiler) registerUnitDecl(d *ast.UnitDecl) error {
	if d.Def == nil {
		return nil
	}
	u, err := c.evalUnitExprAST(d.Def)
	if err != nil {
		return runtimeErr("E_DIM_UNKNOWN_UNIT", d.Span, err.Error())
	}
	u.Name = d.Name
	return c.dims.DefineUnit(d.Name, u)
}

func (c *compiler) registerTypeDecl(d *ast.TypeDecl) {
	for _, v := range d.Variants {
		info := adtVariantInfo{typeName: d.Name, variant: v}
		c.variants[v.Name] = info
		if !v.IsTuple && !v.IsRecord && len(v.TupleTypes) == 0 && len(v.Fields) == 0 {
			c.zeroVariants[v.Name] = info
			c.internGlobal(v.Name, false, true)
		} else if v.IsTuple || len(v.TupleTypes) > 0 {
			c.internGlobal(v.Name, false, true)
		}
	}
}

func (c *compiler) emitTypeDecl(d *ast.TypeDecl, isGlobal bool) {
	for _, v := range d.Variants {
		if !v.IsTuple && !v.IsRecord && len(v.TupleTypes) == 0 && len(v.Fields) == 0 {
			spec := d.Name + "\x00" + v.Name
			idx := c.cur.chunk.addConst(value.String(spec))
			c.cur.chunk.emitU16U16(OpADT, idx, 0, v.Span)
			if isGlobal {
				g := c.internGlobal(v.Name, false, true)
				c.cur.chunk.emitU16(OpDefGlobal, g, v.Span)
			} else {
				slot := c.defineLocal(v.Name, false, true, hintNone)
				c.cur.chunk.emitU16(OpBindLocal, slot, v.Span)
			}
		} else if v.IsTuple || len(v.TupleTypes) > 0 {
			arity := len(v.TupleTypes)
			// Compile a tiny constructor chunk: OpGetLocal 0..arity-1, OpADT, OpReturn.
			ctor := &Chunk{
				Name:      v.Name,
				NumParams: arity,
				NumLocals: arity,
				Span:      v.Span,
			}
			for i := 0; i < arity; i++ {
				ctor.emitU16(OpGetLocal, uint16(i), v.Span)
			}
			spec := d.Name + "\x00" + v.Name
			sidx := ctor.addConst(value.String(spec))
			ctor.emitU16U16(OpADT, sidx, uint16(arity), v.Span)
			ctor.emit(OpReturn, v.Span)
			childIdx := uint16(len(c.cur.chunk.Children))
			c.cur.chunk.Children = append(c.cur.chunk.Children, ctor)
			c.cur.chunk.emitU16(OpClosure, childIdx, v.Span)
			if isGlobal {
				g := c.internGlobal(v.Name, false, true)
				c.cur.chunk.emitU16(OpDefGlobal, g, v.Span)
			} else {
				slot := c.defineLocal(v.Name, false, true, hintNone)
				c.cur.chunk.emitU16(OpBindLocal, slot, v.Span)
			}
		}
	}
}

// --- Direct AST Dim/Unit resolution (zero per-eval ast.PrintNode) ---

func signedRatToBig(sr *ast.SignedRat) (*big.Rat, error) {
	if sr == nil {
		return big.NewRat(1, 1), nil
	}
	numStr := sr.Num
	denStr := sr.Den
	if denStr == "" {
		denStr = "1"
	}
	n, ok1 := new(big.Int).SetString(cleanNumRaw(numStr), 10)
	d, ok2 := new(big.Int).SetString(cleanNumRaw(denStr), 10)
	if !ok1 || !ok2 || d.Sign() == 0 {
		return nil, fmt.Errorf("invalid rational exponent")
	}
	if sr.Neg {
		n.Neg(n)
	}
	return new(big.Rat).SetFrac(n, d), nil
}

func (c *compiler) evalDimExprAST(de ast.DimExpr) (dim.Vec, error) {
	switch x := de.(type) {
	case *ast.DimAtom:
		var base dim.Vec
		if x.Name == "1" {
			base = dim.Dimensionless()
		} else {
			v, ok := c.dims.LookupDim(x.Name)
			if !ok {
				return dim.Vec{}, fmt.Errorf("unknown dimension %q", x.Name)
			}
			base = v
		}
		if x.Exp != nil {
			exp, err := signedRatToBig(x.Exp)
			if err != nil {
				return dim.Vec{}, err
			}
			return base.Scale(exp), nil
		}
		return base, nil
	case *ast.DimBinary:
		l, err := c.evalDimExprAST(x.Left)
		if err != nil {
			return dim.Vec{}, err
		}
		r, err := c.evalDimExprAST(x.Right)
		if err != nil {
			return dim.Vec{}, err
		}
		if x.Op == "*" {
			return l.Add(r), nil
		}
		return l.Sub(r), nil
	default:
		return dim.Vec{}, fmt.Errorf("unsupported dim expr %T", de)
	}
}

func ratPowInt(base *big.Rat, exp int64) *big.Rat {
	if exp == 0 {
		return big.NewRat(1, 1)
	}
	neg := exp < 0
	if neg {
		exp = -exp
	}
	num := new(big.Int).Exp(base.Num(), big.NewInt(exp), nil)
	den := new(big.Int).Exp(base.Denom(), big.NewInt(exp), nil)
	r := new(big.Rat).SetFrac(num, den)
	if neg {
		r.Inv(r)
	}
	return r
}

func (c *compiler) evalUnitExprAST(ue ast.UnitExpr) (dim.Unit, error) {
	switch x := ue.(type) {
	case *ast.UnitAtom:
		var base dim.Unit
		if x.IsNum {
			r, err := parseDecLit(x.Name)
			if err != nil {
				return dim.Unit{}, err
			}
			base = dim.Unit{Name: x.Name, Dim: dim.Dimensionless(), Scale: r.ToBigRat(), Factor: dim.ConstNone}
		} else if x.Name == "1" {
			base = dim.Unit{Name: "1", Dim: dim.Dimensionless(), Scale: big.NewRat(1, 1), Factor: dim.ConstNone}
		} else {
			u, ok := c.dims.LookupUnit(x.Name)
			if !ok {
				return dim.Unit{}, fmt.Errorf("unknown unit %q", x.Name)
			}
			base = u
		}
		if x.Exp != nil {
			exp, err := signedRatToBig(x.Exp)
			if err != nil {
				return dim.Unit{}, err
			}
			if !exp.IsInt() {
				return dim.Unit{}, fmt.Errorf("unit exponent must be an integer, got %s", exp.RatString())
			}
			ei := exp.Num().Int64()
			factor := dim.ConstNone
			if base.Factor != dim.ConstNone {
				if ei == 1 {
					factor = base.Factor
				} else if ei == -1 {
					if base.Factor == dim.ConstPi {
						factor = dim.ConstInvPi
					} else {
						factor = dim.ConstPi
					}
				} else if ei != 0 {
					return dim.Unit{}, fmt.Errorf("unsupported irrational unit factor exponent %d", ei)
				}
			}
			return dim.Unit{
				Dim:    base.Dim.Scale(exp),
				Scale:  ratPowInt(base.Scale, ei),
				Factor: factor,
			}, nil
		}
		return base, nil
	case *ast.UnitBinary:
		l, err := c.evalUnitExprAST(x.Left)
		if err != nil {
			return dim.Unit{}, err
		}
		r, err := c.evalUnitExprAST(x.Right)
		if err != nil {
			return dim.Unit{}, err
		}
		if x.Op == "*" {
			factor, err := mulConstTag(l.Factor, r.Factor)
			if err != nil {
				return dim.Unit{}, err
			}
			return dim.Unit{
				Dim:    l.Dim.Add(r.Dim),
				Scale:  new(big.Rat).Mul(l.Scale, r.Scale),
				Factor: factor,
			}, nil
		}
		factor, err := divConstTag(l.Factor, r.Factor)
		if err != nil {
			return dim.Unit{}, err
		}
		return dim.Unit{
			Dim:    l.Dim.Sub(r.Dim),
			Scale:  new(big.Rat).Quo(l.Scale, r.Scale),
			Factor: factor,
		}, nil
	default:
		return dim.Unit{}, fmt.Errorf("unsupported unit expr %T", ue)
	}
}

func formatUnitExpr(ue ast.UnitExpr) string {
	switch x := ue.(type) {
	case *ast.UnitAtom:
		if x.Exp == nil {
			return x.Name
		}
		sign := ""
		if x.Exp.Neg {
			sign = "-"
		}
		if x.Exp.Den != "" {
			return fmt.Sprintf("%s^%s%s/%s", x.Name, sign, x.Exp.Num, x.Exp.Den)
		}
		return fmt.Sprintf("%s^%s%s", x.Name, sign, x.Exp.Num)
	case *ast.UnitBinary:
		return "(" + formatUnitExpr(x.Left) + x.Op + formatUnitExpr(x.Right) + ")"
	default:
		return ""
	}
}

func mulConstTag(a, b dim.ConstTag) (dim.ConstTag, error) {
	if a == dim.ConstNone {
		return b, nil
	}
	if b == dim.ConstNone {
		return a, nil
	}
	if (a == dim.ConstPi && b == dim.ConstInvPi) || (a == dim.ConstInvPi && b == dim.ConstPi) {
		return dim.ConstNone, nil
	}
	return dim.ConstNone, fmt.Errorf("unsupported product of irrational unit factors")
}

func divConstTag(a, b dim.ConstTag) (dim.ConstTag, error) {
	if b == dim.ConstNone {
		return a, nil
	}
	if b == dim.ConstPi {
		return mulConstTag(a, dim.ConstInvPi)
	}
	return mulConstTag(a, dim.ConstPi)
}

// --- Scope / local / upvalue resolution ---

func (c *compiler) beginScope() {
	c.cur.scope++
}

func (c *compiler) endScope(span diag.Span) {
	c.cur.scope--
	closeFrom := -1
	for len(c.cur.locals) > 0 && c.cur.locals[len(c.cur.locals)-1].depth > c.cur.scope {
		lv := c.cur.locals[len(c.cur.locals)-1]
		if lv.captured {
			if closeFrom == -1 || int(lv.slot) < closeFrom {
				closeFrom = int(lv.slot)
			}
		}
		c.cur.locals = c.cur.locals[:len(c.cur.locals)-1]
	}
	if closeFrom >= 0 {
		c.cur.chunk.emitU16(OpCloseUpval, uint16(closeFrom), span)
	}
}

func (c *compiler) defineLocal(name string, mutable, isConst bool, hint typeHint) uint16 {
	// Always allocate a monotonic slot index if any parent/sibling may alias closed slots.
	slot := uint16(c.cur.maxLocals)
	if len(c.cur.locals) > 0 {
		next := c.cur.locals[len(c.cur.locals)-1].slot + 1
		if int(next) <= c.cur.maxLocals {
			slot = next
		}
	}
	if int(slot)+1 > c.cur.maxLocals {
		c.cur.maxLocals = int(slot) + 1
	}
	// Ensure LocalNames / LocalMeta slices cover slot.
	for len(c.cur.chunk.LocalNames) <= int(slot) {
		c.cur.chunk.LocalNames = append(c.cur.chunk.LocalNames, "")
		c.cur.chunk.LocalMeta = append(c.cur.chunk.LocalMeta, slotMeta{})
	}
	c.cur.chunk.LocalNames[slot] = name
	c.cur.chunk.LocalMeta[slot] = slotMeta{mutable: mutable, isConst: isConst, name: name}
	c.cur.locals = append(c.cur.locals, localVar{
		name:    name,
		slot:    slot,
		depth:   c.cur.scope,
		mutable: mutable,
		isConst: isConst,
		hint:    hint,
	})
	return slot
}

func (fc *fnCompiler) resolveLocal(name string) (int, bool) {
	for i := len(fc.locals) - 1; i >= 0; i-- {
		if fc.locals[i].name == name {
			return i, true
		}
	}
	return -1, false
}

func (fc *fnCompiler) addUpvalue(isLocal bool, idx uint16, mutable, isConst bool, name string) uint16 {
	for i, uv := range fc.chunk.Upvalues {
		if uv.IsLocal == isLocal && uv.Index == idx {
			return uint16(i)
		}
	}
	u := uint16(len(fc.chunk.Upvalues))
	fc.chunk.Upvalues = append(fc.chunk.Upvalues, UpvalDesc{
		IsLocal: isLocal,
		Index:   idx,
		Mutable: mutable,
		IsConst: isConst,
		Name:    name,
	})
	return u
}

func (fc *fnCompiler) resolveUpvalue(name string) (uint16, slotMeta, bool) {
	if fc.parent == nil {
		return 0, slotMeta{}, false
	}
	if li, ok := fc.parent.resolveLocal(name); ok {
		lv := &fc.parent.locals[li]
		lv.captured = true
		fc.parent.chunk.HasLocalUp = true
		uv := fc.addUpvalue(true, lv.slot, lv.mutable, lv.isConst, lv.name)
		return uv, slotMeta{mutable: lv.mutable, isConst: lv.isConst, name: lv.name}, true
	}
	if uvParent, meta, ok := fc.parent.resolveUpvalue(name); ok {
		uv := fc.addUpvalue(false, uvParent, meta.mutable, meta.isConst, meta.name)
		return uv, meta, true
	}
	return 0, slotMeta{}, false
}

func (c *compiler) isGlobalTopLevel() bool {
	return c.cur.parent == nil && c.cur.scope == 0
}

func (c *compiler) stmtProducesValue(s ast.Stmt) bool {
	_, ok := s.(*ast.ExprStmt)
	return ok
}

// --- Function / lambda / standalone block compilation ---

func (c *compiler) compileStandaloneBlock(name string, b *ast.Block, span diag.Span) (*Chunk, error) {
	prev := c.cur
	ch := &Chunk{Name: name, Span: span}
	c.cur = &fnCompiler{chunk: ch, scope: 1}
	if err := c.compileBlock(b, false); err != nil {
		c.cur = prev
		return nil, err
	}
	ch.emit(OpReturn, span)
	ch.NumLocals = c.cur.maxLocals
	c.cur = prev
	return ch, nil
}

func (c *compiler) compileFnDecl(d *ast.FnDecl, isGlobal bool) error {
	var localSlot uint16
	if !isGlobal {
		// Define local BEFORE compiling body so local recursive functions resolve and capture themselves.
		localSlot = c.defineLocal(d.Name, false, true, hintNone)
	}
	ch, err := c.compileFunction(d.Name, d.Params, d.Body, nil, d.Clauses, d.Span, false)
	if err != nil {
		return err
	}
	childIdx := uint16(len(c.cur.chunk.Children))
	c.cur.chunk.Children = append(c.cur.chunk.Children, ch)
	if isGlobal {
		c.cur.chunk.emitU16(OpClosure, childIdx, d.Span)
		g := c.internGlobal(d.Name, false, true)
		c.cur.chunk.emitU16(OpDefGlobal, g, d.Span)
		return nil
	}
	c.cur.chunk.emitU16(OpClosure, childIdx, d.Span)
	c.cur.chunk.emitU16(OpBindLocal, localSlot, d.Span)
	return nil
}

func (c *compiler) compileFunction(name string, params []ast.Param, blockBody *ast.Block, exprBody ast.Expr, clauses []ast.Clause, span diag.Span, isLambda bool) (*Chunk, error) {
	prev := c.cur
	ch := &Chunk{
		Name:      name,
		NumParams: len(params),
		Span:      span,
		IsLambda:  isLambda,
	}
	c.cur = &fnCompiler{
		parent: prev,
		chunk:  ch,
		scope:  1,
	}
	for _, p := range params {
		h := hintNone
		if p.Type != nil {
			if nt, ok := p.Type.(*ast.NamedType); ok {
				switch nt.Name {
				case "Int":
					h = hintInt
				case "Float":
					h = hintFloat
				}
			}
		}
		c.defineLocal(p.Name, false, false, h)
	}
	// Compile optional runtime contract clauses (requires / ensures) when enabled.
	if c.runtimeChecks && len(clauses) > 0 {
		for _, cl := range clauses {
			if cl.Kind == "requires" {
				rc, err := c.compileContractExpr("requires", cl.Expr, params, "")
				if err != nil {
					c.cur = prev
					return nil, err
				}
				ch.Requires = append(ch.Requires, rc)
			} else if cl.Kind == "ensures" {
				rc, err := c.compileContractExpr("ensures", cl.Expr, params, "result")
				if err != nil {
					c.cur = prev
					return nil, err
				}
				ch.Ensures = append(ch.Ensures, rc)
			}
		}
	}
	if blockBody != nil {
		if err := c.compileBlock(blockBody, true); err != nil {
			c.cur = prev
			return nil, err
		}
	} else if exprBody != nil {
		if err := c.compileExpr(exprBody, true); err != nil {
			c.cur = prev
			return nil, err
		}
	} else {
		ch.emit(OpUnit, span)
	}
	ch.emit(OpReturn, span)
	ch.NumLocals = c.cur.maxLocals
	c.cur = prev
	return ch, nil
}

func (c *compiler) compileContractExpr(kind string, expr ast.Expr, params []ast.Param, extraParam string) (*Chunk, error) {
	prev := c.cur
	ch := &Chunk{Name: kind, Span: expr.GetSpan()}
	c.cur = &fnCompiler{parent: prev.parent, chunk: ch, scope: 1}
	for _, p := range params {
		h := hintNone
		if p.Type != nil {
			if nt, ok := p.Type.(*ast.NamedType); ok {
				switch nt.Name {
				case "Int":
					h = hintInt
				case "Float":
					h = hintFloat
				}
			}
		}
		c.defineLocal(p.Name, false, true, h)
	}
	if extraParam != "" {
		c.defineLocal(extraParam, false, true, hintNone)
	}
	ch.NumParams = len(c.cur.locals)
	if err := c.compileExpr(expr, false); err != nil {
		c.cur = prev
		return nil, err
	}
	ch.emit(OpReturn, expr.GetSpan())
	ch.NumLocals = c.cur.maxLocals
	c.cur = prev
	return ch, nil
}

// --- Blocks & Statements ---

func (c *compiler) compileBlock(b *ast.Block, tail bool) error {
	if b == nil {
		c.cur.chunk.emit(OpUnit, diag.Span{})
		return nil
	}
	c.beginScope()
	hasVal := false
	for i, s := range b.Stmts {
		isLast := i == len(b.Stmts)-1 && b.Tail == nil
		if isLast {
			if es, ok := s.(*ast.ExprStmt); ok {
				if hasVal {
					c.cur.chunk.emit(OpPop, s.GetSpan())
				}
				if err := c.compileExpr(es.Expr, tail); err != nil {
					return err
				}
				hasVal = true
				continue
			}
		}
		produces := c.stmtProducesValue(s)
		if produces && hasVal {
			c.cur.chunk.emit(OpPop, s.GetSpan())
			hasVal = false
		}
		if err := c.compileStmt(s, isLast && tail); err != nil {
			return err
		}
		if produces {
			hasVal = true
		}
	}
	if b.Tail != nil {
		if hasVal {
			c.cur.chunk.emit(OpPop, b.Tail.GetSpan())
		}
		if err := c.compileExpr(b.Tail, tail); err != nil {
			return err
		}
		hasVal = true
	}
	if !hasVal {
		c.cur.chunk.emit(OpUnit, b.Span)
	}
	c.endScope(b.Span)
	return nil
}

func (c *compiler) compileStmt(s ast.Stmt, tail bool) error {
	switch st := s.(type) {
	case *ast.ConstDecl:
		if err := c.compileExpr(st.Value, false); err != nil {
			return err
		}
		if c.isGlobalTopLevel() {
			g := c.internGlobal(st.Name, false, true)
			c.cur.chunk.emitU16(OpDefGlobal, g, st.Span)
		} else {
			slot := c.defineLocal(st.Name, false, true, c.inferHint(st.Value))
			c.cur.chunk.emitU16(OpBindLocal, slot, st.Span)
		}
		return nil

	case *ast.LetDecl:
		if err := c.compileExpr(st.Value, false); err != nil {
			return err
		}
		if c.isGlobalTopLevel() {
			g := c.internGlobal(st.Name, st.Mutable, false)
			c.cur.chunk.emitU16(OpDefGlobal, g, st.Span)
		} else {
			slot := c.defineLocal(st.Name, st.Mutable, false, c.inferHint(st.Value))
			c.cur.chunk.emitU16(OpBindLocal, slot, st.Span)
		}
		return nil

	case *ast.SymDecl:
		var dimVec dim.Vec
		hasDim := false
		if st.Type != nil {
			if nt, ok := st.Type.(*ast.NamedType); ok && nt.Name == "Qty" && (len(nt.Args) == 1 || len(nt.Args) == 2) {
				darg := nt.Args[len(nt.Args)-1]
				if de, ok := darg.(ast.DimExpr); ok {
					if dv, err := c.evalDimExprAST(de); err == nil {
						dimVec = dv
						hasDim = true
					}
				} else if ue, ok := darg.(ast.UnitExpr); ok {
					if u, err := c.evalUnitExprAST(ue); err == nil {
						dimVec = u.Dim
						hasDim = true
					}
				}
			}
		}
		for _, name := range st.Names {
			var denv map[string]dim.Vec
			if hasDim {
				denv = map[string]dim.Vec{name: dimVec}
			}
			idx := c.cur.chunk.addConst(value.SymVal{Expr: sym.Var(name), DimEnv: denv})
			c.cur.chunk.emitU16(OpSymNew, idx, st.Span)
			if c.isGlobalTopLevel() {
				g := c.internGlobal(name, false, true)
				c.cur.chunk.emitU16(OpDefGlobal, g, st.Span)
			} else {
				slot := c.defineLocal(name, false, true, hintNone)
				c.cur.chunk.emitU16(OpBindLocal, slot, st.Span)
			}
		}
		return nil

	case *ast.FnDecl:
		return c.compileFnDecl(st, c.isGlobalTopLevel())

	case *ast.TypeDecl:
		c.registerTypeDecl(st)
		c.emitTypeDecl(st, c.isGlobalTopLevel())
		return nil

	case *ast.DimDecl:
		return c.registerDimDecl(st)

	case *ast.UnitDecl:
		return c.registerUnitDecl(st)

	case *ast.ReturnStmt:
		if st.Value == nil {
			c.cur.chunk.emit(OpUnit, st.Span)
			c.cur.chunk.emit(OpReturn, st.Span)
			return nil
		}
		if err := c.compileExpr(st.Value, true); err != nil {
			return err
		}
		c.cur.chunk.emit(OpReturn, st.Span)
		return nil

	case *ast.BreakStmt:
		if len(c.cur.loops) == 0 {
			return runtimeErr("E_PARSE_SYNTAX", st.Span, "`break` outside of loop")
		}
		lp := &c.cur.loops[len(c.cur.loops)-1]
		c.emitCloseLoopUpvals(lp.localBase, st.Span)
		patch := c.emitJump(OpJump, st.Span)
		lp.breakPatches = append(lp.breakPatches, patch)
		return nil

	case *ast.ContinueStmt:
		if len(c.cur.loops) == 0 {
			return runtimeErr("E_PARSE_SYNTAX", st.Span, "`continue` outside of loop")
		}
		lp := &c.cur.loops[len(c.cur.loops)-1]
		c.emitCloseLoopUpvals(lp.localBase, st.Span)
		if lp.hasContPC {
			c.emitLoop(lp.continuePC, st.Span)
		} else {
			patch := c.emitJump(OpJump, st.Span)
			lp.contPatches = append(lp.contPatches, patch)
		}
		return nil

	case *ast.WhileStmt:
		return c.compileWhile(st)

	case *ast.ForStmt:
		return c.compileFor(st)

	case *ast.AssignStmt:
		tgt, ok := st.Target.(*ast.IdentExpr)
		if !ok {
			return runtimeErr("E_TYPE_MISMATCH", st.Target.GetSpan(), "assignment target must be an identifier")
		}
		// Fast path: x = x + <small int16> or x = x - <small int16> for local mutable var.
		if li, found := c.cur.resolveLocal(tgt.Name); found && c.cur.locals[li].mutable && !c.cur.locals[li].isConst {
			if step, ok := matchSmallInc(tgt.Name, st.Value); ok {
				c.cur.chunk.emitU16U16(OpLoopIncI64, c.cur.locals[li].slot, uint16(step), st.Span)
				return nil
			}
		}
		if err := c.compileExpr(st.Value, false); err != nil {
			return err
		}
		if li, found := c.cur.resolveLocal(tgt.Name); found {
			c.cur.chunk.emitU16(OpSetLocal, c.cur.locals[li].slot, st.Span)
			return nil
		}
		if uv, _, found := c.cur.resolveUpvalue(tgt.Name); found {
			c.cur.chunk.emitU16(OpSetUpval, uv, st.Span)
			return nil
		}
		g := c.lookupGlobalOrIntern(tgt.Name)
		c.cur.chunk.emitU16(OpSetGlobal, g, st.Span)
		return nil

	case *ast.ExprStmt:
		return c.compileExpr(st.Expr, tail)

	default:
		value.Exhaustive(s)
		return nil
	}
}

func matchSmallInc(name string, expr ast.Expr) (int16, bool) {
	b, ok := expr.(*ast.BinaryExpr)
	if !ok || (b.Op != "+" && b.Op != "-") {
		return 0, false
	}
	id, ok1 := b.Left.(*ast.IdentExpr)
	lit, ok2 := b.Right.(*ast.IntLit)
	if !ok1 || !ok2 || id.Name != name {
		if b.Op == "+" {
			id, ok1 = b.Right.(*ast.IdentExpr)
			lit, ok2 = b.Left.(*ast.IntLit)
			if !ok1 || !ok2 || id.Name != name {
				return 0, false
			}
		} else {
			return 0, false
		}
	}
	n, err := parseIntLit(lit.Raw)
	if err != nil {
		return 0, false
	}
	i64, err := n.ToInt64()
	if err != nil {
		return 0, false
	}
	if b.Op == "-" {
		i64 = -i64
	}
	if i64 < math.MinInt16 || i64 > math.MaxInt16 {
		return 0, false
	}
	return int16(i64), true
}

func (c *compiler) emitCloseLoopUpvals(localBase int, span diag.Span) {
	closeFrom := -1
	for i := len(c.cur.locals) - 1; i >= localBase; i-- {
		if c.cur.locals[i].captured {
			if closeFrom == -1 || int(c.cur.locals[i].slot) < closeFrom {
				closeFrom = int(c.cur.locals[i].slot)
			}
		}
	}
	if closeFrom >= 0 {
		c.cur.chunk.emitU16(OpCloseUpval, uint16(closeFrom), span)
	}
}

func (c *compiler) compileWhile(st *ast.WhileStmt) error {
	startPC := len(c.cur.chunk.Code)
	c.cur.loops = append(c.cur.loops, loopCtx{
		startPC:    startPC,
		continuePC: startPC,
		hasContPC:  true,
		scopeDepth: c.cur.scope,
		localBase:  len(c.cur.locals),
	})

	// Runtime loop invariants when enabled.
	if c.runtimeChecks {
		for _, cl := range st.Clauses {
			if cl.Kind == "invariant" {
				if err := c.compileExpr(cl.Expr, false); err != nil {
					return err
				}
				okJump := c.emitJump(OpJumpIfTrue, cl.Span)
				msg := c.cur.chunk.addConst(value.String("\x00assert:loop invariant failed"))
				c.cur.chunk.emitU16(OpConst, msg, cl.Span)
				c.cur.chunk.emit(OpMatchFail, cl.Span)
				c.patchJump(okJump)
			}
		}
	}

	if err := c.compileExpr(st.Cond, false); err != nil {
		return err
	}
	exitJump := c.emitJump(OpJumpIfFalse, st.Span)
	if err := c.compileBlock(st.Body, false); err != nil {
		return err
	}
	c.cur.chunk.emit(OpPop, st.Span)
	c.emitLoop(startPC, st.Span)
	c.patchJump(exitJump)

	lp := c.cur.loops[len(c.cur.loops)-1]
	c.cur.loops = c.cur.loops[:len(c.cur.loops)-1]
	for _, p := range lp.breakPatches {
		c.patchJump(p)
	}
	return nil
}

func (c *compiler) compileFor(st *ast.ForStmt) error {
	c.beginScope()
	// Compile iterable into hidden local slot as lazy iterator.
	iterHint := hintNone
	if b, ok := st.Iter.(*ast.BinaryExpr); ok && (b.Op == ".." || b.Op == "..=") {
		iterHint = hintInt
	}
	if err := c.compileExpr(st.Iter, false); err != nil {
		return err
	}
	c.cur.chunk.emit(OpIterInit, st.Iter.GetSpan())
	iterSlot := c.defineLocal("<iter>", false, true, hintNone)
	c.cur.chunk.emitU16(OpBindLocal, iterSlot, st.Iter.GetSpan())

	loopStart := len(c.cur.chunk.Code)
	c.cur.loops = append(c.cur.loops, loopCtx{
		startPC:    loopStart,
		continuePC: loopStart,
		hasContPC:  true,
		scopeDepth: c.cur.scope,
		localBase:  len(c.cur.locals),
	})

	c.cur.chunk.emitU16(OpGetLocal, iterSlot, st.Span)
	exitJump := c.emitJump(OpIterNext, st.Span)

	// Loop variable gets a fresh scope inside the iteration body.
	c.beginScope()
	varSlot := c.defineLocal(st.Var, false, false, iterHint)
	c.cur.chunk.emitU16(OpBindLocal, varSlot, st.Span)

	if err := c.compileBlock(st.Body, false); err != nil {
		return err
	}
	c.cur.chunk.emit(OpPop, st.Span)
	c.endScope(st.Span)
	c.emitLoop(loopStart, st.Span)
	c.patchJump(exitJump)

	lp := c.cur.loops[len(c.cur.loops)-1]
	c.cur.loops = c.cur.loops[:len(c.cur.loops)-1]
	for _, p := range lp.breakPatches {
		c.patchJump(p)
	}
	c.endScope(st.Span)
	return nil
}

// --- Jumps ---

func (c *compiler) emitJump(op Op, span diag.Span) int {
	c.cur.chunk.emitU32(op, 0xFFFFFFFF, span)
	return len(c.cur.chunk.Code) - 4
}

func (c *compiler) patchJump(offset int) {
	jump := len(c.cur.chunk.Code) - offset - 4
	c.cur.chunk.patchU32(offset, uint32(jump))
}

func (c *compiler) emitLoop(loopStart int, span diag.Span) {
	c.cur.chunk.emitU32(OpLoop, 0, span)
	offset := len(c.cur.chunk.Code) - loopStart
	c.cur.chunk.patchU32(len(c.cur.chunk.Code)-4, uint32(offset))
}

// --- Type hint inference (best-effort, purely for fast-path selection) ---

func (c *compiler) inferHint(expr ast.Expr) typeHint {
	if expr == nil {
		return hintNone
	}
	if h, ok := c.typeHints[expr]; ok {
		return h
	}
	switch x := expr.(type) {
	case *ast.IntLit:
		return hintInt
	case *ast.FloatLit:
		return hintFloat
	case *ast.IdentExpr:
		if li, ok := c.cur.resolveLocal(x.Name); ok {
			return c.cur.locals[li].hint
		}
	case *ast.BinaryExpr:
		lh := c.inferHint(x.Left)
		rh := c.inferHint(x.Right)
		if lh == hintInt && rh == hintInt {
			switch x.Op {
			case "+", "-", "*", "%", "^":
				return hintInt
			}
		}
		if lh == hintFloat && rh == hintFloat {
			switch x.Op {
			case "+", "-", "*", "/", "%", "^":
				return hintFloat
			}
		}
	case *ast.UnaryExpr:
		if x.Op == "-" {
			return c.inferHint(x.Operand)
		}
	}
	return hintNone
}

// --- Expressions ---

func (c *compiler) compileExpr(expr ast.Expr, tail bool) error {
	if expr == nil {
		c.cur.chunk.emit(OpUnit, diag.Span{})
		return nil
	}
	switch x := expr.(type) {
	case *ast.IntLit:
		n, err := parseIntLit(x.Raw)
		if err != nil {
			return runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("invalid integer literal %q: %v", x.Raw, err))
		}
		idx := c.cur.chunk.addConst(value.Int(n))
		c.cur.chunk.emitU16(OpConst, idx, x.Span)
		return nil

	case *ast.DecLit:
		r, err := parseDecLit(x.Raw)
		if err != nil {
			return runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("invalid decimal literal %q: %v", x.Raw, err))
		}
		idx := c.cur.chunk.addConst(value.Rat(r))
		c.cur.chunk.emitU16(OpConst, idx, x.Span)
		return nil

	case *ast.FloatLit:
		raw := strings.TrimSuffix(strings.TrimSuffix(cleanNumRaw(x.Raw), "f"), "F")
		f, err := strconv.ParseFloat(raw, 64)
		if err != nil {
			return runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("invalid float literal %q: %v", x.Raw, err))
		}
		idx := c.cur.chunk.addConst(value.Float(f))
		c.cur.chunk.emitU16(OpConst, idx, x.Span)
		return nil

	case *ast.QtyLit:
		u, err := c.evalUnitExprAST(x.Unit)
		if err != nil {
			return runtimeErr("E_DIM_UNKNOWN_UNIT", x.Span, err.Error())
		}
		unitStr := strings.TrimSpace(formatUnitExpr(x.Unit))
		// Pre-resolve literal quantities directly into Chunk.Consts (zero per-eval scaling!).
		var magLit value.Value
		switch mv := x.Value.(type) {
		case *ast.IntLit:
			if n, err := parseIntLit(mv.Raw); err == nil {
				magLit = value.Int(n)
			}
		case *ast.DecLit:
			if r, err := parseDecLit(mv.Raw); err == nil {
				magLit = value.Rat(r)
			}
		case *ast.FloatLit:
			raw := strings.TrimSuffix(strings.TrimSuffix(cleanNumRaw(mv.Raw), "f"), "F")
			if f, err := strconv.ParseFloat(raw, 64); err == nil {
				magLit = value.Float(f)
			}
		}
		if magLit != nil {
			scaled, err := applyUnitScale(magLit, u.Scale, u.Factor, x.Span)
			if err != nil {
				return err
			}
			idx := c.cur.chunk.addConst(value.Qty(scaled, u.Dim, unitStr))
			c.cur.chunk.emitU16(OpConst, idx, x.Span)
			return nil
		}
		if err := c.compileExpr(x.Value, false); err != nil {
			return err
		}
		tmpl := value.QtyVal{Dim: u.Dim, Unit: unitStr, DisplayScale: u.Scale, DisplayFactor: u.Factor}
		idx := c.cur.chunk.addConst(tmpl)
		c.cur.chunk.emitU16(OpQtyNew, idx, x.Span)
		return nil

	case *ast.UnitConvExpr:
		u, err := c.evalUnitExprAST(x.Unit)
		if err != nil {
			return runtimeErr("E_DIM_UNKNOWN_UNIT", x.Span, err.Error())
		}
		unitStr := strings.TrimSpace(formatUnitExpr(x.Unit))
		if err := c.compileExpr(x.Expr, false); err != nil {
			return err
		}
		tmpl := value.QtyVal{Dim: u.Dim, Unit: unitStr, DisplayScale: u.Scale, DisplayFactor: u.Factor}
		idx := c.cur.chunk.addConst(tmpl)
		c.cur.chunk.emitU16(OpUnitConv, idx, x.Span)
		return nil

	case *ast.StringLit:
		idx := c.cur.chunk.addConst(value.String(x.Value))
		c.cur.chunk.emitU16(OpConst, idx, x.Span)
		return nil

	case *ast.BoolLit:
		if x.Value {
			c.cur.chunk.emit(OpTrue, x.Span)
		} else {
			c.cur.chunk.emit(OpFalse, x.Span)
		}
		return nil

	case *ast.StatusLit:
		idx := c.cur.chunk.addConst(value.Status(kernel.Status(x.Value)))
		c.cur.chunk.emitU16(OpStatus, idx, x.Span)
		return nil

	case *ast.IdentExpr:
		if li, ok := c.cur.resolveLocal(x.Name); ok {
			c.cur.chunk.emitU16(OpGetLocal, c.cur.locals[li].slot, x.Span)
			return nil
		}
		if uv, _, ok := c.cur.resolveUpvalue(x.Name); ok {
			c.cur.chunk.emitU16(OpGetUpval, uv, x.Span)
			return nil
		}
		g := c.lookupGlobalOrIntern(x.Name)
		c.cur.chunk.emitU16(OpGetGlobal, g, x.Span)
		return nil

	case *ast.UnaryExpr:
		if err := c.compileExpr(x.Operand, false); err != nil {
			return err
		}
		switch x.Op {
		case "-":
			c.cur.chunk.emit(OpNeg, x.Span)
		case "!":
			c.cur.chunk.emit(OpNot, x.Span)
		default:
			return runtimeErr("E_PARSE_SYNTAX", x.Span, fmt.Sprintf("unknown unary operator %q", x.Op))
		}
		return nil

	case *ast.BinaryExpr:
		return c.compileBinary(x)

	case *ast.CallExpr:
		if err := c.compileExpr(x.Callee, false); err != nil {
			return err
		}
		if len(x.Args) > 255 {
			return runtimeErr("E_ARITY", x.Span, "too many call arguments (>255)")
		}
		for _, a := range x.Args {
			if err := c.compileExpr(a, false); err != nil {
				return err
			}
		}
		if tail && !(c.runtimeChecks && len(c.cur.chunk.Ensures) > 0) {
			c.cur.chunk.emitU8(OpTailCall, uint8(len(x.Args)), x.Span)
		} else {
			c.cur.chunk.emitU8(OpCall, uint8(len(x.Args)), x.Span)
		}
		return nil

	case *ast.IndexExpr:
		if err := c.compileExpr(x.Target, false); err != nil {
			return err
		}
		if err := c.compileExpr(x.Index, false); err != nil {
			return err
		}
		c.cur.chunk.emit(OpIndex, x.Span)
		return nil

	case *ast.FieldExpr:
		if err := c.compileExpr(x.Target, false); err != nil {
			return err
		}
		idx := c.cur.chunk.addConst(value.String(x.Field))
		c.cur.chunk.emitU16(OpGetField, idx, x.Span)
		return nil

	case *ast.ListExpr:
		for _, el := range x.Elems {
			if err := c.compileExpr(el, false); err != nil {
				return err
			}
		}
		c.cur.chunk.emitU16(OpList, uint16(len(x.Elems)), x.Span)
		return nil

	case *ast.TupleExpr:
		if len(x.Elems) == 0 {
			c.cur.chunk.emit(OpUnit, x.Span)
			return nil
		}
		for _, el := range x.Elems {
			if err := c.compileExpr(el, false); err != nil {
				return err
			}
		}
		c.cur.chunk.emitU16(OpTuple, uint16(len(x.Elems)), x.Span)
		return nil

	case *ast.MapExpr:
		for _, ent := range x.Entries {
			if ent.BareKey {
				if sl, ok := ent.Key.(*ast.StringLit); ok {
					kidx := c.cur.chunk.addConst(value.String(sl.Value))
					c.cur.chunk.emitU16(OpConst, kidx, ent.Span)
				} else if err := c.compileExpr(ent.Key, false); err != nil {
					return err
				}
			} else if err := c.compileExpr(ent.Key, false); err != nil {
				return err
			}
			if err := c.compileExpr(ent.Value, false); err != nil {
				return err
			}
		}
		c.cur.chunk.emitU16(OpMap, uint16(len(x.Entries)), x.Span)
		return nil

	case *ast.RecordExpr:
		for _, fi := range x.Fields {
			kidx := c.cur.chunk.addConst(value.String(fi.Name))
			c.cur.chunk.emitU16(OpConst, kidx, fi.Span)
			if fi.Value == nil {
				// Shorthand field init references variable fi.Name.
				if err := c.compileExpr(&ast.IdentExpr{Name: fi.Name, Span: fi.Span}, false); err != nil {
					return err
				}
			} else {
				if err := c.compileExpr(fi.Value, false); err != nil {
					return err
				}
			}
		}
		if x.TypeName != "" {
			if info, ok := c.variants[x.TypeName]; ok && info.variant.IsRecord {
				spec := info.typeName + "\x00" + x.TypeName
				sidx := c.cur.chunk.addConst(value.String(spec))
				c.cur.chunk.emitU16U16(OpADT, sidx, uint16(0x8000|len(x.Fields)), x.Span)
				return nil
			}
		}
		tidx := c.cur.chunk.addConst(value.String(x.TypeName))
		c.cur.chunk.emitU16U16(OpRecord, tidx, uint16(len(x.Fields)), x.Span)
		return nil

	case *ast.Block:
		return c.compileBlock(x, tail)

	case *ast.IfExpr:
		if err := c.compileExpr(x.Cond, false); err != nil {
			return err
		}
		elseJump := c.emitJump(OpJumpIfFalse, x.Span)
		if err := c.compileBlock(x.Then, tail); err != nil {
			return err
		}
		endJump := c.emitJump(OpJump, x.Span)
		c.patchJump(elseJump)
		if x.Else == nil {
			c.cur.chunk.emit(OpUnit, x.Span)
		} else if b, ok := x.Else.(*ast.Block); ok {
			if err := c.compileBlock(b, tail); err != nil {
				return err
			}
		} else {
			if err := c.compileExpr(x.Else, tail); err != nil {
				return err
			}
		}
		c.patchJump(endJump)
		return nil

	case *ast.MatchExpr:
		return c.compileMatch(x, tail)

	case *ast.LambdaExpr:
		var blockBody *ast.Block
		exprBody := x.Body
		if b, ok := x.Body.(*ast.Block); ok {
			blockBody = b
			exprBody = nil
		}
		ch, err := c.compileFunction("<lambda>", x.Params, blockBody, exprBody, nil, x.Span, true)
		if err != nil {
			return err
		}
		childIdx := uint16(len(c.cur.chunk.Children))
		c.cur.chunk.Children = append(c.cur.chunk.Children, ch)
		c.cur.chunk.emitU16(OpClosure, childIdx, x.Span)
		return nil

	case *ast.ReasonExpr:
		idx := c.addDomainNode("reason", x)
		c.cur.chunk.emitU32(OpReason, idx, x.Span)
		return nil

	case *ast.SolveExpr:
		idx := c.addDomainNode("solve", x)
		c.cur.chunk.emitU32(OpSolve, idx, x.Span)
		return nil

	case *ast.SimulateExpr:
		idx := c.addDomainNode("simulate", x)
		c.cur.chunk.emitU32(OpSimulate, idx, x.Span)
		return nil

	case *ast.MechExpr:
		idx := c.addDomainNode("mech", x)
		c.cur.chunk.emitU32(OpMech, idx, x.Span)
		return nil

	case *ast.QuantExpr:
		idx := c.addDomainNode("quant", x)
		c.cur.chunk.emitU32(OpQuant, idx, x.Span)
		return nil

	default:
		value.Exhaustive(expr)
		return nil
	}
}

func (c *compiler) compileBinary(b *ast.BinaryExpr) error {
	// Short-circuit logical ops with strict Bool semantics.
	switch b.Op {
	case "&&":
		if err := c.compileExpr(b.Left, false); err != nil {
			return err
		}
		falseJump := c.emitJump(OpJumpIfFalse, b.Span)
		if err := c.compileExpr(b.Right, false); err != nil {
			return err
		}
		endJump := c.emitJump(OpJump, b.Span)
		c.patchJump(falseJump)
		c.cur.chunk.emit(OpFalse, b.Span)
		c.patchJump(endJump)
		return nil
	case "||":
		if err := c.compileExpr(b.Left, false); err != nil {
			return err
		}
		trueJump := c.emitJump(OpJumpIfTrue, b.Span)
		if err := c.compileExpr(b.Right, false); err != nil {
			return err
		}
		endJump := c.emitJump(OpJump, b.Span)
		c.patchJump(trueJump)
		c.cur.chunk.emit(OpTrue, b.Span)
		c.patchJump(endJump)
		return nil
	case "=>":
		if err := c.compileExpr(b.Left, false); err != nil {
			return err
		}
		falseJump := c.emitJump(OpJumpIfFalse, b.Span)
		if err := c.compileExpr(b.Right, false); err != nil {
			return err
		}
		endJump := c.emitJump(OpJump, b.Span)
		c.patchJump(falseJump)
		c.cur.chunk.emit(OpTrue, b.Span)
		c.patchJump(endJump)
		return nil
	case "<=>":
		if err := c.compileExpr(b.Left, false); err != nil {
			return err
		}
		if err := c.compileExpr(b.Right, false); err != nil {
			return err
		}
		c.cur.chunk.emit(OpEq, b.Span)
		return nil
	}

	lh := c.inferHint(b.Left)
	rh := c.inferHint(b.Right)
	if err := c.compileExpr(b.Left, false); err != nil {
		return err
	}
	if err := c.compileExpr(b.Right, false); err != nil {
		return err
	}

	switch b.Op {
	case "+":
		if lh == hintInt && rh == hintInt {
			c.cur.chunk.emit(OpAddI64, b.Span)
		} else if lh == hintFloat && rh == hintFloat {
			c.cur.chunk.emit(OpAddF64, b.Span)
		} else {
			c.cur.chunk.emit(OpAdd, b.Span)
		}
	case "-":
		if lh == hintInt && rh == hintInt {
			c.cur.chunk.emit(OpSubI64, b.Span)
		} else if lh == hintFloat && rh == hintFloat {
			c.cur.chunk.emit(OpSubF64, b.Span)
		} else {
			c.cur.chunk.emit(OpSub, b.Span)
		}
	case "*":
		if lh == hintInt && rh == hintInt {
			c.cur.chunk.emit(OpMulI64, b.Span)
		} else if lh == hintFloat && rh == hintFloat {
			c.cur.chunk.emit(OpMulF64, b.Span)
		} else {
			c.cur.chunk.emit(OpMul, b.Span)
		}
	case "/":
		c.cur.chunk.emit(OpDiv, b.Span)
	case "%":
		c.cur.chunk.emit(OpMod, b.Span)
	case "^":
		c.cur.chunk.emit(OpPow, b.Span)
	case "==":
		c.cur.chunk.emit(OpEq, b.Span)
	case "!=":
		c.cur.chunk.emit(OpNe, b.Span)
	case "<":
		if lh == hintInt && rh == hintInt {
			c.cur.chunk.emit(OpLtI64, b.Span)
		} else {
			c.cur.chunk.emit(OpLt, b.Span)
		}
	case "<=":
		c.cur.chunk.emit(OpLe, b.Span)
	case ">":
		c.cur.chunk.emit(OpGt, b.Span)
	case ">=":
		c.cur.chunk.emit(OpGe, b.Span)
	case "in":
		c.cur.chunk.emit(OpIn, b.Span)
	case "..":
		c.cur.chunk.emitU8(OpRange, 0, b.Span)
	case "..=":
		c.cur.chunk.emitU8(OpRange, 1, b.Span)
	default:
		return runtimeErr("E_PARSE_SYNTAX", b.Span, fmt.Sprintf("unknown binary operator %q", b.Op))
	}
	return nil
}

// --- Pattern matching compilation ---

func (c *compiler) compileMatch(m *ast.MatchExpr, tail bool) error {
	c.beginScope()
	if err := c.compileExpr(m.Target, false); err != nil {
		return err
	}
	targetSlot := c.defineLocal("<match>", false, true, hintNone)
	c.cur.chunk.emitU16(OpBindLocal, targetSlot, m.Span)

	var endJumps []int
	for _, arm := range m.Arms {
		c.beginScope()
		failJumps, err := c.compilePattern(arm.Pattern, targetSlot, arm.Span)
		if err != nil {
			return err
		}
		if arm.Guard != nil {
			if err := c.compileExpr(arm.Guard, false); err != nil {
				return err
			}
			failJumps = append(failJumps, c.emitJump(OpJumpIfFalse, arm.Guard.GetSpan()))
		}
		if err := c.compileExpr(arm.Body, tail); err != nil {
			return err
		}
		c.endScope(arm.Span)
		endJumps = append(endJumps, c.emitJump(OpJump, arm.Span))
		for _, fj := range failJumps {
			c.patchJump(fj)
		}
	}

	c.cur.chunk.emitU16(OpGetLocal, targetSlot, m.Span)
	c.cur.chunk.emit(OpMatchFail, m.Span)
	for _, ej := range endJumps {
		c.patchJump(ej)
	}
	c.endScope(m.Span)
	return nil
}

// compilePattern tests and binds pattern against local slot targetSlot.
// Returns jump offsets that must be patched to the next arm when the pattern fails.
func (c *compiler) compilePattern(p ast.Pattern, targetSlot uint16, armSpan diag.Span) ([]int, error) {
	if p == nil {
		c.cur.chunk.emit(OpFalse, armSpan)
		return []int{c.emitJump(OpJumpIfFalse, armSpan)}, nil
	}
	var fails []int
	switch pt := p.(type) {
	case *ast.WildcardPat:
		return nil, nil

	case *ast.IdentPat:
		// Zero-arg ADT variant names compare as variants rather than binding!
		if _, isLocal := c.cur.resolveLocal(pt.Name); !isLocal {
			if _, isZero := c.zeroVariants[pt.Name]; isZero {
				c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
				nameIdx := c.cur.chunk.addConst(value.String(pt.Name))
				c.cur.chunk.emitU16U16(OpTestADT, nameIdx, 0, pt.Span)
				fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
				return fails, nil
			}
		}
		c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
		slot := c.defineLocal(pt.Name, false, false, hintNone)
		c.cur.chunk.emitU16(OpBindLocal, slot, pt.Span)
		return nil, nil

	case *ast.LitPat:
		var lv value.Value
		switch lit := pt.Value.(type) {
		case *ast.IntLit:
			n, err := parseIntLit(lit.Raw)
			if err != nil {
				c.cur.chunk.emit(OpFalse, pt.Span)
				return []int{c.emitJump(OpJumpIfFalse, pt.Span)}, nil
			}
			lv = value.Int(n)
		case *ast.DecLit:
			r, err := parseDecLit(lit.Raw)
			if err != nil {
				c.cur.chunk.emit(OpFalse, pt.Span)
				return []int{c.emitJump(OpJumpIfFalse, pt.Span)}, nil
			}
			lv = value.Rat(r)
		case *ast.StringLit:
			lv = value.String(lit.Value)
		case *ast.BoolLit:
			lv = value.Bool(lit.Value)
		case *ast.StatusLit:
			lv = value.Status(kernel.Status(lit.Value))
		default:
			c.cur.chunk.emit(OpFalse, pt.Span)
			return []int{c.emitJump(OpJumpIfFalse, pt.Span)}, nil
		}
		c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
		cidx := c.cur.chunk.addConst(lv)
		c.cur.chunk.emitU16(OpMatchLit, cidx, pt.Span)
		fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
		return fails, nil

	case *ast.VariantPat:
		c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
		nameIdx := c.cur.chunk.addConst(value.String(pt.Name))
		c.cur.chunk.emitU16U16(OpTestADT, nameIdx, uint16(len(pt.Args)), pt.Span)
		fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
		for i, ap := range pt.Args {
			c.cur.chunk.emitU16(OpGetLocal, targetSlot, ap.GetSpan())
			fidx := c.cur.chunk.addConst(value.String(fmt.Sprintf("\x00#%d", i)))
			c.cur.chunk.emitU16(OpGetField, fidx, ap.GetSpan())
			subSlot := c.defineLocal("<pat>", false, true, hintNone)
			c.cur.chunk.emitU16(OpBindLocal, subSlot, ap.GetSpan())
			sf, err := c.compilePattern(ap, subSlot, armSpan)
			if err != nil {
				return nil, err
			}
			fails = append(fails, sf...)
		}
		return fails, nil

	case *ast.RecordPat:
		// Encode "typeName\x00field0\x00field1..." so OpTestRecord checks type AND required fields atomically.
		var spec strings.Builder
		spec.WriteString(pt.Name)
		for _, fp := range pt.Fields {
			spec.WriteByte(0)
			spec.WriteString(fp.Name)
		}
		c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
		sidx := c.cur.chunk.addConst(value.String(spec.String()))
		c.cur.chunk.emitU16U16(OpTestRecord, sidx, uint16(len(pt.Fields)), pt.Span)
		fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
		for _, fp := range pt.Fields {
			c.cur.chunk.emitU16(OpGetLocal, targetSlot, fp.Span)
			fidx := c.cur.chunk.addConst(value.String(fp.Name))
			c.cur.chunk.emitU16(OpGetField, fidx, fp.Span)
			if fp.Pattern == nil {
				slot := c.defineLocal(fp.Name, false, false, hintNone)
				c.cur.chunk.emitU16(OpBindLocal, slot, fp.Span)
			} else {
				subSlot := c.defineLocal("<pat>", false, true, hintNone)
				c.cur.chunk.emitU16(OpBindLocal, subSlot, fp.Span)
				sf, err := c.compilePattern(fp.Pattern, subSlot, armSpan)
				if err != nil {
					return nil, err
				}
				fails = append(fails, sf...)
			}
		}
		return fails, nil

	case *ast.TuplePat:
		c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
		c.cur.chunk.emitU16(OpTestTuple, uint16(len(pt.Elems)), pt.Span)
		fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
		for i, ep := range pt.Elems {
			c.cur.chunk.emitU16(OpGetLocal, targetSlot, ep.GetSpan())
			iidx := c.cur.chunk.addConst(value.Int64(int64(i)))
			c.cur.chunk.emitU16(OpConst, iidx, ep.GetSpan())
			c.cur.chunk.emit(OpIndex, ep.GetSpan())
			subSlot := c.defineLocal("<pat>", false, true, hintNone)
			c.cur.chunk.emitU16(OpBindLocal, subSlot, ep.GetSpan())
			sf, err := c.compilePattern(ep, subSlot, armSpan)
			if err != nil {
				return nil, err
			}
			fails = append(fails, sf...)
		}
		return fails, nil

	case *ast.ListPat:
		c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
		hasRest := uint16(0)
		if pt.HasRest {
			hasRest = 1
		}
		c.cur.chunk.emitU16U16(OpTestListLen, uint16(len(pt.Elems)), hasRest, pt.Span)
		fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
		for i, ep := range pt.Elems {
			c.cur.chunk.emitU16(OpGetLocal, targetSlot, ep.GetSpan())
			iidx := c.cur.chunk.addConst(value.Int64(int64(i)))
			c.cur.chunk.emitU16(OpConst, iidx, ep.GetSpan())
			c.cur.chunk.emit(OpIndex, ep.GetSpan())
			subSlot := c.defineLocal("<pat>", false, true, hintNone)
			c.cur.chunk.emitU16(OpBindLocal, subSlot, ep.GetSpan())
			sf, err := c.compilePattern(ep, subSlot, armSpan)
			if err != nil {
				return nil, err
			}
			fails = append(fails, sf...)
		}
		if pt.HasRest && pt.Rest != "" {
			c.cur.chunk.emitU16(OpGetLocal, targetSlot, pt.Span)
			c.cur.chunk.emitU16(OpSliceRest, uint16(len(pt.Elems)), pt.Span)
			slot := c.defineLocal(pt.Rest, false, false, hintNone)
			c.cur.chunk.emitU16(OpBindLocal, slot, pt.Span)
		}
		return fails, nil

	case *ast.OrPat:
		var matchJumps []int
		for _, alt := range pt.Alts {
			af, err := c.compilePattern(alt, targetSlot, armSpan)
			if err != nil {
				return nil, err
			}
			matchJumps = append(matchJumps, c.emitJump(OpJump, pt.Span))
			for _, fj := range af {
				c.patchJump(fj)
			}
		}
		// None matched
		c.cur.chunk.emit(OpFalse, pt.Span)
		fails = append(fails, c.emitJump(OpJumpIfFalse, pt.Span))
		for _, mj := range matchJumps {
			c.patchJump(mj)
		}
		return fails, nil

	default:
		c.cur.chunk.emit(OpFalse, armSpan)
		return []int{c.emitJump(OpJumpIfFalse, armSpan)}, nil
	}
}
