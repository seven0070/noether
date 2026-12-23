package codegen

import (
	"fmt"
	"math"
	"regexp"
	"strconv"
	"strings"

	"noether/internal/ast"
)

// ---- steps() meter ----
//
// The interpreter's default engine is the bytecode VM, and steps() returns the number of VM opcodes
// executed so far. The compiled program reproduces that meter with a static cost model that mirrors
// internal/vm/compiler.go op-for-op: every executed construct adds the number of opcodes the VM would
// have executed for it to the global noeSteps counter.
//
// The model is deliberately restricted to the construct subset whose opcode layout is fully known
// (see stepWalk*). steps() is only accepted as the direct initialiser of a let binding inside a
// modelled function, and the bound value may only be used as an operand of a subtraction between two
// such bindings (a "window" difference), so a raw cumulative value, which would also depend on code
// outside the model, can never be observed. Anything else makes codegen fail (the file stays UNKNOWN).

var stepsCallRe = regexp.MustCompile(`\bsteps\s*\(\s*\)`)

func sourceCallsSteps(src string) bool {
	var b strings.Builder
	for _, ln := range strings.Split(src, "\n") {
		if i := strings.Index(ln, "//"); i >= 0 {
			ln = ln[:i]
		}
		b.WriteString(ln)
		b.WriteByte('\n')
	}
	return stepsCallRe.MatchString(b.String())
}

type stepPlan struct {
	inst     map[string]bool // functions that maintain the counter
	fnNames  map[string]bool
	stepVars map[string]bool // current function: names bound by let x = steps()
	curFn    string
	uses     bool
	called   map[string]bool
	hasSteps map[string]bool
	tails    map[*ast.CallExpr]bool // calls the VM compiles to TAIL_CALL
}

type stepErr struct{ msg string }

func (p *stepPlan) bad(n ast.Node, format string, a ...any) {
	loc := ""
	if n != nil {
		sp := n.GetSpan()
		loc = fmt.Sprintf("%d:%d: ", sp.Line, sp.Col)
	}
	panic(stepErr{loc + "steps() meter: " + fmt.Sprintf(format, a...)})
}

func isStepsCall(e ast.Expr) bool {
	c, ok := e.(*ast.CallExpr)
	if !ok || len(c.Args) != 0 {
		return false
	}
	id, ok := c.Callee.(*ast.IdentExpr)
	return ok && id.Name == "steps"
}

// planSteps validates the program for the opcode cost model and returns the plan, or nil when the
// program never calls steps(). A non-nil error means the program uses steps() outside the model.
func planSteps(src string, fnDecls []*ast.FnDecl, typedFns map[string]bool) (plan *stepPlan, err error) {
	if !sourceCallsSteps(src) {
		return nil, nil
	}
	p := &stepPlan{inst: map[string]bool{}, fnNames: map[string]bool{}, called: map[string]bool{}, hasSteps: map[string]bool{}, uses: true, tails: map[*ast.CallExpr]bool{}}
	for _, fd := range fnDecls {
		p.fnNames[fd.Name] = true
	}
	defer func() {
		if r := recover(); r != nil {
			if se, ok := r.(stepErr); ok {
				plan, err = nil, fmt.Errorf("%s", se.msg)
				return
			}
			panic(r)
		}
	}()
	calls := map[string]map[string]bool{}
	for _, fd := range fnDecls {
		p.curFn = fd.Name
		p.stepVars = map[string]bool{}
		p.collectStepVars(fd.Body)
		p.called = map[string]bool{}
		if len(fd.TypeParams) > 0 {
			continue
		}
		p.walkFnBody(fd)
		calls[fd.Name] = p.called
		p.hasSteps[fd.Name] = len(p.stepVars) > 0
	}
	// functions with a steps() window plus everything they (transitively) call are instrumented
	var work []string
	for nm, ok := range p.hasSteps {
		if ok {
			p.inst[nm] = true
			work = append(work, nm)
		}
	}
	for len(work) > 0 {
		nm := work[len(work)-1]
		work = work[:len(work)-1]
		for c := range calls[nm] {
			if !p.inst[c] {
				p.inst[c] = true
				work = append(work, c)
			}
		}
	}
	for nm := range p.inst {
		if !typedFns[nm] {
			return nil, fmt.Errorf("steps() meter: function %s is untyped/generic and cannot be cost-modelled", nm)
		}
	}
	return p, nil
}

func (p *stepPlan) collectStepVars(b *ast.Block) {
	if b == nil {
		return
	}
	var scanB func(b *ast.Block)
	var scanE func(e ast.Expr)
	scanB = func(b *ast.Block) {
		if b == nil {
			return
		}
		for _, s := range b.Stmts {
			switch x := s.(type) {
			case *ast.LetDecl:
				if isStepsCall(x.Value) {
					p.stepVars[x.Name] = true
				}
			case *ast.WhileStmt:
				scanB(x.Body)
			case *ast.ExprStmt:
				scanE(x.Expr)
			}
		}
		if b.Tail != nil {
			scanE(b.Tail)
		}
	}
	scanE = func(e ast.Expr) {
		switch x := e.(type) {
		case *ast.IfExpr:
			scanB(x.Then)
			if x.Else != nil {
				scanE(x.Else)
			}
		case *ast.Block:
			scanB(x)
		}
	}
	scanB(b)
}

func (p *stepPlan) walkFnBody(fd *ast.FnDecl) {
	p.walkBlock(fd.Body, true)
}

func (p *stepPlan) walkBlock(b *ast.Block, tail bool) {
	if b == nil {
		return
	}
	for i, s := range b.Stmts {
		isLast := i == len(b.Stmts)-1 && b.Tail == nil
		if es, ok := s.(*ast.ExprStmt); ok && isLast && tail {
			if _, isCall := es.Expr.(*ast.CallExpr); isCall {
				p.bad(s, "trailing call statement (TAIL_CALL without a tail expression) is not in the cost model")
			}
		}
		p.walkStmt(s, isLast && tail)
	}
	if b.Tail != nil {
		p.walkExpr(b.Tail, tail)
	}
}

func (p *stepPlan) walkStmt(s ast.Stmt, tail bool) {
	switch x := s.(type) {
	case *ast.LetDecl:
		if isStepsCall(x.Value) {
			return
		}
		p.walkExpr(x.Value, false)
	case *ast.ConstDecl:
		p.walkExpr(x.Value, false)
	case *ast.AssignStmt:
		if _, ok := x.Target.(*ast.IdentExpr); !ok {
			p.bad(s, "assignment target must be an identifier")
		}
		p.walkExpr(x.Value, false)
	case *ast.ReturnStmt:
		if x.Value != nil {
			p.walkExpr(x.Value, true)
		}
	case *ast.WhileStmt:
		p.walkExpr(x.Cond, false)
		p.walkBlock(x.Body, false)
	case *ast.ExprStmt:
		p.walkExpr(x.Expr, tail)
	default:
		p.bad(s, "statement %T is not in the opcode cost model", s)
	}
}

func (p *stepPlan) walkExpr(e ast.Expr, tail bool) {
	switch x := e.(type) {
	case *ast.IntLit, *ast.DecLit, *ast.FloatLit, *ast.StringLit, *ast.BoolLit, *ast.StatusLit:
	case *ast.IdentExpr:
		if p.stepVars[x.Name] {
			p.bad(e, "step reading %s may only be used in a difference of two readings", x.Name)
		}
		if p.fnNames[x.Name] {
			p.bad(e, "function %s used as a value (higher-order use is not in the cost model)", x.Name)
		}
	case *ast.UnaryExpr:
		p.walkExpr(x.Operand, false)
	case *ast.BinaryExpr:
		switch x.Op {
		case "&&", "||", "=>":
			p.bad(e, "short-circuit operator %s is not in the cost model", x.Op)
		}
		if x.Op == "-" {
			l, lok := x.Left.(*ast.IdentExpr)
			r, rok := x.Right.(*ast.IdentExpr)
			if lok && rok && p.stepVars[l.Name] && p.stepVars[r.Name] {
				return
			}
		}
		p.walkExpr(x.Left, false)
		p.walkExpr(x.Right, false)
	case *ast.CallExpr:
		id, ok := x.Callee.(*ast.IdentExpr)
		if !ok {
			p.bad(e, "indirect call is not in the cost model")
		}
		if id.Name == "steps" {
			p.bad(e, "steps() is only supported as the direct initialiser of a let binding")
		}
		if tail {
			p.tails[x] = true
		}
		if len(x.TypeArgs) > 0 {
			p.bad(e, "type arguments are not in the cost model")
		}
		if p.fnNames[id.Name] {
			p.called[id.Name] = true
		}
		for _, a := range x.Args {
			p.walkExpr(a, false)
		}
	case *ast.IndexExpr:
		p.walkExpr(x.Target, false)
		p.walkExpr(x.Index, false)
	case *ast.FieldExpr:
		p.walkExpr(x.Target, false)
	case *ast.ListExpr:
		for _, a := range x.Elems {
			p.walkExpr(a, false)
		}
	case *ast.TupleExpr:
		for _, a := range x.Elems {
			p.walkExpr(a, false)
		}
	case *ast.RecordExpr:
		for _, f := range x.Fields {
			if f.Value != nil {
				p.walkExpr(f.Value, false)
			}
		}
	case *ast.MapExpr:
		for _, en := range x.Entries {
			p.walkExpr(en.Key, false)
			p.walkExpr(en.Value, false)
		}
	case *ast.IfExpr:
		p.walkExpr(x.Cond, false)
		p.walkBlock(x.Then, tail)
		if x.Else != nil {
			p.walkExpr(x.Else, tail)
		}
	case *ast.Block:
		p.walkBlock(x, tail)
	default:
		p.bad(e, "expression %T is not in the opcode cost model", e)
	}
}

// ---- static cost (opcodes executed unconditionally by an expression) ----

// stepExprCost is the number of opcodes a straight-line expression executes. If/Block sub-expressions
// contribute 0 here: the emitter charges their opcodes dynamically on the path actually taken.
func stepExprCost(e ast.Expr) int {
	switch x := e.(type) {
	case *ast.IntLit, *ast.DecLit, *ast.FloatLit, *ast.StringLit, *ast.BoolLit, *ast.StatusLit, *ast.IdentExpr:
		return 1
	case *ast.UnaryExpr:
		return stepExprCost(x.Operand) + 1
	case *ast.BinaryExpr:
		if x.Op == "-" {
			l, lok := x.Left.(*ast.IdentExpr)
			r, rok := x.Right.(*ast.IdentExpr)
			if lok && rok {
				_ = l
				_ = r
			}
		}
		return stepExprCost(x.Left) + stepExprCost(x.Right) + 1
	case *ast.CallExpr:
		if isStepsCall(x) {
			return 2
		}
		n := 2 // callee load + CALL
		for _, a := range x.Args {
			n += stepExprCost(a)
		}
		return n
	case *ast.IndexExpr:
		return stepExprCost(x.Target) + stepExprCost(x.Index) + 1
	case *ast.FieldExpr:
		return stepExprCost(x.Target) + 1
	case *ast.ListExpr:
		n := 1
		for _, a := range x.Elems {
			n += stepExprCost(a)
		}
		return n
	case *ast.TupleExpr:
		if len(x.Elems) == 0 {
			return 1
		}
		n := 1
		for _, a := range x.Elems {
			n += stepExprCost(a)
		}
		return n
	case *ast.MapExpr:
		n := 1
		for _, en := range x.Entries {
			n += stepExprCost(en.Key) + stepExprCost(en.Value)
		}
		return n
	case *ast.RecordExpr:
		n := 1
		for _, f := range x.Fields {
			n++ // field-name CONST
			if f.Value == nil {
				n++
			} else {
				n += stepExprCost(f.Value)
			}
		}
		return n
	case *ast.IfExpr, *ast.Block:
		return 0
	}
	return 0
}

// stepBlockOverhead mirrors compileBlock: per-statement POPs, the tail POP and the trailing UNIT.
func stepBlockOverhead(b *ast.Block) (pops []int, tailPop int, end int) {
	pops = make([]int, len(b.Stmts))
	hasVal := false
	for i, s := range b.Stmts {
		isLast := i == len(b.Stmts)-1 && b.Tail == nil
		_, isExpr := s.(*ast.ExprStmt)
		if isLast && isExpr {
			if hasVal {
				pops[i] = 1
			}
			hasVal = true
			continue
		}
		if isExpr && hasVal {
			pops[i] = 1
			hasVal = false
		}
		if isExpr {
			hasVal = true
		}
	}
	if b.Tail != nil {
		if hasVal {
			tailPop = 1
		}
		hasVal = true
	}
	if !hasVal {
		end = 1
	}
	return
}

// stepSmallInc mirrors compiler.matchSmallInc.
func stepSmallInc(name string, e ast.Expr) bool {
	b, ok := e.(*ast.BinaryExpr)
	if !ok || (b.Op != "+" && b.Op != "-") {
		return false
	}
	id, ok1 := b.Left.(*ast.IdentExpr)
	lit, ok2 := b.Right.(*ast.IntLit)
	if !ok1 || !ok2 || id.Name != name {
		if b.Op == "+" {
			id, ok1 = b.Right.(*ast.IdentExpr)
			lit, ok2 = b.Left.(*ast.IntLit)
			if !ok1 || !ok2 || id.Name != name {
				return false
			}
		} else {
			return false
		}
	}
	n, err := strconv.ParseInt(strings.ReplaceAll(lit.Raw, "_", ""), 0, 64)
	if err != nil {
		return false
	}
	if b.Op == "-" {
		n = -n
	}
	return n >= math.MinInt16 && n <= math.MaxInt16
}

// ---- emitter hooks ----

func (g *gen) stepAdd(n int) {
	if g.stepOn && n != 0 {
		g.w("noeSteps += %d", n)
	}
}

func (g *gen) stepLocal(name string) bool {
	for i := len(g.scopes) - 1; i >= 1; i-- {
		if _, ok := g.scopes[i][name]; ok {
			return true
		}
	}
	return false
}

func (g *gen) whileSteps(s *ast.WhileStmt) {
	var c ev
	pre := g.capture(func() { c = g.cond(s.Cond) })
	g.w("for {")
	g.stepAdd(stepExprCost(s.Cond) + 1) // condition + JUMP_IF_FALSE
	g.buf.WriteString(pre)
	g.w("if !(%s) {", c.s)
	g.w("break")
	g.w("}")
	g.block(s.Body, &target{kind: tgNone})
	g.stepAdd(2) // POP of the body value + LOOP
	g.w("}")
}

func (g *gen) ifStmtSteps(ie *ast.IfExpr, tg *target) {
	var c ev
	pre := g.capture(func() { c = g.cond(ie.Cond) })
	g.stepAdd(stepExprCost(ie.Cond) + 1) // condition + JUMP_IF_FALSE
	g.buf.WriteString(pre)
	g.w("if %s {", c.s)
	g.stepDebt++
	g.block(ie.Then, tg)
	g.stepDebt--
	g.stepAdd(1) // JUMP over the else branch
	g.w("} else {")
	switch el := ie.Else.(type) {
	case nil:
		g.stepAdd(1) // UNIT
	case *ast.Block:
		g.block(el, tg)
	case *ast.IfExpr:
		g.ifStmtSteps(el, tg)
	default:
		g.fail(ie.Else, "unsupported else branch %T", ie.Else)
	}
	g.w("}")
}
