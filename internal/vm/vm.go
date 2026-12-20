package vm

import (
	"context"
	"fmt"
	"math"
	"math/big"
	"strings"
	"sync"
	"sync/atomic"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/num"
	"noether/internal/value"
)

type valTag uint8

const (
	tagUnit valTag = iota
	tagBool
	tagI64
	tagF64
	tagRange
	tagIter
	tagClosure
	tagDomainFn
	tagVal
)

type iterKind uint8

const (
	iterRange iterKind = iota
	iterSlice
	iterRunes
)

type vmIter struct {
	kind      iterKind
	cur       int64
	hi        int64
	inclusive bool
	done      bool
	items     []value.Value
	runes     []rune
	pos       int
}

type vmVal struct {
	tag     valTag
	b       bool
	i64     int64
	f64     float64
	rngLo   int64
	rngHi   int64
	rngIncl bool
	iter    *vmIter
	cl      *vmClosure
	v       value.Value
}

func unitVM() vmVal         { return vmVal{tag: tagUnit} }
func boolVM(b bool) vmVal   { return vmVal{tag: tagBool, b: b} }
func i64VM(n int64) vmVal   { return vmVal{tag: tagI64, i64: n} }
func f64VM(f float64) vmVal { return vmVal{tag: tagF64, f64: f} }
func closureVM(cl *vmClosure) vmVal {
	return vmVal{tag: tagClosure, cl: cl}
}

func valFromValue(v value.Value) vmVal {
	if v == nil {
		return unitVM()
	}
	switch x := v.(type) {
	case value.UnitVal:
		return unitVM()
	case value.BoolVal:
		return boolVM(x.V)
	case value.IntVal:
		if x.V != nil && x.V.V != nil && x.V.V.IsInt64() {
			return i64VM(x.V.V.Int64())
		}
		return vmVal{tag: tagVal, v: x}
	case value.FloatVal:
		return f64VM(x.V)
	default:
		return vmVal{tag: tagVal, v: v}
	}
}

func (x vmVal) toValue(vm *VM, span diag.Span) (value.Value, error) {
	switch x.tag {
	case tagUnit:
		return value.Unit(), nil
	case tagBool:
		return value.Bool(x.b), nil
	case tagI64:
		return value.Int64(x.i64), nil
	case tagF64:
		return value.Float(x.f64), nil
	case tagRange:
		if vm != nil && vm.MaxAllocBytes > 0 {
			length := new(big.Int).Sub(big.NewInt(x.rngHi), big.NewInt(x.rngLo))
			if x.rngIncl {
				length.Add(length, big.NewInt(1))
			}
			if length.Sign() > 0 && length.Cmp(big.NewInt(maxRangeLen)) <= 0 {
				if err := vm.chargeAlloc(length.Int64()*16, span); err != nil {
					return nil, err
				}
			}
		}
		return materializeRange(x.rngLo, x.rngHi, x.rngIncl, span)
	case tagClosure:
		cl := x.cl
		b := &value.BuiltinVal{
			Name: cl.chunk.Name,
			Fn: func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
				return vm.callClosureValue(cl, args, ctx)
			},
		}
		if vm != nil {
			vm.maybeRegisterMutClosure(b, cl)
		}
		return b, nil
	case tagDomainFn:
		name := ""
		if s, ok := x.v.(value.StringVal); ok {
			name = s.V
		}
		return nil, runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", name))
	case tagVal:
		if x.v == nil {
			return value.Unit(), nil
		}
		return x.v, nil
	default:
		return value.Unit(), nil
	}
}

func (x vmVal) toValueNoErr(vm *VM) value.Value {
	switch x.tag {
	case tagUnit:
		return value.Unit()
	case tagBool:
		return value.Bool(x.b)
	case tagI64:
		return value.Int64(x.i64)
	case tagF64:
		return value.Float(x.f64)
	case tagRange:
		v, err := materializeRange(x.rngLo, x.rngHi, x.rngIncl, diag.Span{})
		if err != nil {
			return value.Unit()
		}
		return v
	case tagClosure:
		cl := x.cl
		b := &value.BuiltinVal{
			Name: cl.chunk.Name,
			Fn: func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
				return vm.callClosureValue(cl, args, ctx)
			},
		}
		if vm != nil {
			vm.maybeRegisterMutClosure(b, cl)
		}
		return b
	case tagVal:
		if x.v == nil {
			return value.Unit()
		}
		return x.v
	default:
		return value.Unit()
	}
}

type mutClosureRegistry struct {
	mu sync.RWMutex
	m  map[*value.BuiltinVal]*vmClosure
}

func (r *mutClosureRegistry) add(b *value.BuiltinVal, cl *vmClosure) {
	if r == nil || b == nil || cl == nil {
		return
	}
	r.mu.Lock()
	if r.m == nil {
		r.m = make(map[*value.BuiltinVal]*vmClosure)
	}
	r.m[b] = cl
	r.mu.Unlock()
}

func (r *mutClosureRegistry) lookup(b *value.BuiltinVal) (*vmClosure, bool) {
	if r == nil || b == nil {
		return nil, false
	}
	r.mu.RLock()
	cl, ok := r.m[b]
	r.mu.RUnlock()
	return cl, ok
}

type upvalue struct {
	owner    *VM
	stackIdx int
	closed   vmVal
	isClosed bool
	mutable  bool
	isConst  bool
	name     string
	next     *upvalue // singly linked open list ordered by descending stackIdx
}

type vmClosure struct {
	chunk  *Chunk
	upvals []*upvalue
	remap  []uint16
}

type frame struct {
	cl     *vmClosure
	chunk  *Chunk
	code   []byte
	consts []value.Value
	pc     int
	bp     int
}

// VM is a fast stack bytecode virtual machine for Noether programs.
type VM struct {
	opts           Options
	Meter          *value.Meter
	Obligations    []kernel.Obligation
	MaxDepth       int
	MaxAllocBytes  int64
	allocBytes     int64
	maxStdoutBytes int64
	stdoutWritten  *atomic.Int64
	stdoutErr      *atomic.Pointer[error]
	stdout         func(string)
	isWorker       bool
	mutClosures    *mutClosureRegistry

	stack      []vmVal
	sp         int
	frames     []frame
	openUpvals *upvalue

	globals       []vmVal
	globalDefined []bool
	globalMeta    []slotMeta
	globalNames   []string
	globalIdx     map[string]uint16

	domainNodes []DomainNodeEntry
	opCounts    [opCount]int64
}

// NewVM constructs a ready-to-run VM with core standalone builtins installed.
func NewVM(opts Options) *VM {
	maxSteps := maxStepsOrDefault(opts.MaxSteps)
	maxDepth := opts.MaxDepth
	if maxDepth <= 0 {
		maxDepth = DefaultMaxCallDepth
	}
	maxAlloc := opts.MaxAllocBytes
	if maxAlloc <= 0 && opts.Sandbox {
		maxAlloc = DefaultSandboxMaxAllocBytes
	}
	maxStdout := opts.MaxStdoutBytes
	if maxStdout <= 0 && opts.Sandbox {
		maxStdout = DefaultSandboxMaxStdoutBytes
	}
	stdout := opts.Stdout
	if stdout == nil {
		stdout = func(s string) {
			fmt.Print(s)
		}
	}
	stdoutWritten := &atomic.Int64{}
	stdoutErr := &atomic.Pointer[error]{}
	if maxStdout > 0 {
		rawStdout := stdout
		stdout = func(s string) {
			n := int64(len(s))
			for {
				cur := stdoutWritten.Load()
				if n > maxStdout-cur {
					err := runtimeErr("E_STEP_LIMIT", diag.Span{}, fmt.Sprintf("stdout output limit exceeded (%d bytes)", maxStdout))
					stdoutErr.CompareAndSwap(nil, &err)
					return
				}
				if stdoutWritten.CompareAndSwap(cur, cur+n) {
					break
				}
			}
			rawStdout(s)
		}
	}
	meter := value.NewMeter(maxSteps)
	meter.MaxAllocBytes = maxAlloc
	meter.Ctx = opts.Ctx
	meter.Sandbox = opts.Sandbox
	v := &VM{
		opts:           opts,
		Meter:          meter,
		MaxDepth:       maxDepth,
		MaxAllocBytes:  maxAlloc,
		maxStdoutBytes: maxStdout,
		stdoutWritten:  stdoutWritten,
		stdoutErr:      stdoutErr,
		stdout:         stdout,
		mutClosures:    &mutClosureRegistry{},
		stack:          make([]vmVal, 4096),
		frames:         make([]frame, 0, 256),
		globalIdx:      make(map[string]uint16, 128),
	}
	v.installBuiltins()
	return v
}

func (v *VM) internGlobalSlot(name string, mutable, isConst bool) uint16 {
	if idx, ok := v.globalIdx[name]; ok {
		return idx
	}
	idx := uint16(len(v.globals))
	v.globalIdx[name] = idx
	v.globals = append(v.globals, unitVM())
	v.globalDefined = append(v.globalDefined, false)
	v.globalMeta = append(v.globalMeta, slotMeta{mutable: mutable, isConst: isConst, name: name})
	v.globalNames = append(v.globalNames, name)
	return idx
}

func (v *VM) defineGlobalConst(name string, val vmVal) {
	idx := v.internGlobalSlot(name, false, true)
	v.globals[idx] = val
	v.globalDefined[idx] = true
}

func (v *VM) bindProgramGlobals(p *Program) []uint16 {
	if p == nil {
		return nil
	}
	remap := make([]uint16, len(p.GlobalNames))
	for i, name := range p.GlobalNames {
		meta := p.GlobalMeta[i]
		slot := v.internGlobalSlot(name, meta.mutable, meta.isConst)
		// Allow program declarations to define mutability cleanly when overriding unset slots.
		if !v.globalDefined[slot] {
			v.globalMeta[slot] = meta
		}
		remap[i] = slot
	}
	return remap
}

func (v *VM) flushOps() {
	if v.Meter == nil {
		return
	}
	if v.Meter.Ops == nil {
		v.Meter.Ops = make(map[string]int64, 8)
	}
	for i := Op(0); i < opCount; i++ {
		cnt := v.opCounts[i]
		if cnt == 0 {
			continue
		}
		if name := i.meterName(); name != "" {
			v.Meter.Ops[name] += cnt
			switch name {
			case "+":
				v.Meter.OpCounts[value.OpAdd] += cnt
			case "-":
				v.Meter.OpCounts[value.OpSub] += cnt
			case "*":
				v.Meter.OpCounts[value.OpMul] += cnt
			case "/":
				v.Meter.OpCounts[value.OpDiv] += cnt
			case "%":
				v.Meter.OpCounts[value.OpMod] += cnt
			case "^":
				v.Meter.OpCounts[value.OpPow] += cnt
			case "cmp":
				v.Meter.OpCounts[value.OpCmp] += cnt
			}
		}
		v.opCounts[i] = 0
	}
	v.Meter.AllocBytes = v.allocBytes
}

func (v *VM) ensureStack(needed int) {
	if needed <= len(v.stack) {
		return
	}
	newCap := len(v.stack) * 2
	if newCap < needed {
		newCap = needed + 1024
	}
	ns := make([]vmVal, newCap)
	copy(ns, v.stack[:v.sp])
	v.stack = ns
}

func (v *VM) chargeAlloc(bytes int64, span diag.Span) error {
	if bytes <= 0 {
		return nil
	}
	if v.Meter != nil {
		v.Meter.AllocBytes = v.allocBytes
		err := v.Meter.AddAlloc(bytes, span)
		v.allocBytes = v.Meter.AllocBytes
		return err
	}
	if bytes > math.MaxInt64-v.allocBytes {
		v.allocBytes = math.MaxInt64
		if v.MaxAllocBytes > 0 {
			return runtimeErr("E_OOM", span, fmt.Sprintf("VM memory limit exceeded (%d bytes)", v.MaxAllocBytes))
		}
		return nil
	}
	v.allocBytes += bytes
	if v.MaxAllocBytes > 0 && v.allocBytes > v.MaxAllocBytes {
		return runtimeErr("E_OOM", span, fmt.Sprintf("VM memory limit exceeded (%d bytes)", v.MaxAllocBytes))
	}
	return nil
}

func (v *VM) captureUpvalue(stackIdx int, meta slotMeta) *upvalue {
	var prev *upvalue
	cur := v.openUpvals
	for cur != nil && cur.stackIdx > stackIdx {
		prev = cur
		cur = cur.next
	}
	if cur != nil && cur.stackIdx == stackIdx {
		return cur
	}
	uv := &upvalue{
		owner:    v,
		stackIdx: stackIdx,
		mutable:  meta.mutable,
		isConst:  meta.isConst,
		name:     meta.name,
		next:     cur,
	}
	if prev == nil {
		v.openUpvals = uv
	} else {
		prev.next = uv
	}
	return uv
}

func (v *VM) maybeRegisterMutClosure(b *value.BuiltinVal, cl *vmClosure) {
	if _, bad := v.closureHasMutableCapture(cl, nil, nil); bad {
		v.mutClosures.add(b, cl)
	}
}

func (v *VM) closureHasMutableCapture(cl *vmClosure, worker *VM, visited map[*vmClosure]bool) (string, bool) {
	if cl == nil || len(cl.upvals) == 0 {
		return "", false
	}
	if visited != nil {
		if visited[cl] {
			return "", false
		}
		visited[cl] = true
	}
	for _, uv := range cl.upvals {
		if uv == nil {
			continue
		}
		if uv.mutable && uv.owner != worker {
			return uv.name, true
		}
		if uv.mutable {
			// Owned exclusively by this worker invocation; do not scan mutable slot.
			continue
		}
		var val vmVal
		if uv.isClosed {
			val = uv.closed
		} else if uv.owner != nil && uv.stackIdx >= 0 && uv.stackIdx < len(uv.owner.stack) {
			val = uv.owner.stack[uv.stackIdx]
		} else if uv.stackIdx >= 0 && uv.stackIdx < len(v.stack) {
			val = v.stack[uv.stackIdx]
		} else {
			continue
		}
		if visited == nil {
			visited = map[*vmClosure]bool{cl: true}
		}
		if name, bad := v.valHasMutableCapture(val, worker, visited); bad {
			if name == "" {
				name = uv.name
			}
			return name, true
		}
	}
	return "", false
}

func (v *VM) valHasMutableCapture(val vmVal, worker *VM, visited map[*vmClosure]bool) (string, bool) {
	switch val.tag {
	case tagClosure:
		return v.closureHasMutableCapture(val.cl, worker, visited)
	case tagVal:
		return v.valueHasMutableCapture(val.v, worker, visited)
	default:
		return "", false
	}
}

func (v *VM) valueHasMutableCapture(val value.Value, worker *VM, visited map[*vmClosure]bool) (string, bool) {
	if val == nil {
		return "", false
	}
	switch x := val.(type) {
	case *value.BuiltinVal:
		if cl, ok := v.mutClosures.lookup(x); ok {
			return v.closureHasMutableCapture(cl, worker, visited)
		}
		return "", false
	case value.ListVal:
		for _, it := range x.Items {
			if name, bad := v.valueHasMutableCapture(it, worker, visited); bad {
				return name, true
			}
		}
		return "", false
	case value.TupleVal:
		for _, it := range x.Items {
			if name, bad := v.valueHasMutableCapture(it, worker, visited); bad {
				return name, true
			}
		}
		return "", false
	case *value.MapVal:
		for _, ck := range x.Order {
			if name, bad := v.valueHasMutableCapture(x.Entries[ck], worker, visited); bad {
				return name, true
			}
		}
		return "", false
	case *value.RecordVal:
		for _, k := range x.Order {
			if name, bad := v.valueHasMutableCapture(x.Fields[k], worker, visited); bad {
				return name, true
			}
		}
		return "", false
	case *value.ADTVal:
		for _, fv := range x.Fields {
			if name, bad := v.valueHasMutableCapture(fv, worker, visited); bad {
				return name, true
			}
		}
		for _, k := range x.FieldNames {
			if name, bad := v.valueHasMutableCapture(x.Named[k], worker, visited); bad {
				return name, true
			}
		}
		return "", false
	default:
		return "", false
	}
}

func (v *VM) closeUpvalues(minStackIdx int) {
	for v.openUpvals != nil && v.openUpvals.stackIdx >= minStackIdx {
		uv := v.openUpvals
		v.openUpvals = uv.next
		uv.next = nil
		uv.closed = v.stack[uv.stackIdx]
		uv.isClosed = true
	}
}

func (v *VM) callCtx(span diag.Span) *value.CallContext {
	return &value.CallContext{
		Span:   span,
		Meter:  v.Meter,
		Invoke: v.Invoke,
	}
}

// ExecProgram runs the compiled program's main chunk and returns its final value.
func (v *VM) ExecProgram(p *Program) (value.Value, error) {
	if p == nil || p.Main == nil {
		return value.Unit(), nil
	}
	v.domainNodes = p.DomainNodes
	remap := v.bindProgramGlobals(p)
	cl := &vmClosure{chunk: p.Main, remap: remap}
	res, err := v.runFrame(cl, nil, remap, 0, diag.Span{})
	v.flushDomainObls()
	v.flushOps()
	if err != nil {
		return value.Unit(), err
	}
	return res.toValue(v, diag.Span{})
}

// ExecTests runs all compiled TestDecl chunks in p.
func (v *VM) ExecTests(p *Program) (passed, failed int, err error) {
	if p == nil {
		return 0, 0, nil
	}
	v.domainNodes = p.DomainNodes
	remap := v.bindProgramGlobals(p)
	var firstErr error
	for _, tc := range p.Tests {
		cl := &vmClosure{chunk: tc.Chunk}
		res, runErr := v.runFrame(cl, nil, remap, 0, tc.Span)
		v.flushOps()
		if runErr != nil {
			failed++
			if firstErr == nil {
				firstErr = fmt.Errorf("test %q failed: %w", tc.Name, runErr)
			}
			continue
		}
		if res.tag == tagBool && !res.b {
			failed++
			if firstErr == nil {
				firstErr = fmt.Errorf("test %q returned false", tc.Name)
			}
			continue
		}
		passed++
	}
	return passed, failed, firstErr
}

// ExecBenches runs all compiled BenchDecl chunks `runs` times each.
func (v *VM) ExecBenches(p *Program, runs int) error {
	if p == nil {
		return nil
	}
	v.domainNodes = p.DomainNodes
	remap := v.bindProgramGlobals(p)
	for _, bc := range p.Benches {
		cl := &vmClosure{chunk: bc.Chunk}
		for i := 0; i < runs; i++ {
			_, runErr := v.runFrame(cl, nil, remap, 0, bc.Span)
			v.flushOps()
			if runErr != nil {
				return fmt.Errorf("bench %q run %d failed: %w", bc.Name, i+1, runErr)
			}
		}
	}
	return nil
}

// Invoke calls a builtin or VM closure value from Go callbacks (e.g. map/filter/fold/DomainCall).
func (v *VM) Invoke(fn value.Value, args []value.Value, span diag.Span) (value.Value, error) {
	switch f := fn.(type) {
	case *value.BuiltinVal:
		if v.Meter != nil {
			if err := v.Meter.Step(span); err != nil {
				return nil, err
			}
		}
		return f.Fn(v.callCtx(span), args)
	default:
		return nil, runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("value of type %s is not callable", fn.Kind()))
	}
}

func (v *VM) flushDomainObls() {
	if v.isWorker || v.opts.DomainNode == nil {
		return
	}
	_, _, _ = v.opts.DomainNode("__flush_obls", nil, nil, nil, func(o kernel.Obligation) {
		v.Obligations = append(v.Obligations, o)
	})
}

func (v *VM) callClosureValue(cl *vmClosure, args []value.Value, ctx *value.CallContext) (value.Value, error) {
	var span diag.Span
	if ctx != nil {
		span = ctx.Span
	}
	if len(args) != cl.chunk.NumParams {
		return nil, runtimeErr("E_ARITY", span, fmt.Sprintf("function %s expects %d argument(s), got %d", cl.chunk.Name, cl.chunk.NumParams, len(args)))
	}
	vargs := make([]vmVal, len(args))
	for i, a := range args {
		vargs[i] = valFromValue(a)
	}
	// Concurrent par_* worker detection: eval's par_v2 passes a private per-worker Meter.
	if ctx != nil && ctx.Meter != nil && ctx.Meter != v.Meter {
		// Recursively reject mutable upvalue captures (direct or nested inside closures/containers).
		if badName, bad := v.closureHasMutableCapture(cl, nil, nil); bad {
			return nil, runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot capture mutable binding %q", badName))
		}
		workerVM := &VM{
			opts:           v.opts,
			Meter:          ctx.Meter,
			MaxDepth:       v.MaxDepth,
			MaxAllocBytes:  v.MaxAllocBytes,
			maxStdoutBytes: v.maxStdoutBytes,
			stdoutWritten:  v.stdoutWritten,
			stdoutErr:      v.stdoutErr,
			stdout:         v.stdout,
			isWorker:       true,
			mutClosures:    v.mutClosures,
			stack:          make([]vmVal, 256),
			frames:         make([]frame, 0, 32),
			globals:        v.globals,
			globalDefined:  v.globalDefined,
			globalMeta:     v.globalMeta,
			globalNames:    v.globalNames,
			globalIdx:      v.globalIdx,
			domainNodes:    v.domainNodes,
		}
		workerUpvals := make([]*upvalue, len(cl.upvals))
		for i, uv := range cl.upvals {
			if uv.mutable {
				return nil, runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot capture mutable binding %q", uv.name))
			}
			val := uv.closed
			if !uv.isClosed {
				val = v.stack[uv.stackIdx]
			}
			workerUpvals[i] = &upvalue{
				owner:    workerVM,
				closed:   val,
				isClosed: true,
				mutable:  false,
				isConst:  uv.isConst,
				name:     uv.name,
			}
		}
		workerCl := &vmClosure{
			chunk:  cl.chunk,
			upvals: workerUpvals,
			remap:  cl.remap,
		}
		res, err := workerVM.runFrame(workerCl, vargs, workerCl.remap, 0, span)
		workerVM.flushOps()
		if err != nil {
			return nil, err
		}
		return res.toValue(workerVM, span)
	}
	res, err := v.runFrame(cl, vargs, cl.remap, v.sp, span)
	if err != nil {
		return nil, err
	}
	return res.toValue(v, span)
}

func (v *VM) checkContracts(chunks []*Chunk, args []vmVal, remap []uint16, baseSP int, kind string, fnName string, span diag.Span) error {
	for _, rc := range chunks {
		cl := &vmClosure{chunk: rc}
		res, err := v.runFrame(cl, args, remap, baseSP, span)
		if err != nil {
			return err
		}
		ok := false
		if res.tag == tagBool {
			ok = res.b
		} else if res.tag == tagVal {
			if _, isIV := res.v.(value.IntervalVal); isIV {
				return runtimeErr("E_INTERVAL_COERCE", rc.Span, "interval cannot coerce to Bool in contract")
			}
			return runtimeErr("E_TYPE_MISMATCH", rc.Span, fmt.Sprintf("contract expected Bool, got %s", res.v.Kind()))
		} else {
			return runtimeErr("E_TYPE_MISMATCH", rc.Span, "contract expected Bool")
		}
		if !ok {
			if kind == "requires" {
				return runtimeErr("E_RUNTIME_ASSERT", rc.Span, fmt.Sprintf("precondition failed for %s", fnName))
			}
			return runtimeErr("E_RUNTIME_ASSERT", rc.Span, fmt.Sprintf("postcondition failed for %s", fnName))
		}
	}
	return nil
}

func (v *VM) materializeEnv(f *frame) *value.Env {
	env := value.NewEnv(nil)
	// Populate globals first.
	for i, name := range v.globalNames {
		if i < len(v.globalDefined) && v.globalDefined[i] {
			meta := v.globalMeta[i]
			env.Define(name, v.globals[i].toValueNoErr(v), meta.mutable, meta.isConst)
		}
	}
	// Populate captured upvalues in child scope.
	child := value.NewEnv(env)
	if f.cl != nil {
		for _, uv := range f.cl.upvals {
			if uv.name == "" {
				continue
			}
			var val vmVal
			if uv.isClosed {
				val = uv.closed
			} else {
				val = v.stack[uv.stackIdx]
			}
			child.Define(uv.name, val.toValueNoErr(v), uv.mutable, uv.isConst)
		}
	}
	// Populate current frame locals (shadowing upvalues/globals).
	for i, name := range f.chunk.LocalNames {
		if name == "" || strings.HasPrefix(name, "<") {
			continue
		}
		if f.bp+i >= len(v.stack) {
			break
		}
		meta := f.chunk.LocalMeta[i]
		child.Define(name, v.stack[f.bp+i].toValueNoErr(v), meta.mutable, meta.isConst)
	}
	return child
}

func (v *VM) mapGlobal(idx uint16, remap []uint16) uint16 {
	if remap != nil && int(idx) < len(remap) {
		return remap[idx]
	}
	return idx
}

func (v *VM) runFrame(entryCl *vmClosure, args []vmVal, remap []uint16, startSP int, callSpan diag.Span) (vmVal, error) {
	baseDepth := len(v.frames)
	if baseDepth >= v.MaxDepth {
		return unitVM(), runtimeErr("E_STACK_OVERFLOW", callSpan, fmt.Sprintf("maximum call depth (%d) exceeded", v.MaxDepth))
	}
	if len(args) != entryCl.chunk.NumParams {
		return unitVM(), runtimeErr("E_ARITY", callSpan, fmt.Sprintf("function %s expects %d argument(s), got %d", entryCl.chunk.Name, entryCl.chunk.NumParams, len(args)))
	}

	savedSP := v.sp
	bp := startSP
	numLocals := entryCl.chunk.NumLocals
	if numLocals < len(args) {
		numLocals = len(args)
	}
	v.ensureStack(bp + numLocals + 64)
	for i := 0; i < numLocals; i++ {
		v.stack[bp+i] = unitVM()
	}
	for i, a := range args {
		v.stack[bp+i] = a
	}
	v.sp = bp + numLocals

	if v.opts.RuntimeContracts && len(entryCl.chunk.Requires) > 0 {
		if err := v.checkContracts(entryCl.chunk.Requires, args, remap, v.sp, "requires", entryCl.chunk.Name, callSpan); err != nil {
			v.sp = savedSP
			return unitVM(), err
		}
	}

	v.frames = append(v.frames, frame{
		cl:     entryCl,
		chunk:  entryCl.chunk,
		code:   entryCl.chunk.Code,
		consts: entryCl.chunk.Consts,
		pc:     0,
		bp:     bp,
	})

	var steps int64
	maxSteps := int64(0)
	if v.Meter != nil {
		steps = v.Meter.Steps
		maxSteps = v.Meter.MaxSteps
	}
	defer func() {
		if v.Meter != nil {
			v.Meter.Steps = steps
		}
		if len(v.frames) > baseDepth {
			v.closeUpvalues(bp)
			v.frames = v.frames[:baseDepth]
			v.sp = savedSP
		}
	}()

	cur := &v.frames[len(v.frames)-1]
	code := cur.code
	consts := cur.consts

	syncFrame := func() {
		cur = &v.frames[len(v.frames)-1]
		code = cur.code
		consts = cur.consts
	}

	var ctx context.Context = v.opts.Ctx
	if ctx == nil && v.Meter != nil {
		ctx = v.Meter.Ctx
	}
	for {
		steps++
		if ctx != nil && (steps == 1 || steps&1023 == 0) {
			if err := ctx.Err(); err != nil {
				span := cur.chunk.LookupSpan(cur.pc)
				if v.Meter != nil {
					v.Meter.Steps = steps
				}
				v.closeUpvalues(bp)
				v.frames = v.frames[:baseDepth]
				v.sp = savedSP
				return unitVM(), runtimeErr("E_TIMEOUT", span, fmt.Sprintf("execution timed out or canceled: %v", err))
			}
		}
		if maxSteps > 0 && steps > maxSteps {
			span := cur.chunk.LookupSpan(cur.pc)
			v.closeUpvalues(bp)
			v.frames = v.frames[:baseDepth]
			v.sp = savedSP
			return unitVM(), runtimeErr("E_STEP_LIMIT", span, fmt.Sprintf("execution step limit exceeded (%d steps)", maxSteps))
		}

		pc := cur.pc
		op := Op(code[pc])
		cur.pc = pc + 1
		v.opCounts[op]++

		switch op {
		case OpConst:
			idx := readU16(code, cur.pc)
			cur.pc += 2
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = valFromValue(consts[idx])
			v.sp++

		case OpUnit:
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = unitVM()
			v.sp++

		case OpTrue:
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = boolVM(true)
			v.sp++

		case OpFalse:
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = boolVM(false)
			v.sp++

		case OpStatus:
			idx := readU16(code, cur.pc)
			cur.pc += 2
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = vmVal{tag: tagVal, v: consts[idx]}
			v.sp++

		case OpPop:
			v.sp--
			v.stack[v.sp] = vmVal{}

		case OpDup:
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = v.stack[v.sp-1]
			v.sp++

		case OpLine:
			cur.pc += 2

		case OpSymNew:
			idx := readU16(code, cur.pc)
			cur.pc += 2
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = vmVal{tag: tagVal, v: consts[idx]}
			v.sp++

		case OpGetLocal:
			slot := int(readU16(code, cur.pc))
			cur.pc += 2
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = v.stack[cur.bp+slot]
			v.sp++

		case OpBindLocal:
			slot := int(readU16(code, cur.pc))
			cur.pc += 2
			v.sp--
			if v.stack[v.sp].tag == tagDomainFn {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", v.stack[v.sp].v.(value.StringVal).V))
			}
			v.stack[cur.bp+slot] = v.stack[v.sp]

		case OpSetLocal:
			slot := int(readU16(code, cur.pc))
			cur.pc += 2
			if slot < len(cur.chunk.LocalMeta) {
				meta := cur.chunk.LocalMeta[slot]
				if meta.isConst || !meta.mutable {
					span := cur.chunk.LookupSpan(pc)
					v.frames = v.frames[:baseDepth]
					v.sp = savedSP
					return unitVM(), runtimeErr("E_IMMUTABLE", span, fmt.Sprintf("cannot assign to immutable binding %q", meta.name))
				}
			}
			v.sp--
			if v.stack[v.sp].tag == tagDomainFn {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", v.stack[v.sp].v.(value.StringVal).V))
			}
			v.stack[cur.bp+slot] = v.stack[v.sp]

		case OpGetGlobal:
			g := v.mapGlobal(readU16(code, cur.pc), remap)
			cur.pc += 2
			v.ensureStack(v.sp + 1)
			if int(g) < len(v.globalDefined) && v.globalDefined[g] {
				if v.isWorker && int(g) < len(v.globalMeta) && v.globalMeta[g].mutable {
					span := cur.chunk.LookupSpan(pc)
					return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel worker cannot capture mutable global binding %q", v.globalNames[g]))
				}
				v.stack[v.sp] = v.globals[g]
			} else if v.opts.DomainCall != nil && int(g) < len(v.globalNames) {
				name := v.globalNames[g]
				if isKnownDomainBuiltin(name) {
					v.stack[v.sp] = vmVal{tag: tagVal, v: &value.BuiltinVal{
						Name: name,
						Fn: func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
							out, ok, err := v.opts.DomainCall(name, ctx, args)
							if ok {
								return out, err
							}
							return nil, runtimeErr("E_UNDEFINED", ctx.Span, fmt.Sprintf("undefined identifier %q", name))
						},
					}}
				} else {
					v.stack[v.sp] = vmVal{tag: tagDomainFn, v: value.String(name)}
				}
			} else {
				name := "?"
				if int(g) < len(v.globalNames) {
					name = v.globalNames[g]
				}
				span := cur.chunk.LookupSpan(pc)
				v.frames = v.frames[:baseDepth]
				v.sp = savedSP
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", name))
			}
			v.sp++

		case OpDefGlobal:
			g := v.mapGlobal(readU16(code, cur.pc), remap)
			cur.pc += 2
			v.sp--
			if v.stack[v.sp].tag == tagDomainFn {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", v.stack[v.sp].v.(value.StringVal).V))
			}
			v.globals[g] = v.stack[v.sp]
			v.globalDefined[g] = true

		case OpSetGlobal:
			if v.isWorker {
				span := cur.chunk.LookupSpan(pc)
				v.frames = v.frames[:baseDepth]
				v.sp = savedSP
				return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, "parallel worker cannot mutate global binding")
			}
			g := v.mapGlobal(readU16(code, cur.pc), remap)
			cur.pc += 2
			if int(g) >= len(v.globalDefined) || !v.globalDefined[g] {
				name := "?"
				if int(g) < len(v.globalNames) {
					name = v.globalNames[g]
				}
				span := cur.chunk.LookupSpan(pc)
				v.frames = v.frames[:baseDepth]
				v.sp = savedSP
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined variable %q", name))
			}
			meta := v.globalMeta[g]
			if meta.isConst || !meta.mutable {
				span := cur.chunk.LookupSpan(pc)
				v.frames = v.frames[:baseDepth]
				v.sp = savedSP
				return unitVM(), runtimeErr("E_IMMUTABLE", span, fmt.Sprintf("cannot assign to immutable binding %q", meta.name))
			}
			v.sp--
			if v.stack[v.sp].tag == tagDomainFn {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", v.stack[v.sp].v.(value.StringVal).V))
			}
			v.globals[g] = v.stack[v.sp]

		case OpGetUpval:
			u := readU16(code, cur.pc)
			cur.pc += 2
			uv := cur.cl.upvals[u]
			if v.isWorker && uv.mutable && uv.owner != v {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot capture mutable binding %q", uv.name))
			}
			v.ensureStack(v.sp + 1)
			if uv.isClosed {
				v.stack[v.sp] = uv.closed
			} else {
				v.stack[v.sp] = v.stack[uv.stackIdx]
			}
			v.sp++

		case OpSetUpval:
			u := readU16(code, cur.pc)
			cur.pc += 2
			uv := cur.cl.upvals[u]
			if v.isWorker && uv.owner != v {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot mutate captured binding %q", uv.name))
			}
			if uv.isConst || !uv.mutable {
				span := cur.chunk.LookupSpan(pc)
				v.frames = v.frames[:baseDepth]
				v.sp = savedSP
				return unitVM(), runtimeErr("E_IMMUTABLE", span, fmt.Sprintf("cannot assign to immutable binding %q", uv.name))
			}
			v.sp--
			if v.stack[v.sp].tag == tagDomainFn {
				span := cur.chunk.LookupSpan(pc)
				return unitVM(), runtimeErr("E_UNDEFINED", span, fmt.Sprintf("undefined identifier %q", v.stack[v.sp].v.(value.StringVal).V))
			}
			if uv.isClosed {
				uv.closed = v.stack[v.sp]
			} else {
				v.stack[uv.stackIdx] = v.stack[v.sp]
			}

		case OpClosure:
			childIdx := readU16(code, cur.pc)
			cur.pc += 2
			child := cur.chunk.Children[childIdx]
			cl := &vmClosure{chunk: child, remap: remap}
			if len(child.Upvalues) > 0 {
				cl.upvals = make([]*upvalue, len(child.Upvalues))
				for i, desc := range child.Upvalues {
					if desc.IsLocal {
						cl.upvals[i] = v.captureUpvalue(cur.bp+int(desc.Index), slotMeta{
							mutable: desc.Mutable,
							isConst: desc.IsConst,
							name:    desc.Name,
						})
					} else {
						uv := cur.cl.upvals[desc.Index]
						if v.isWorker && uv.mutable && uv.owner != v {
							span := cur.chunk.LookupSpan(pc)
							return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot capture mutable binding %q", uv.name))
						}
						cl.upvals[i] = uv
					}
				}
			}
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = closureVM(cl)
			v.sp++

		case OpCloseUpval:
			slot := int(readU16(code, cur.pc))
			cur.pc += 2
			v.closeUpvalues(cur.bp + slot)

		case OpList:
			n := int(readU16(code, cur.pc))
			cur.pc += 2
			span := cur.chunk.LookupSpan(pc)
			if err := v.chargeAlloc(int64(n)*16, span); err != nil {
				return unitVM(), err
			}
			items := make([]value.Value, n)
			for i := n - 1; i >= 0; i-- {
				v.sp--
				iv, err := v.stack[v.sp].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				items[i] = iv
			}
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = vmVal{tag: tagVal, v: value.List(items)}
			v.sp++

		case OpTuple:
			n := int(readU16(code, cur.pc))
			cur.pc += 2
			span := cur.chunk.LookupSpan(pc)
			if err := v.chargeAlloc(int64(n)*16, span); err != nil {
				return unitVM(), err
			}
			items := make([]value.Value, n)
			for i := n - 1; i >= 0; i-- {
				v.sp--
				iv, err := v.stack[v.sp].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				items[i] = iv
			}
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = vmVal{tag: tagVal, v: value.Tuple(items)}
			v.sp++

		case OpMap:
			n := int(readU16(code, cur.pc))
			cur.pc += 2
			span := cur.chunk.LookupSpan(pc)
			if err := v.chargeAlloc(int64(n)*48, span); err != nil {
				return unitVM(), err
			}
			m := value.NewMapVal()
			base := v.sp - 2*n
			for i := 0; i < n; i++ {
				kv, err := v.stack[base+2*i].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				vv, err := v.stack[base+2*i+1].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				if err := m.SetEntry(kv, vv); err != nil {
					return unitVM(), err
				}
			}
			v.sp = base
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = vmVal{tag: tagVal, v: m}
			v.sp++

		case OpRecord:
			tidx := readU16(code, cur.pc)
			n := int(readU16(code, cur.pc+2))
			cur.pc += 4
			span := cur.chunk.LookupSpan(pc)
			tname := consts[tidx].(value.StringVal).V
			fields := make(map[string]value.Value, n)
			order := make([]string, n)
			base := v.sp - 2*n
			for i := 0; i < n; i++ {
				k := v.stack[base+2*i].v.(value.StringVal).V
				fv, err := v.stack[base+2*i+1].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				fields[k] = fv
				order[i] = k
			}
			v.sp = base
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = vmVal{tag: tagVal, v: value.NewRecordVal(tname, fields, order)}
			v.sp++

		case OpADT:
			sidx := readU16(code, cur.pc)
			flags := readU16(code, cur.pc+2)
			cur.pc += 4
			span := cur.chunk.LookupSpan(pc)
			spec := consts[sidx].(value.StringVal).V
			typeName, variantName, _ := strings.Cut(spec, "\x00")
			isRecord := (flags & 0x8000) != 0
			n := int(flags & 0x7FFF)
			if isRecord {
				named := make(map[string]value.Value, n)
				order := make([]string, n)
				base := v.sp - 2*n
				for i := 0; i < n; i++ {
					k := v.stack[base+2*i].v.(value.StringVal).V
					fv, err := v.stack[base+2*i+1].toValue(v, span)
					if err != nil {
						return unitVM(), err
					}
					named[k] = fv
					order[i] = k
				}
				v.sp = base
				v.ensureStack(v.sp + 1)
				v.stack[v.sp] = vmVal{tag: tagVal, v: &value.ADTVal{
					TypeName:   typeName,
					Variant:    variantName,
					FieldNames: order,
					Named:      named,
				}}
				v.sp++
			} else {
				var fields []value.Value
				if n > 0 {
					fields = make([]value.Value, n)
					for i := n - 1; i >= 0; i-- {
						v.sp--
						fv, err := v.stack[v.sp].toValue(v, span)
						if err != nil {
							return unitVM(), err
						}
						fields[i] = fv
					}
				}
				v.ensureStack(v.sp + 1)
				v.stack[v.sp] = vmVal{tag: tagVal, v: &value.ADTVal{
					TypeName: typeName,
					Variant:  variantName,
					Fields:   fields,
				}}
				v.sp++
			}

		case OpGetField:
			fidx := readU16(code, cur.pc)
			cur.pc += 2
			field := consts[fidx].(value.StringVal).V
			span := cur.chunk.LookupSpan(pc)
			v.sp--
			tgt, err := v.stack[v.sp].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			out, err := evalField(tgt, field, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpIndex:
			span := cur.chunk.LookupSpan(pc)
			v.sp -= 2
			tgt, err := v.stack[v.sp].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			idx, err := v.stack[v.sp+1].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			out, err := evalIndex(tgt, idx, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpRange:
			incl := code[cur.pc] != 0
			cur.pc++
			span := cur.chunk.LookupSpan(pc)
			v.sp -= 2
			loV := v.stack[v.sp]
			hiV := v.stack[v.sp+1]
			if loV.tag == tagI64 && hiV.tag == tagI64 {
				v.stack[v.sp] = vmVal{tag: tagRange, rngLo: loV.i64, rngHi: hiV.i64, rngIncl: incl}
				v.sp++
				continue
			}
			lv, err := loV.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			rv, err := hiV.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			li, ok1 := lv.(value.IntVal)
			ri, ok2 := rv.(value.IntVal)
			if !ok1 || !ok2 {
				return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, "range bounds must be Int")
			}
			lo, err := li.V.ToInt64()
			if err != nil {
				return unitVM(), runtimeErr("E_RUNTIME_DOMAIN", span, "range start overflows int64")
			}
			hi, err := ri.V.ToInt64()
			if err != nil {
				return unitVM(), runtimeErr("E_RUNTIME_DOMAIN", span, "range end overflows int64")
			}
			v.stack[v.sp] = vmVal{tag: tagRange, rngLo: lo, rngHi: hi, rngIncl: incl}
			v.sp++

		case OpQtyNew:
			idx := readU16(code, cur.pc)
			cur.pc += 2
			tmpl := consts[idx].(value.QtyVal)
			span := cur.chunk.LookupSpan(pc)
			v.sp--
			mag, err := v.stack[v.sp].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			scaled, err := applyUnitScale(mag, tmpl.DisplayScale, tmpl.DisplayFactor, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = vmVal{tag: tagVal, v: value.Qty(scaled, tmpl.Dim, tmpl.Unit)}
			v.sp++

		case OpUnitConv:
			idx := readU16(code, cur.pc)
			cur.pc += 2
			tmpl := consts[idx].(value.QtyVal)
			span := cur.chunk.LookupSpan(pc)
			v.sp--
			lhs, err := v.stack[v.sp].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			out, err := convertToUnit(lhs, tmpl, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = vmVal{tag: tagVal, v: out}
			v.sp++

		case OpNeg:
			top := v.stack[v.sp-1]
			if top.tag == tagI64 {
				if top.i64 != math.MinInt64 {
					v.stack[v.sp-1] = i64VM(-top.i64)
					continue
				}
			} else if top.tag == tagF64 {
				v.stack[v.sp-1] = f64VM(-top.f64)
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			val, err := top.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			out, err := v.evalUnary("-", val, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp-1] = valFromValue(out)

		case OpNot:
			top := v.stack[v.sp-1]
			if top.tag == tagBool {
				v.stack[v.sp-1] = boolVM(!top.b)
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			val, err := top.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			out, err := v.evalUnary("!", val, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp-1] = valFromValue(out)

		case OpAddI64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagI64 && b.tag == tagI64 {
				sum := a.i64 + b.i64
				if (a.i64^b.i64) < 0 || (a.i64^sum) >= 0 {
					v.stack[v.sp] = i64VM(sum)
					v.sp++
					continue
				}
				// Transparent signed int64 overflow fallback to *num.Int.
				v.stack[v.sp] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a.i64).Add(num.NewInt(b.i64)))}
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("+", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpSubI64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagI64 && b.tag == tagI64 {
				diff := a.i64 - b.i64
				if (a.i64^b.i64) >= 0 || (a.i64^diff) >= 0 {
					v.stack[v.sp] = i64VM(diff)
					v.sp++
					continue
				}
				v.stack[v.sp] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a.i64).Sub(num.NewInt(b.i64)))}
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("-", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpMulI64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagI64 && b.tag == tagI64 {
				if p, ok := mulI64Exact(a.i64, b.i64); ok {
					v.stack[v.sp] = i64VM(p)
					v.sp++
					continue
				}
				v.stack[v.sp] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a.i64).Mul(num.NewInt(b.i64)))}
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("*", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpLtI64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagI64 && b.tag == tagI64 {
				v.stack[v.sp] = boolVM(a.i64 < b.i64)
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			ok, err := evalCmp("<", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = boolVM(ok)
			v.sp++

		case OpAddF64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagF64 && b.tag == tagF64 {
				v.stack[v.sp] = f64VM(a.f64 + b.f64)
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("+", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpSubF64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagF64 && b.tag == tagF64 {
				v.stack[v.sp] = f64VM(a.f64 - b.f64)
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("-", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpMulF64:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			if a.tag == tagF64 && b.tag == tagF64 {
				v.stack[v.sp] = f64VM(a.f64 * b.f64)
				v.sp++
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("*", a.toValueNoErr(v), b.toValueNoErr(v), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpLoopIncI64:
			slot := int(readU16(code, cur.pc))
			step := int64(int16(readU16(code, cur.pc+2)))
			cur.pc += 4
			idx := cur.bp + slot
			if v.stack[idx].tag == tagI64 {
				a := v.stack[idx].i64
				sum := a + step
				if (a^step) < 0 || (a^sum) >= 0 {
					v.stack[idx].i64 = sum
					continue
				}
				v.stack[idx] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a).Add(num.NewInt(step)))}
				continue
			}
			span := cur.chunk.LookupSpan(pc)
			out, err := v.evalArith("+", v.stack[idx].toValueNoErr(v), value.Int64(step), span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[idx] = valFromValue(out)

		case OpAdd, OpSub, OpMul, OpDiv, OpMod, OpPow:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			// Fast inline i64 paths for generic OpAdd/OpSub/OpMul as well.
			if a.tag == tagI64 && b.tag == tagI64 {
				switch op {
				case OpAdd:
					sum := a.i64 + b.i64
					if (a.i64^b.i64) < 0 || (a.i64^sum) >= 0 {
						v.stack[v.sp] = i64VM(sum)
						v.sp++
						continue
					}
					v.stack[v.sp] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a.i64).Add(num.NewInt(b.i64)))}
					v.sp++
					continue
				case OpSub:
					diff := a.i64 - b.i64
					if (a.i64^b.i64) >= 0 || (a.i64^diff) >= 0 {
						v.stack[v.sp] = i64VM(diff)
						v.sp++
						continue
					}
					v.stack[v.sp] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a.i64).Sub(num.NewInt(b.i64)))}
					v.sp++
					continue
				case OpMul:
					if p, ok := mulI64Exact(a.i64, b.i64); ok {
						v.stack[v.sp] = i64VM(p)
						v.sp++
						continue
					}
					v.stack[v.sp] = vmVal{tag: tagVal, v: value.Int(num.NewInt(a.i64).Mul(num.NewInt(b.i64)))}
					v.sp++
					continue
				case OpMod:
					if b.i64 != 0 && !(a.i64 == math.MinInt64 && b.i64 == -1) {
						v.stack[v.sp] = i64VM(a.i64 % b.i64)
						v.sp++
						continue
					}
				}
			}
			span := cur.chunk.LookupSpan(pc)
			var opStr string
			switch op {
			case OpAdd:
				opStr = "+"
			case OpSub:
				opStr = "-"
			case OpMul:
				opStr = "*"
			case OpDiv:
				opStr = "/"
			case OpMod:
				opStr = "%"
			case OpPow:
				opStr = "^"
			}
			lv, err := a.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			rv, err := b.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			out, err := v.evalArith(opStr, lv, rv, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		case OpEq, OpNe:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			var eq bool
			if a.tag == tagI64 && b.tag == tagI64 {
				eq = a.i64 == b.i64
			} else if a.tag == tagF64 && b.tag == tagF64 {
				eq = a.f64 == b.f64
			} else if a.tag == tagBool && b.tag == tagBool {
				eq = a.b == b.b
			} else if a.tag == tagUnit && b.tag == tagUnit {
				eq = true
			} else {
				span := cur.chunk.LookupSpan(pc)
				lv, err := a.toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				rv, err := b.toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				eq, err = value.Equal(lv, rv)
				if err != nil {
					return unitVM(), err
				}
			}
			if op == OpNe {
				eq = !eq
			}
			v.stack[v.sp] = boolVM(eq)
			v.sp++

		case OpLt, OpLe, OpGt, OpGe:
			v.sp -= 2
			a := v.stack[v.sp]
			b := v.stack[v.sp+1]
			var res bool
			if a.tag == tagI64 && b.tag == tagI64 {
				switch op {
				case OpLt:
					res = a.i64 < b.i64
				case OpLe:
					res = a.i64 <= b.i64
				case OpGt:
					res = a.i64 > b.i64
				case OpGe:
					res = a.i64 >= b.i64
				}
			} else {
				span := cur.chunk.LookupSpan(pc)
				var opStr string
				switch op {
				case OpLt:
					opStr = "<"
				case OpLe:
					opStr = "<="
				case OpGt:
					opStr = ">"
				case OpGe:
					opStr = ">="
				}
				lv, err := a.toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				rv, err := b.toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				res, err = evalCmp(opStr, lv, rv, span)
				if err != nil {
					return unitVM(), err
				}
			}
			v.stack[v.sp] = boolVM(res)
			v.sp++

		case OpIn:
			v.sp -= 2
			span := cur.chunk.LookupSpan(pc)
			lv, err := v.stack[v.sp].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			rv, err := v.stack[v.sp+1].toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			found, err := evalIn(lv, rv, span)
			if err != nil {
				return unitVM(), err
			}
			v.stack[v.sp] = boolVM(found)
			v.sp++

		case OpJump:
			off := readU32(code, cur.pc)
			cur.pc += 4 + int(off)

		case OpJumpIfFalse:
			off := readU32(code, cur.pc)
			cur.pc += 4
			v.sp--
			cond := v.stack[v.sp]
			var bv bool
			if cond.tag == tagBool {
				bv = cond.b
			} else {
				span := cur.chunk.LookupSpan(pc)
				if cond.tag == tagVal {
					if _, isIV := cond.v.(value.IntervalVal); isIV {
						return unitVM(), runtimeErr("E_INTERVAL_COERCE", span, "interval comparison cannot silently coerce to Bool")
					}
					if b, ok := cond.v.(value.BoolVal); ok {
						bv = b.V
					} else {
						return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("expected Bool, got %s", cond.v.Kind()))
					}
				} else {
					return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, "expected Bool")
				}
			}
			if !bv {
				cur.pc += int(off)
			}

		case OpJumpIfTrue:
			off := readU32(code, cur.pc)
			cur.pc += 4
			v.sp--
			cond := v.stack[v.sp]
			var bv bool
			if cond.tag == tagBool {
				bv = cond.b
			} else {
				span := cur.chunk.LookupSpan(pc)
				if cond.tag == tagVal {
					if _, isIV := cond.v.(value.IntervalVal); isIV {
						return unitVM(), runtimeErr("E_INTERVAL_COERCE", span, "interval comparison cannot silently coerce to Bool")
					}
					if b, ok := cond.v.(value.BoolVal); ok {
						bv = b.V
					} else {
						return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("expected Bool, got %s", cond.v.Kind()))
					}
				} else {
					return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, "expected Bool")
				}
			}
			if bv {
				cur.pc += int(off)
			}

		case OpLoop:
			off := readU32(code, cur.pc)
			cur.pc = cur.pc + 4 - int(off)

		case OpIterInit:
			span := cur.chunk.LookupSpan(pc)
			top := v.stack[v.sp-1]
			if top.tag == tagRange {
				v.stack[v.sp-1] = vmVal{tag: tagIter, iter: &vmIter{
					kind:      iterRange,
					cur:       top.rngLo,
					hi:        top.rngHi,
					inclusive: top.rngIncl,
				}}
				continue
			}
			iv, err := top.toValue(v, span)
			if err != nil {
				return unitVM(), err
			}
			switch x := iv.(type) {
			case value.ListVal:
				v.stack[v.sp-1] = vmVal{tag: tagIter, iter: &vmIter{kind: iterSlice, items: x.Items}}
			case value.TupleVal:
				v.stack[v.sp-1] = vmVal{tag: tagIter, iter: &vmIter{kind: iterSlice, items: x.Items}}
			case *value.MapVal:
				ks := make([]value.Value, 0, len(x.Order))
				for _, ck := range x.Order {
					ks = append(ks, x.Keys[ck])
				}
				v.stack[v.sp-1] = vmVal{tag: tagIter, iter: &vmIter{kind: iterSlice, items: ks}}
			case value.StringVal:
				v.stack[v.sp-1] = vmVal{tag: tagIter, iter: &vmIter{kind: iterRunes, runes: []rune(x.V)}}
			default:
				return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("value of type %s is not iterable", iv.Kind()))
			}

		case OpIterNext:
			off := readU32(code, cur.pc)
			cur.pc += 4
			v.sp--
			it := v.stack[v.sp].iter
			switch it.kind {
			case iterRange:
				if it.done {
					cur.pc += int(off)
					continue
				}
				if it.inclusive {
					if it.cur > it.hi {
						it.done = true
						cur.pc += int(off)
						continue
					}
				} else {
					if it.cur >= it.hi {
						it.done = true
						cur.pc += int(off)
						continue
					}
				}
				v.ensureStack(v.sp + 1)
				v.stack[v.sp] = i64VM(it.cur)
				v.sp++
				if it.cur == it.hi {
					it.done = true
				} else {
					it.cur++
				}
			case iterSlice:
				if it.pos >= len(it.items) {
					cur.pc += int(off)
					continue
				}
				v.ensureStack(v.sp + 1)
				v.stack[v.sp] = valFromValue(it.items[it.pos])
				v.sp++
				it.pos++
			case iterRunes:
				if it.pos >= len(it.runes) {
					cur.pc += int(off)
					continue
				}
				v.ensureStack(v.sp + 1)
				v.stack[v.sp] = vmVal{tag: tagVal, v: value.String(string(it.runes[it.pos]))}
				v.sp++
				it.pos++
			}

		case OpCall:
			argc := int(code[cur.pc])
			cur.pc++
			span := cur.chunk.LookupSpan(pc)
			calleeIdx := v.sp - argc - 1
			callee := v.stack[calleeIdx]
			if callee.tag == tagClosure {
				cl := callee.cl
				if v.isWorker {
					if badName, bad := v.closureHasMutableCapture(cl, v, nil); bad {
						return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot capture mutable binding %q", badName))
					}
				}
				if argc != cl.chunk.NumParams {
					return unitVM(), runtimeErr("E_ARITY", span, fmt.Sprintf("function %s expects %d argument(s), got %d", cl.chunk.Name, cl.chunk.NumParams, argc))
				}
				if len(v.frames) >= v.MaxDepth {
					return unitVM(), runtimeErr("E_STACK_OVERFLOW", span, fmt.Sprintf("maximum call depth (%d) exceeded", v.MaxDepth))
				}
				newBP := calleeIdx + 1
				if v.opts.RuntimeContracts && len(cl.chunk.Requires) > 0 {
					reqArgs := make([]vmVal, argc)
					copy(reqArgs, v.stack[newBP:newBP+argc])
					if err := v.checkContracts(cl.chunk.Requires, reqArgs, remap, v.sp, "requires", cl.chunk.Name, span); err != nil {
						return unitVM(), err
					}
				}
				numLoc := cl.chunk.NumLocals
				if numLoc < argc {
					numLoc = argc
				}
				v.ensureStack(newBP + numLoc + 64)
				for i := argc; i < numLoc; i++ {
					v.stack[newBP+i] = unitVM()
				}
				v.sp = newBP + numLoc
				v.frames = append(v.frames, frame{
					cl:     cl,
					chunk:  cl.chunk,
					code:   cl.chunk.Code,
					consts: cl.chunk.Consts,
					pc:     0,
					bp:     newBP,
				})
				syncFrame()
				continue
			}
			// Builtin / DomainCall path
			var bval *value.BuiltinVal
			if callee.tag == tagDomainFn {
				name := callee.v.(value.StringVal).V
				bval = &value.BuiltinVal{
					Name: name,
					Fn: func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
						out, ok, err := v.opts.DomainCall(name, ctx, args)
						if ok {
							return out, err
						}
						return nil, runtimeErr("E_UNDEFINED", ctx.Span, fmt.Sprintf("undefined identifier %q", name))
					},
				}
			} else {
				cv, err := callee.toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				var ok bool
				bval, ok = cv.(*value.BuiltinVal)
				if !ok {
					return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("value of type %s is not callable", cv.Kind()))
				}
			}
			argsSlice := make([]value.Value, argc)
			for i := 0; i < argc; i++ {
				av, err := v.stack[calleeIdx+1+i].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				argsSlice[i] = av
			}
			if (v.opts.Sandbox || (v.Meter != nil && v.Meter.Sandbox)) && bval.Name == "plot_svg" {
				return unitVM(), runtimeErr("E_SANDBOX_DENIED", span, "plot_svg() is denied in sandbox mode (filesystem write disabled)")
			}
			if bval.Name == "range" && v.MaxAllocBytes > 0 && len(argsSlice) >= 2 {
				if loV, ok1 := argsSlice[0].(value.IntVal); ok1 {
					if hiV, ok2 := argsSlice[1].(value.IntVal); ok2 {
						if lo, e1 := loV.V.ToInt64(); e1 == nil {
							if hi, e2 := hiV.V.ToInt64(); e2 == nil {
								step := int64(1)
								if len(argsSlice) >= 3 {
									if sv, ok3 := argsSlice[2].(value.IntVal); ok3 {
										if st, e3 := sv.V.ToInt64(); e3 == nil && st != 0 {
											step = st
										}
									}
								}
								spanLen := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
								var count *big.Int
								if step > 0 && spanLen.Sign() > 0 {
									st := big.NewInt(step)
									count = new(big.Int).Quo(new(big.Int).Add(spanLen, new(big.Int).Sub(st, big.NewInt(1))), st)
								} else if step < 0 && spanLen.Sign() < 0 {
									spanLen.Neg(spanLen)
									st := big.NewInt(-step)
									count = new(big.Int).Quo(new(big.Int).Add(spanLen, new(big.Int).Sub(st, big.NewInt(1))), st)
								}
								if count != nil && count.Cmp(big.NewInt(maxRangeLen)) <= 0 {
									if err := v.chargeAlloc(count.Int64()*16, span); err != nil {
										return unitVM(), err
									}
								}
							}
						}
					}
				}
			}
			if v.Meter != nil {
				v.Meter.Steps = steps
				v.Meter.AllocBytes = v.allocBytes
			}
			res, err := bval.Fn(v.callCtx(span), argsSlice)
			v.flushDomainObls()
			if v.Meter != nil {
				steps = v.Meter.Steps
				v.allocBytes = v.Meter.AllocBytes
			}
			if err != nil {
				return unitVM(), err
			}
			if v.stdoutErr != nil {
				if ep := v.stdoutErr.Load(); ep != nil {
					return unitVM(), *ep
				}
			}
			syncFrame()
			v.sp = calleeIdx
			v.stack[v.sp] = valFromValue(res)
			v.sp++

		case OpTailCall:
			argc := int(code[cur.pc])
			cur.pc++
			span := cur.chunk.LookupSpan(pc)
			calleeIdx := v.sp - argc - 1
			callee := v.stack[calleeIdx]
			if callee.tag == tagClosure {
				cl := callee.cl
				if v.isWorker {
					if badName, bad := v.closureHasMutableCapture(cl, v, nil); bad {
						return unitVM(), runtimeErr("E_PAR_MUTABLE_CAPTURE", span, fmt.Sprintf("parallel closure cannot capture mutable binding %q", badName))
					}
				}
				if argc != cl.chunk.NumParams {
					return unitVM(), runtimeErr("E_ARITY", span, fmt.Sprintf("function %s expects %d argument(s), got %d", cl.chunk.Name, cl.chunk.NumParams, argc))
				}
				if v.opts.RuntimeContracts && len(cur.chunk.Ensures) > 0 {
					callArgs := make([]vmVal, argc)
					copy(callArgs, v.stack[calleeIdx+1:calleeIdx+1+argc])
					if v.Meter != nil {
						v.Meter.Steps = steps
					}
					resVal, err := v.runFrame(cl, callArgs, remap, v.sp, span)
					if v.Meter != nil {
						steps = v.Meter.Steps
					}
					if err != nil {
						return unitVM(), err
					}
					syncFrame()
					np := cur.chunk.NumParams
					ensArgs := make([]vmVal, np+1)
					copy(ensArgs[:np], v.stack[cur.bp:cur.bp+np])
					ensArgs[np] = resVal
					if err := v.checkContracts(cur.chunk.Ensures, ensArgs, remap, v.sp, "ensures", cur.chunk.Name, span); err != nil {
						return unitVM(), err
					}
					syncFrame()
					v.closeUpvalues(cur.bp)
					retSlot := cur.bp - 1
					v.frames = v.frames[:len(v.frames)-1]
					if len(v.frames) == baseDepth {
						v.sp = savedSP
						return resVal, nil
					}
					v.sp = retSlot
					v.stack[v.sp] = resVal
					v.sp++
					syncFrame()
					continue
				}
				// Reuse current frame in place — ZERO stack growth!
				v.closeUpvalues(cur.bp)
				for i := 0; i < argc; i++ {
					v.stack[cur.bp+i] = v.stack[calleeIdx+1+i]
				}
				numLoc := cl.chunk.NumLocals
				if numLoc < argc {
					numLoc = argc
				}
				v.ensureStack(cur.bp + numLoc + 64)
				for i := argc; i < numLoc; i++ {
					v.stack[cur.bp+i] = unitVM()
				}
				v.sp = cur.bp + numLoc
				if v.opts.RuntimeContracts && len(cl.chunk.Requires) > 0 {
					reqArgs := make([]vmVal, argc)
					copy(reqArgs, v.stack[cur.bp:cur.bp+argc])
					if err := v.checkContracts(cl.chunk.Requires, reqArgs, remap, v.sp, "requires", cl.chunk.Name, span); err != nil {
						return unitVM(), err
					}
					syncFrame()
				}
				cur.cl = cl
				cur.chunk = cl.chunk
				cur.code = cl.chunk.Code
				cur.consts = cl.chunk.Consts
				cur.pc = 0
				code = cur.code
				consts = cur.consts
				continue
			}
			// Non-closure tail call: invoke builtin and return its result immediately.
			var bval *value.BuiltinVal
			if callee.tag == tagDomainFn {
				name := callee.v.(value.StringVal).V
				bval = &value.BuiltinVal{
					Name: name,
					Fn: func(ctx *value.CallContext, args []value.Value) (value.Value, error) {
						out, ok, err := v.opts.DomainCall(name, ctx, args)
						if ok {
							return out, err
						}
						return nil, runtimeErr("E_UNDEFINED", ctx.Span, fmt.Sprintf("undefined identifier %q", name))
					},
				}
			} else {
				cv, err := callee.toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				var ok bool
				bval, ok = cv.(*value.BuiltinVal)
				if !ok {
					return unitVM(), runtimeErr("E_TYPE_MISMATCH", span, fmt.Sprintf("value of type %s is not callable", cv.Kind()))
				}
			}
			argsSlice := make([]value.Value, argc)
			for i := 0; i < argc; i++ {
				av, err := v.stack[calleeIdx+1+i].toValue(v, span)
				if err != nil {
					return unitVM(), err
				}
				argsSlice[i] = av
			}
			if (v.opts.Sandbox || (v.Meter != nil && v.Meter.Sandbox)) && bval.Name == "plot_svg" {
				return unitVM(), runtimeErr("E_SANDBOX_DENIED", span, "plot_svg() is denied in sandbox mode (filesystem write disabled)")
			}
			if bval.Name == "range" && v.MaxAllocBytes > 0 && len(argsSlice) >= 2 {
				if loV, ok1 := argsSlice[0].(value.IntVal); ok1 {
					if hiV, ok2 := argsSlice[1].(value.IntVal); ok2 {
						if lo, e1 := loV.V.ToInt64(); e1 == nil {
							if hi, e2 := hiV.V.ToInt64(); e2 == nil {
								step := int64(1)
								if len(argsSlice) >= 3 {
									if sv, ok3 := argsSlice[2].(value.IntVal); ok3 {
										if st, e3 := sv.V.ToInt64(); e3 == nil && st != 0 {
											step = st
										}
									}
								}
								spanLen := new(big.Int).Sub(big.NewInt(hi), big.NewInt(lo))
								var count *big.Int
								if step > 0 && spanLen.Sign() > 0 {
									st := big.NewInt(step)
									count = new(big.Int).Quo(new(big.Int).Add(spanLen, new(big.Int).Sub(st, big.NewInt(1))), st)
								} else if step < 0 && spanLen.Sign() < 0 {
									spanLen.Neg(spanLen)
									st := big.NewInt(-step)
									count = new(big.Int).Quo(new(big.Int).Add(spanLen, new(big.Int).Sub(st, big.NewInt(1))), st)
								}
								if count != nil && count.Cmp(big.NewInt(maxRangeLen)) <= 0 {
									if err := v.chargeAlloc(count.Int64()*16, span); err != nil {
										return unitVM(), err
									}
								}
							}
						}
					}
				}
			}
			if v.Meter != nil {
				v.Meter.Steps = steps
				v.Meter.AllocBytes = v.allocBytes
			}
			res, err := bval.Fn(v.callCtx(span), argsSlice)
			v.flushDomainObls()
			if v.Meter != nil {
				steps = v.Meter.Steps
				v.allocBytes = v.Meter.AllocBytes
			}
			if err != nil {
				return unitVM(), err
			}
			if v.stdoutErr != nil {
				if ep := v.stdoutErr.Load(); ep != nil {
					return unitVM(), *ep
				}
			}
			syncFrame()
			resVal := valFromValue(res)
			if v.opts.RuntimeContracts && len(cur.chunk.Ensures) > 0 {
				np := cur.chunk.NumParams
				ensArgs := make([]vmVal, np+1)
				copy(ensArgs[:np], v.stack[cur.bp:cur.bp+np])
				ensArgs[np] = resVal
				if err := v.checkContracts(cur.chunk.Ensures, ensArgs, remap, v.sp, "ensures", cur.chunk.Name, span); err != nil {
					return unitVM(), err
				}
				syncFrame()
			}
			v.closeUpvalues(cur.bp)
			retSlot := cur.bp - 1
			v.frames = v.frames[:len(v.frames)-1]
			if len(v.frames) == baseDepth {
				v.sp = savedSP
				return resVal, nil
			}
			v.sp = retSlot
			v.stack[v.sp] = resVal
			v.sp++
			syncFrame()

		case OpReturn:
			v.sp--
			retVal := v.stack[v.sp]
			if v.opts.RuntimeContracts && len(cur.chunk.Ensures) > 0 {
				np := cur.chunk.NumParams
				ensArgs := make([]vmVal, np+1)
				copy(ensArgs[:np], v.stack[cur.bp:cur.bp+np])
				ensArgs[np] = retVal
				if err := v.checkContracts(cur.chunk.Ensures, ensArgs, remap, v.sp, "ensures", cur.chunk.Name, cur.chunk.LookupSpan(pc)); err != nil {
					return unitVM(), err
				}
				syncFrame()
			}
			v.closeUpvalues(cur.bp)
			retSlot := cur.bp - 1
			v.frames = v.frames[:len(v.frames)-1]
			if len(v.frames) == baseDepth {
				v.sp = savedSP
				return retVal, nil
			}
			v.sp = retSlot
			v.stack[v.sp] = retVal
			v.sp++
			syncFrame()

		// --- Pattern Matching ---
		case OpTestADT:
			nidx := readU16(code, cur.pc)
			arity := readU16(code, cur.pc+2)
			cur.pc += 4
			name := consts[nidx].(value.StringVal).V
			v.sp--
			tv := v.stack[v.sp]
			matched := false
			if tv.tag == tagVal {
				if av, ok := tv.v.(*value.ADTVal); ok && av.Variant == name {
					if arity == 0xFFFF {
						matched = true
					} else if len(av.Fields) == int(arity) && len(av.Named) == 0 {
						matched = true
					}
				}
			}
			v.stack[v.sp] = boolVM(matched)
			v.sp++

		case OpTestRecord:
			sidx := readU16(code, cur.pc)
			_ = readU16(code, cur.pc+2)
			cur.pc += 4
			spec := consts[sidx].(value.StringVal).V
			parts := strings.Split(spec, "\x00")
			typeName := parts[0]
			reqFields := parts[1:]
			v.sp--
			tv := v.stack[v.sp]
			matched := false
			if tv.tag == tagVal {
				switch rv := tv.v.(type) {
				case *value.RecordVal:
					if typeName == "" || rv.TypeName == "" || rv.TypeName == typeName {
						matched = true
						for _, f := range reqFields {
							if _, ok := rv.Get(f); !ok {
								matched = false
								break
							}
						}
					}
				case *value.ADTVal:
					if (typeName == "" || rv.Variant == typeName) && rv.Named != nil {
						matched = true
						for _, f := range reqFields {
							if _, ok := rv.Named[f]; !ok {
								matched = false
								break
							}
						}
					}
				}
			}
			v.stack[v.sp] = boolVM(matched)
			v.sp++

		case OpTestTuple:
			wantLen := int(readU16(code, cur.pc))
			cur.pc += 2
			v.sp--
			tv := v.stack[v.sp]
			matched := false
			if tv.tag == tagVal {
				if tup, ok := tv.v.(value.TupleVal); ok && len(tup.Items) == wantLen {
					matched = true
				}
			}
			v.stack[v.sp] = boolVM(matched)
			v.sp++

		case OpTestListLen:
			wantLen := int(readU16(code, cur.pc))
			hasRest := readU16(code, cur.pc+2) != 0
			cur.pc += 4
			v.sp--
			tv := v.stack[v.sp]
			matched := false
			if tv.tag == tagVal {
				if lv, ok := tv.v.(value.ListVal); ok {
					if hasRest {
						matched = len(lv.Items) >= wantLen
					} else {
						matched = len(lv.Items) == wantLen
					}
				}
			}
			v.stack[v.sp] = boolVM(matched)
			v.sp++

		case OpSliceRest:
			start := int(readU16(code, cur.pc))
			cur.pc += 2
			v.sp--
			lv := v.stack[v.sp].v.(value.ListVal)
			rest := make([]value.Value, len(lv.Items)-start)
			copy(rest, lv.Items[start:])
			v.stack[v.sp] = vmVal{tag: tagVal, v: value.List(rest)}
			v.sp++

		case OpMatchLit:
			cidx := readU16(code, cur.pc)
			cur.pc += 2
			v.sp--
			tv := v.stack[v.sp].toValueNoErr(v)
			eq, err := value.Equal(consts[cidx], tv)
			v.stack[v.sp] = boolVM(err == nil && eq)
			v.sp++

		case OpMatchFail:
			span := cur.chunk.LookupSpan(pc)
			v.sp--
			tv := v.stack[v.sp].toValueNoErr(v)
			if s, ok := tv.(value.StringVal); ok && strings.HasPrefix(s.V, "\x00assert:") {
				return unitVM(), runtimeErr("E_RUNTIME_ASSERT", span, strings.TrimPrefix(s.V, "\x00assert:"))
			}
			return unitVM(), runtimeErr("E_MATCH_NONEXHAUSTIVE", span, fmt.Sprintf("non-exhaustive match on value %s", value.FormatRepr(tv)))

		// --- Domain AST Node Bridges ---
		case OpReason, OpTheorem, OpSolve, OpSimulate, OpMech, OpQuant:
			idx := int(readU32(code, cur.pc))
			cur.pc += 4
			span := cur.chunk.LookupSpan(pc)
			if idx < 0 || idx >= len(v.domainNodes) {
				return unitVM(), runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("invalid domain node index %d", idx))
			}
			entry := v.domainNodes[idx]
			if v.opts.DomainNode == nil {
				return unitVM(), runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("domain construct %q requires Options.DomainNode bridge", entry.Kind))
			}
			env := v.materializeEnv(cur)
			if v.Meter != nil {
				v.Meter.Steps = steps
			}
			recObl := func(o kernel.Obligation) {
				v.Obligations = append(v.Obligations, o)
			}
			out, handled, err := v.opts.DomainNode(entry.Kind, entry.Node, env, v.callCtx(span), recObl)
			if v.Meter != nil {
				steps = v.Meter.Steps
			}
			if err != nil {
				return unitVM(), err
			}
			if !handled {
				return unitVM(), runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("domain construct %q was not handled by DomainNode bridge", entry.Kind))
			}
			v.ensureStack(v.sp + 1)
			v.stack[v.sp] = valFromValue(out)
			v.sp++

		default:
			span := cur.chunk.LookupSpan(pc)
			return unitVM(), runtimeErr("E_RUNTIME_DOMAIN", span, fmt.Sprintf("unimplemented VM opcode %s", op.String()))
		}
	}
}

func mulI64Exact(a, b int64) (int64, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	p := a * b
	if a == math.MinInt64 && b == -1 {
		return 0, false
	}
	if p/a != b {
		return 0, false
	}
	return p, true
}

// Keep unused imports check clean.
var _ = big.NewInt
