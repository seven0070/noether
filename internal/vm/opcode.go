package vm

import (
	"encoding/binary"
	"fmt"
	"strings"

	"noether/internal/diag"
	"noether/internal/value"
)

// Op is a 1-byte bytecode instruction opcode.
type Op byte

const (
	// Data / stack ops
	OpConst Op = iota
	OpUnit
	OpTrue
	OpFalse
	OpStatus
	OpPop
	OpDup
	OpLine
	OpSymNew

	// Variable & closure ops
	OpGetLocal
	OpSetLocal
	OpGetGlobal
	OpSetGlobal
	OpDefGlobal
	OpGetUpval
	OpSetUpval
	OpClosure
	OpCloseUpval

	// Container & unit ops
	OpList
	OpTuple
	OpMap
	OpRecord
	OpADT
	OpGetField
	OpIndex
	OpRange
	OpQtyNew
	OpUnitConv

	// Arithmetic, comparison, and logic ops
	OpNeg
	OpNot
	OpAdd
	OpSub
	OpMul
	OpDiv
	OpMod
	OpPow
	OpEq
	OpNe
	OpLt
	OpLe
	OpGt
	OpGe
	OpIn

	// Unboxed i64 / f64 fast-path ops (with transparent overflow fallback)
	OpAddI64
	OpSubI64
	OpMulI64
	OpLtI64
	OpAddF64
	OpSubF64
	OpMulF64
	OpLoopIncI64

	// Control flow, iteration, and call ops
	OpJump
	OpJumpIfFalse
	OpJumpIfTrue
	OpLoop
	OpIterInit
	OpIterNext
	OpCall
	OpTailCall
	OpReturn

	// Pattern-matching ops
	OpTestADT
	OpTestRecord
	OpTestTuple
	OpTestListLen
	OpSliceRest
	OpMatchLit
	OpBindLocal
	OpMatchFail

	// Domain AST bridge ops (delegated via Options.DomainNode)
	OpReason
	OpTheorem
	OpSolve
	OpSimulate
	OpMech
	OpQuant

	opCount
)

var opNames = [opCount]string{
	OpConst:       "CONST",
	OpUnit:        "UNIT",
	OpTrue:        "TRUE",
	OpFalse:       "FALSE",
	OpStatus:      "STATUS",
	OpPop:         "POP",
	OpDup:         "DUP",
	OpLine:        "LINE",
	OpSymNew:      "SYM_NEW",
	OpGetLocal:    "GET_LOCAL",
	OpSetLocal:    "SET_LOCAL",
	OpGetGlobal:   "GET_GLOBAL",
	OpSetGlobal:   "SET_GLOBAL",
	OpDefGlobal:   "DEF_GLOBAL",
	OpGetUpval:    "GET_UPVAL",
	OpSetUpval:    "SET_UPVAL",
	OpClosure:     "CLOSURE",
	OpCloseUpval:  "CLOSE_UPVAL",
	OpList:        "LIST",
	OpTuple:       "TUPLE",
	OpMap:         "MAP",
	OpRecord:      "RECORD",
	OpADT:         "ADT",
	OpGetField:    "GET_FIELD",
	OpIndex:       "INDEX",
	OpRange:       "RANGE",
	OpQtyNew:      "QTY_NEW",
	OpUnitConv:    "UNIT_CONV",
	OpNeg:         "NEG",
	OpNot:         "NOT",
	OpAdd:         "ADD",
	OpSub:         "SUB",
	OpMul:         "MUL",
	OpDiv:         "DIV",
	OpMod:         "MOD",
	OpPow:         "POW",
	OpEq:          "EQ",
	OpNe:          "NE",
	OpLt:          "LT",
	OpLe:          "LE",
	OpGt:          "GT",
	OpGe:          "GE",
	OpIn:          "IN",
	OpAddI64:      "ADD_I64",
	OpSubI64:      "SUB_I64",
	OpMulI64:      "MUL_I64",
	OpLtI64:       "LT_I64",
	OpAddF64:      "ADD_F64",
	OpSubF64:      "SUB_F64",
	OpMulF64:      "MUL_F64",
	OpLoopIncI64:  "LOOP_INC_I64",
	OpJump:        "JUMP",
	OpJumpIfFalse: "JUMP_IF_FALSE",
	OpJumpIfTrue:  "JUMP_IF_TRUE",
	OpLoop:        "LOOP",
	OpIterInit:    "ITER_INIT",
	OpIterNext:    "ITER_NEXT",
	OpCall:        "CALL",
	OpTailCall:    "TAIL_CALL",
	OpReturn:      "RETURN",
	OpTestADT:     "TEST_ADT",
	OpTestRecord:  "TEST_RECORD",
	OpTestTuple:   "TEST_TUPLE",
	OpTestListLen: "TEST_LIST_LEN",
	OpSliceRest:   "SLICE_REST",
	OpMatchLit:    "MATCH_LIT",
	OpBindLocal:   "BIND_LOCAL",
	OpMatchFail:   "MATCH_FAIL",
	OpReason:      "REASON",
	OpTheorem:     "THEOREM",
	OpSolve:       "SOLVE",
	OpSimulate:    "SIMULATE",
	OpMech:        "MECH",
	OpQuant:       "QUANT",
}

// String returns the human-readable mnemonic for an opcode.
func (op Op) String() string {
	if int(op) < len(opNames) && opNames[op] != "" {
		return opNames[op]
	}
	return fmt.Sprintf("OP(%d)", byte(op))
}

// opMeterName maps opcodes to canonical Meter.Ops names matching eval.
func (op Op) meterName() string {
	switch op {
	case OpAdd, OpAddI64, OpAddF64:
		return "+"
	case OpSub, OpSubI64, OpSubF64:
		return "-"
	case OpMul, OpMulI64, OpMulF64:
		return "*"
	case OpDiv:
		return "/"
	case OpMod:
		return "%"
	case OpPow:
		return "^"
	case OpLt, OpLe, OpGt, OpGe, OpLtI64:
		return "cmp"
	default:
		return ""
	}
}

// LineSpan maps a bytecode offset range starting at PC to a source diagnostic span.
type LineSpan struct {
	PC   int
	Span diag.Span
}

// UpvalDesc describes how a closure captures an enclosing variable.
type UpvalDesc struct {
	IsLocal bool
	Index   uint16
	Mutable bool
	IsConst bool
	Name    string
}

// Chunk holds compiled bytecode, constants, debug spans, and frame metadata for one function or module script.
type Chunk struct {
	Code       []byte
	Consts     []value.Value
	Lines      []LineSpan
	NumLocals  int
	NumParams  int
	Upvalues   []UpvalDesc
	LocalNames []string // optional debug/DomainNode env names indexed by local slot
	LocalMeta  []slotMeta
	Name       string
	// Function-level metadata for runtime contracts and nested closure prototypes.
	Children []*Chunk
	// Contracts stores optional requires/ensures/invariant chunks compiled only when RuntimeContracts is true.
	Requires   []*Chunk
	Ensures    []*Chunk
	Span       diag.Span
	IsLambda   bool
	HasLocalUp bool // true if any local slot in this chunk is captured by a child closure
}

type slotMeta struct {
	mutable bool
	isConst bool
	name    string
}

// LookupSpan returns the source span for bytecode offset pc via binary search.
func (c *Chunk) LookupSpan(pc int) diag.Span {
	if c == nil || len(c.Lines) == 0 {
		return diag.Span{}
	}
	lo, hi := 0, len(c.Lines)-1
	best := 0
	for lo <= hi {
		mid := (lo + hi) >> 1
		if c.Lines[mid].PC <= pc {
			best = mid
			lo = mid + 1
		} else {
			hi = mid - 1
		}
	}
	return c.Lines[best].Span
}

func (c *Chunk) addConst(v value.Value) uint16 {
	// Deduplicate simple primitives to keep chunks compact.
	switch x := v.(type) {
	case value.StringVal:
		for i, existing := range c.Consts {
			if es, ok := existing.(value.StringVal); ok && es.V == x.V {
				return uint16(i)
			}
		}
	case value.IntVal:
		if x.V != nil && x.V.V != nil && x.V.V.IsInt64() {
			n := x.V.V.Int64()
			for i, existing := range c.Consts {
				if ei, ok := existing.(value.IntVal); ok && ei.V != nil && ei.V.V != nil && ei.V.V.IsInt64() && ei.V.V.Int64() == n {
					return uint16(i)
				}
			}
		}
	case value.StatusVal:
		for i, existing := range c.Consts {
			if es, ok := existing.(value.StatusVal); ok && es.V == x.V {
				return uint16(i)
			}
		}
	}
	idx := len(c.Consts)
	if idx > 0xFFFF {
		panic("vm: chunk constant pool overflow (>65535)")
	}
	c.Consts = append(c.Consts, v)
	return uint16(idx)
}

func (c *Chunk) recordSpan(span diag.Span) {
	if span.File == "" && span.Line == 0 {
		return
	}
	pc := len(c.Code)
	if n := len(c.Lines); n > 0 {
		last := c.Lines[n-1]
		if last.Span == span {
			return
		}
		if last.PC == pc {
			c.Lines[n-1].Span = span
			return
		}
	}
	c.Lines = append(c.Lines, LineSpan{PC: pc, Span: span})
}

func (c *Chunk) emit(op Op, span diag.Span) int {
	c.recordSpan(span)
	pos := len(c.Code)
	c.Code = append(c.Code, byte(op))
	return pos
}

func (c *Chunk) emitU8(op Op, a uint8, span diag.Span) int {
	c.recordSpan(span)
	pos := len(c.Code)
	c.Code = append(c.Code, byte(op), a)
	return pos
}

func (c *Chunk) emitU16(op Op, a uint16, span diag.Span) int {
	c.recordSpan(span)
	pos := len(c.Code)
	c.Code = append(c.Code, byte(op), byte(a>>8), byte(a))
	return pos
}

func (c *Chunk) emitU16U16(op Op, a, b uint16, span diag.Span) int {
	c.recordSpan(span)
	pos := len(c.Code)
	c.Code = append(c.Code, byte(op), byte(a>>8), byte(a), byte(b>>8), byte(b))
	return pos
}

func (c *Chunk) emitU16U8(op Op, a uint16, b uint8, span diag.Span) int {
	c.recordSpan(span)
	pos := len(c.Code)
	c.Code = append(c.Code, byte(op), byte(a>>8), byte(a), b)
	return pos
}

func (c *Chunk) emitU32(op Op, a uint32, span diag.Span) int {
	c.recordSpan(span)
	pos := len(c.Code)
	c.Code = append(c.Code, byte(op), byte(a>>24), byte(a>>16), byte(a>>8), byte(a))
	return pos
}

func (c *Chunk) patchU32(offset int, val uint32) {
	binary.BigEndian.PutUint32(c.Code[offset:offset+4], val)
}

func readU16(code []byte, pc int) uint16 {
	return uint16(code[pc])<<8 | uint16(code[pc+1])
}

func readU32(code []byte, pc int) uint32 {
	return binary.BigEndian.Uint32(code[pc : pc+4])
}

// Disassemble returns a readable listing of chunk bytecode and constants.
func (c *Chunk) Disassemble() string {
	if c == nil {
		return "<nil chunk>\n"
	}
	var b strings.Builder
	name := c.Name
	if name == "" {
		name = "<chunk>"
	}
	fmt.Fprintf(&b, "== %s (params=%d locals=%d upvals=%d bytes=%d) ==\n", name, c.NumParams, c.NumLocals, len(c.Upvalues), len(c.Code))
	pc := 0
	for pc < len(c.Code) {
		op := Op(c.Code[pc])
		start := pc
		pc++
		fmt.Fprintf(&b, "%04d %-14s", start, op.String())
		switch op {
		case OpConst, OpStatus, OpSymNew, OpGetField, OpQtyNew, OpUnitConv, OpMatchLit:
			idx := readU16(c.Code, pc)
			pc += 2
			if int(idx) < len(c.Consts) {
				fmt.Fprintf(&b, " %d (%s)", idx, value.FormatRepr(c.Consts[idx]))
			} else {
				fmt.Fprintf(&b, " %d", idx)
			}
		case OpClosure:
			idx := readU16(c.Code, pc)
			pc += 2
			fmt.Fprintf(&b, " child#%d", idx)
		case OpLine, OpGetLocal, OpSetLocal, OpGetGlobal, OpSetGlobal, OpDefGlobal,
			OpGetUpval, OpSetUpval, OpCloseUpval, OpList, OpTuple, OpMap, OpBindLocal,
			OpTestTuple, OpSliceRest:
			v := readU16(c.Code, pc)
			pc += 2
			fmt.Fprintf(&b, " %d", v)
		case OpRecord, OpADT, OpTestADT, OpTestRecord, OpTestListLen:
			a := readU16(c.Code, pc)
			n := readU16(c.Code, pc+2)
			pc += 4
			if int(a) < len(c.Consts) {
				fmt.Fprintf(&b, " %d (%s) %d", a, value.FormatRepr(c.Consts[a]), n)
			} else {
				fmt.Fprintf(&b, " %d %d", a, n)
			}
		case OpLoopIncI64:
			slot := readU16(c.Code, pc)
			step := readU16(c.Code, pc+2)
			pc += 4
			fmt.Fprintf(&b, " slot=%d step=%d", slot, int16(step))
		case OpRange, OpCall, OpTailCall:
			v := c.Code[pc]
			pc++
			fmt.Fprintf(&b, " %d", v)
		case OpJump, OpJumpIfFalse, OpJumpIfTrue, OpLoop, OpIterNext:
			off := readU32(c.Code, pc)
			pc += 4
			if op == OpLoop {
				fmt.Fprintf(&b, " -> %04d (-%d)", pc-int(off), off)
			} else {
				fmt.Fprintf(&b, " -> %04d (+%d)", pc+int(off), off)
			}
		case OpReason, OpTheorem, OpSolve, OpSimulate, OpMech, OpQuant:
			idx := readU32(c.Code, pc)
			pc += 4
			fmt.Fprintf(&b, " node#%d", idx)
		}
		b.WriteByte('\n')
	}
	return b.String()
}
