package nfmt

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
)

// Format formats a Noether source string canonically and idempotently.
// It uses 2-space indentation, sorted imports, clean spacing, precedence-aware
// minimal parentheses, and preserves leading/trailing comments.
// If src has lexical or syntax errors, src is returned unchanged with the errors.
func Format(file, src string) (string, *diag.Bag) {
	f, meta, bag := parseSource(file, src)
	if bag.HasErrors() {
		return src, bag
	}
	comments := scanComments(src)
	blankLines := buildBlankBeforeLine(src)
	ce := newCommentEmitter(comments)
	fm := &formatter{
		meta:       meta,
		ce:         ce,
		blankLines: blankLines,
	}
	out := fm.formatFile(f, true)
	return out, bag
}

// FormatFile formats an AST File canonically without mutating f.
func FormatFile(f *ast.File) string {
	if f == nil {
		return ""
	}
	fm := &formatter{}
	return fm.formatFile(f, false)
}

func writeIndent(sb *strings.Builder, indent int) {
	for i := 0; i < indent; i++ {
		sb.WriteString("  ")
	}
}

type importWithComments struct {
	decl     ast.ImportDecl
	leading  []comment
	trailing string
}

type formatter struct {
	sb         strings.Builder
	indent     int
	meta       *parseMeta
	ce         *commentEmitter
	blankLines []bool
	lastLine   int
	emittedAny bool
}

func (f *formatter) write(s string) { f.sb.WriteString(s) }
func (f *formatter) writeIndent()   { writeIndent(&f.sb, f.indent) }

func (f *formatter) nodeEndLine(n ast.Node) int {
	if n == nil {
		return 0
	}
	if f.meta != nil {
		if ln, ok := f.meta.nodeEndLine[n]; ok && ln > 0 {
			return ln
		}
	}
	return n.GetSpan().Line
}

func (f *formatter) emitTrailingComment(line int) {
	if tc := f.ce.takeTrailing(line); tc != "" {
		f.write(" " + tc)
	}
}

func (f *formatter) maybeBlankBefore(line int) {
	if f.emittedAny && f.ce.blankBefore(line, f.blankLines) {
		if !strings.HasSuffix(f.sb.String(), "\n\n") {
			f.sb.WriteByte('\n')
		}
	}
}

func (f *formatter) sortImportsWithComments(imports []ast.ImportDecl, minLine int) []importWithComments {
	wrapped := make([]importWithComments, len(imports))
	prevEnd := minLine
	for i, imp := range imports {
		cp := imp
		if len(imp.Names) > 0 {
			cp.Names = append([]string(nil), imp.Names...)
			sort.Strings(cp.Names)
		}
		var lead []comment
		var trail string
		if f.ce != nil {
			lead = f.ce.detachLeadingForLine(prevEnd, imp.Span.Line)
			trail = f.ce.detachTrailingForLine(imp.Span.Line)
		}
		wrapped[i] = importWithComments{decl: cp, leading: lead, trailing: trail}
		el := imp.Span.Line
		if f.meta != nil && i < len(f.meta.importEndLines) && f.meta.importEndLines[i] > el {
			el = f.meta.importEndLines[i]
		}
		if el > prevEnd {
			prevEnd = el
		}
	}
	sort.SliceStable(wrapped, func(i, j int) bool {
		a, b := wrapped[i].decl, wrapped[j].decl
		if a.Path != b.Path {
			return a.Path < b.Path
		}
		if a.Alias != b.Alias {
			return a.Alias < b.Alias
		}
		return strings.Join(a.Names, ",") < strings.Join(b.Names, ",")
	})
	return wrapped
}

func (f *formatter) formatFile(file *ast.File, withComments bool) string {
	// Split optional ModuleDecl out from Items so ordering is always:
	// module -> sorted imports -> remaining top-level items.
	var modNode *ast.ModuleDecl
	var rest []ast.Node
	for _, item := range file.Items {
		if m, ok := item.(*ast.ModuleDecl); ok && modNode == nil {
			modNode = m
			continue
		}
		rest = append(rest, item)
	}
	if modNode == nil && file.Module != "" {
		modNode = &ast.ModuleDecl{Path: file.Module}
	}

	if modNode != nil {
		if withComments {
			f.ce.emitLeading(&f.sb, 0, modNode.Span.Line, f.blankLines, &f.lastLine, &f.emittedAny)
		}
		f.write("module " + modNode.Path)
		if withComments {
			f.emitTrailingComment(modNode.Span.Line)
		}
		f.sb.WriteByte('\n')
		f.lastLine = f.nodeEndLine(modNode)
		f.emittedAny = true
	}

	if len(file.Imports) > 0 {
		// Emit any file-level header comments before the import block.
		firstImpLine := file.Imports[0].Span.Line
		minLine := 0
		if modNode != nil {
			minLine = f.nodeEndLine(modNode)
		}
		sorted := f.sortImportsWithComments(file.Imports, minLine)
		if withComments {
			f.ce.emitLeading(&f.sb, 0, firstImpLine, f.blankLines, &f.lastLine, &f.emittedAny)
		}
		if f.emittedAny && !strings.HasSuffix(f.sb.String(), "\n\n") {
			f.sb.WriteByte('\n')
		}
		for _, iw := range sorted {
			for _, lc := range iw.leading {
				f.write(lc.text)
				f.sb.WriteByte('\n')
			}
			f.printImport(&iw.decl)
			if iw.trailing != "" {
				f.write(" " + iw.trailing)
			}
			f.sb.WriteByte('\n')
			f.emittedAny = true
		}
		lastIdx := len(file.Imports) - 1
		if f.meta != nil && lastIdx < len(f.meta.importEndLines) && f.meta.importEndLines[lastIdx] > 0 {
			f.lastLine = f.meta.importEndLines[lastIdx]
		} else {
			f.lastLine = file.Imports[lastIdx].Span.Line
		}
	}

	for _, item := range rest {
		if item == nil {
			continue
		}
		line := item.GetSpan().Line
		if withComments {
			f.ce.emitLeading(&f.sb, 0, line, f.blankLines, &f.lastLine, &f.emittedAny)
			f.maybeBlankBefore(line)
		} else if f.emittedAny {
			if isDeclBlock(item) {
				if !strings.HasSuffix(f.sb.String(), "\n\n") {
					f.sb.WriteByte('\n')
				}
			}
		}
		f.printNode(item)
		if withComments {
			f.emitTrailingComment(f.nodeEndLine(item))
		}
		f.sb.WriteByte('\n')
		f.lastLine = f.nodeEndLine(item)
		f.emittedAny = true
	}

	if withComments {
		f.ce.emitAllRemaining(&f.sb, 0, f.blankLines, &f.lastLine, &f.emittedAny)
	}

	res := f.sb.String()
	if res == "" {
		return ""
	}
	return strings.TrimRight(res, "\n") + "\n"
}

func isDeclBlock(n ast.Node) bool {
	switch n.(type) {
	case *ast.FnDecl, *ast.TestDecl, *ast.BenchDecl:
		return true
	default:
		return false
	}
}

func (f *formatter) printImport(v *ast.ImportDecl) {
	f.writeIndent()
	f.write("import ")
	if v.IsPath {
		f.write(strconv.Quote(v.Path))
	} else {
		f.write(v.Path)
	}
	if v.Alias != "" {
		f.write(" as " + v.Alias)
	} else if len(v.Names) > 0 {
		f.write(" { " + strings.Join(v.Names, ", ") + " }")
	}
}

func (f *formatter) printNode(n ast.Node) {
	if n == nil {
		return
	}
	switch v := n.(type) {
	case *ast.File:
		f.write(FormatFile(v))
	case *ast.ModuleDecl:
		f.writeIndent()
		f.write("module " + v.Path)
	case *ast.ImportDecl:
		f.printImport(v)
	case *ast.ConstDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("const " + v.Name)
		if v.Type != nil {
			f.write(": ")
			f.printType(v.Type)
		}
		f.write(" = ")
		f.printExpr(v.Value)
	case *ast.LetDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("let ")
		if v.Mutable {
			f.write("mut ")
		}
		f.write(v.Name)
		if v.Type != nil {
			f.write(": ")
			f.printType(v.Type)
		}
		f.write(" = ")
		f.printExpr(v.Value)
	case *ast.SymDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("sym " + strings.Join(v.Names, ", "))
		if v.Type != nil {
			f.write(": ")
			f.printType(v.Type)
		}
	case *ast.FnDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("fn " + v.Name)
		f.printTypeParams(v.TypeParams)
		f.write("(")
		f.printParams(v.Params)
		f.write(")")
		if v.ReturnType != nil {
			f.write(" -> ")
			f.printType(v.ReturnType)
		}
		if len(v.Clauses) > 0 {
			f.sb.WriteByte('\n')
			f.indent++
			for _, c := range v.Clauses {
				f.writeIndent()
				f.write(c.Kind + " ")
				f.printExprCtx(c.Expr, ctxNoStructLit)
				f.emitTrailingComment(c.Span.Line)
				f.sb.WriteByte('\n')
			}
			f.indent--
			f.writeIndent()
		} else {
			f.write(" ")
		}
		f.printBlock(v.Body)
	case *ast.TypeDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("type " + v.Name)
		f.printTypeParams(v.TypeParams)
		f.write(" = ")
		if len(v.Variants) > 0 {
			for i, vr := range v.Variants {
				if i > 0 {
					f.write(" | ")
				}
				f.write(vr.Name)
				if vr.IsTuple {
					f.write("(")
					for j, t := range vr.TupleTypes {
						if j > 0 {
							f.write(", ")
						}
						f.printType(t)
					}
					f.write(")")
				} else if vr.IsRecord {
					f.write(" { ")
					f.printFieldTypes(vr.Fields)
					f.write(" }")
				}
			}
		} else if v.Alias != nil {
			f.printType(v.Alias)
		}
	case *ast.DimDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("dimension " + v.Name + " = ")
		f.printDim(v.Dim, true)
	case *ast.UnitDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("unit " + v.Name + " = ")
		f.printUnit(v.Def, true)
	case *ast.TheoremDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		f.write("theorem " + v.Name)
		if len(v.Params) > 0 {
			f.write("(")
			f.printParams(v.Params)
			f.write(")")
		}
		if v.Requires != nil {
			f.write(" requires ")
			f.printExprCtx(v.Requires, ctxNoStructLit)
		}
		f.write(" { ")
		f.printExpr(v.Body)
		f.write(" }")
		if v.Strategy != "" {
			f.write(" by " + v.Strategy)
		}
	case *ast.TestDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		fmt.Fprintf(&f.sb, "test %q ", v.Name)
		f.printBlock(v.Body)
	case *ast.BenchDecl:
		f.writeIndent()
		if v.Pub {
			f.write("pub ")
		}
		fmt.Fprintf(&f.sb, "bench %q ", v.Name)
		f.printBlock(v.Body)
	case *ast.ReturnStmt:
		f.writeIndent()
		f.write("return")
		if v.Value != nil {
			f.write(" ")
			f.printExpr(v.Value)
		}
	case *ast.BreakStmt:
		f.writeIndent()
		f.write("break")
	case *ast.ContinueStmt:
		f.writeIndent()
		f.write("continue")
	case *ast.WhileStmt:
		f.writeIndent()
		f.write("while ")
		f.printExprCtx(v.Cond, ctxNoStructLit)
		if len(v.Clauses) > 0 {
			f.sb.WriteByte('\n')
			f.indent++
			for _, c := range v.Clauses {
				f.writeIndent()
				f.write(c.Kind + " ")
				f.printExprCtx(c.Expr, ctxNoStructLit)
				f.emitTrailingComment(c.Span.Line)
				f.sb.WriteByte('\n')
			}
			f.indent--
			f.writeIndent()
		} else {
			f.write(" ")
		}
		f.printBlock(v.Body)
	case *ast.ForStmt:
		f.writeIndent()
		f.write("for " + v.Var + " in ")
		f.printExprCtx(v.Iter, ctxNoStructLit)
		f.write(" ")
		f.printBlock(v.Body)
	case *ast.AssignStmt:
		f.writeIndent()
		f.printExpr(v.Target)
		f.write(" = ")
		f.printExpr(v.Value)
	case *ast.ExprStmt:
		f.writeIndent()
		f.printExpr(v.Expr)
	case ast.Expr:
		f.printExpr(v)
	case ast.TypeExpr:
		f.printType(v)
	case ast.Pattern:
		f.printPattern(v)
	case ast.DimExpr:
		f.printDim(v, true)
	case ast.UnitExpr:
		f.printUnit(v, false)
	default:
		panic(fmt.Sprintf("nfmt: unhandled node type %T", n))
	}
}

func (f *formatter) printTypeParams(tparams []ast.TypeParam) {
	if len(tparams) == 0 {
		return
	}
	f.write("[")
	for i, tp := range tparams {
		if i > 0 {
			f.write(", ")
		}
		f.write(tp.Name)
		if tp.Bound != "" {
			f.write(": " + tp.Bound)
		}
	}
	f.write("]")
}

func (f *formatter) printParams(params []ast.Param) {
	for i, pr := range params {
		if i > 0 {
			f.write(", ")
		}
		f.write(pr.Name)
		if pr.Type != nil {
			f.write(": ")
			f.printType(pr.Type)
		}
	}
}

func (f *formatter) printFieldTypes(fields []ast.FieldType) {
	for i, fl := range fields {
		if i > 0 {
			f.write(", ")
		}
		f.write(fl.Name + ": ")
		f.printType(fl.Type)
	}
}

func (f *formatter) printBlock(b *ast.Block) {
	if b == nil {
		f.write("{}")
		return
	}
	endLine := 0
	if f.meta != nil {
		endLine = f.meta.blockEndLine[b]
	}
	if len(b.Stmts) == 0 && b.Tail == nil {
		if f.ce != nil && endLine > b.Span.Line {
			var probe strings.Builder
			tmpLast := f.lastLine
			tmpEmitted := f.emittedAny
			f.ce.emitLeading(&probe, f.indent+1, endLine, f.blankLines, &tmpLast, &tmpEmitted)
			if probe.Len() > 0 {
				f.write("{\n")
				f.sb.WriteString(probe.String())
				f.writeIndent()
				f.write("}")
				f.lastLine = tmpLast
				f.emittedAny = tmpEmitted
				return
			}
		}
		f.write("{}")
		return
	}
	f.write("{\n")
	f.indent++
	for _, s := range b.Stmts {
		line := s.GetSpan().Line
		f.ce.emitLeading(&f.sb, f.indent, line, f.blankLines, &f.lastLine, &f.emittedAny)
		f.maybeBlankBefore(line)
		f.printNode(s)
		f.emitTrailingComment(f.nodeEndLine(s))
		f.sb.WriteByte('\n')
		f.lastLine = f.nodeEndLine(s)
		f.emittedAny = true
	}
	if b.Tail != nil {
		line := b.Tail.GetSpan().Line
		f.ce.emitLeading(&f.sb, f.indent, line, f.blankLines, &f.lastLine, &f.emittedAny)
		f.maybeBlankBefore(line)
		f.writeIndent()
		f.printExpr(b.Tail)
		f.emitTrailingComment(f.nodeEndLine(b.Tail))
		f.sb.WriteByte('\n')
		f.lastLine = f.nodeEndLine(b.Tail)
		f.emittedAny = true
	}
	if endLine > 0 {
		f.ce.emitLeading(&f.sb, f.indent, endLine, f.blankLines, &f.lastLine, &f.emittedAny)
	}
	f.indent--
	f.writeIndent()
	f.write("}")
}

type exprCtx uint8

const (
	ctxNone exprCtx = 0
	ctxNoStructLit exprCtx = 1 << iota
	ctxNoFatArrow
)

func infixInfo(op string) (lbp, rbp int, nonAssoc bool) {
	switch op {
	case "=>", "<=>":
		return 2, 1, false
	case "||":
		return 4, 5, false
	case "&&":
		return 6, 7, false
	case "==", "!=", "<", "<=", ">", ">=", "in":
		return 8, 9, true
	case "..", "..=":
		return 10, 11, true
	case "+", "-":
		return 14, 15, false
	case "*", "/", "%":
		return 16, 17, false
	case "^":
		return 20, 18, false
	default:
		return 0, 0, false
	}
}

func exprNeedsParenInContext(e ast.Expr, ctx exprCtx) bool {
	if ctx&ctxNoStructLit != 0 {
		if r, ok := e.(*ast.RecordExpr); ok && r.TypeName != "" {
			return true
		}
	}
	if ctx&ctxNoFatArrow != 0 {
		if b, ok := e.(*ast.BinaryExpr); ok && b.Op == "=>" {
			return true
		}
	}
	return false
}

func needsParenBinaryLeft(parentOp string, child ast.Expr) bool {
	plbp, prbp, pNonAssoc := infixInfo(parentOp)
	switch c := child.(type) {
	case *ast.BinaryExpr:
		clbp, _, _ := infixInfo(c.Op)
		if clbp < plbp {
			return true
		}
		if clbp == plbp && (pNonAssoc || prbp < plbp) {
			return true
		}
		return false
	case *ast.UnaryExpr:
		return plbp > 18
	case *ast.UnitConvExpr:
		return plbp > 12
	case *ast.ReasonExpr, *ast.QuantExpr, *ast.LambdaExpr:
		return true
	default:
		return false
	}
}

func needsParenBinaryRight(parentOp string, child ast.Expr) bool {
	_, prbp, _ := infixInfo(parentOp)
	switch c := child.(type) {
	case *ast.BinaryExpr:
		clbp, _, _ := infixInfo(c.Op)
		return clbp < prbp
	case *ast.UnaryExpr:
		return parentOp == "^"
	case *ast.UnitConvExpr:
		return prbp > 12
	case *ast.ReasonExpr:
		return prbp > 1
	case *ast.QuantExpr, *ast.LambdaExpr:
		return prbp > 1
	default:
		return false
	}
}

func needsParenUnary(parentOp string, child ast.Expr) bool {
	switch c := child.(type) {
	case *ast.BinaryExpr:
		clbp, _, _ := infixInfo(c.Op)
		return clbp < 18
	case *ast.UnaryExpr:
		return parentOp == "-" && c.Op == "-"
	case *ast.UnitConvExpr:
		return true
	case *ast.ReasonExpr, *ast.QuantExpr, *ast.LambdaExpr:
		return true
	default:
		return false
	}
}

func needsParenPostfix(child ast.Expr) bool {
	switch child.(type) {
	case *ast.BinaryExpr, *ast.UnaryExpr, *ast.UnitConvExpr, *ast.ReasonExpr, *ast.QuantExpr, *ast.LambdaExpr:
		return true
	default:
		return false
	}
}

func needsParenUnitConv(child ast.Expr) bool {
	switch child.(type) {
	case *ast.BinaryExpr, *ast.UnaryExpr, *ast.ReasonExpr, *ast.QuantExpr, *ast.LambdaExpr:
		return true
	default:
		return false
	}
}

func (f *formatter) printExpr(e ast.Expr) {
	f.printExprCtx(e, ctxNone)
}

func (f *formatter) printExprWrapped(e ast.Expr, wrap bool, ctx exprCtx) {
	if wrap {
		f.write("(")
		f.printExprCtx(e, ctxNone)
		f.write(")")
		return
	}
	f.printExprCtx(e, ctx)
}

func (f *formatter) printExprCtx(e ast.Expr, ctx exprCtx) {
	if e == nil {
		return
	}
	if exprNeedsParenInContext(e, ctx) {
		f.write("(")
		f.printExprCtx(e, ctxNone)
		f.write(")")
		return
	}
	switch v := e.(type) {
	case *ast.IntLit:
		f.write(v.Raw)
	case *ast.DecLit:
		f.write(v.Raw)
	case *ast.FloatLit:
		f.write(v.Raw)
	case *ast.QtyLit:
		f.printExpr(v.Value)
		f.write(" [")
		f.printUnit(v.Unit, false)
		f.write("]")
	case *ast.StringLit:
		f.write(strconv.Quote(v.Value))
	case *ast.BoolLit:
		if v.Value {
			f.write("true")
		} else {
			f.write("false")
		}
	case *ast.StatusLit:
		f.write(v.Value)
	case *ast.IdentExpr:
		f.write(v.Name)
	case *ast.UnaryExpr:
		f.write(v.Op)
		f.printExprWrapped(v.Operand, needsParenUnary(v.Op, v.Operand), ctxNone)
	case *ast.BinaryExpr:
		f.printExprWrapped(v.Left, needsParenBinaryLeft(v.Op, v.Left), ctx)
		switch v.Op {
		case "^", "..", "..=":
			f.write(v.Op)
		default:
			f.write(" " + v.Op + " ")
		}
		f.printExprWrapped(v.Right, needsParenBinaryRight(v.Op, v.Right), ctx)
	case *ast.UnitConvExpr:
		f.printExprWrapped(v.Expr, needsParenUnitConv(v.Expr), ctxNone)
		f.write(" to [")
		f.printUnit(v.Unit, false)
		f.write("]")
	case *ast.CallExpr:
		f.printExprWrapped(v.Callee, needsParenPostfix(v.Callee), ctxNone)
		if len(v.TypeArgs) > 0 {
			f.write("::[")
			for i, ta := range v.TypeArgs {
				if i > 0 {
					f.write(", ")
				}
				f.printTypeArg(ta)
			}
			f.write("]")
		}
		f.write("(")
		for i, a := range v.Args {
			if i > 0 {
				f.write(", ")
			}
			f.printExpr(a)
		}
		f.write(")")
	case *ast.IndexExpr:
		f.printExprWrapped(v.Target, needsParenPostfix(v.Target), ctxNone)
		f.write("[")
		f.printExpr(v.Index)
		f.write("]")
	case *ast.FieldExpr:
		f.printExprWrapped(v.Target, needsParenPostfix(v.Target), ctxNone)
		f.write("." + v.Field)
	case *ast.ListExpr:
		f.write("[")
		for i, el := range v.Elems {
			if i > 0 {
				f.write(", ")
			}
			f.printExpr(el)
		}
		f.write("]")
	case *ast.MapExpr:
		if len(v.Entries) == 0 {
			f.write("#{}")
			return
		}
		f.write("#{ ")
		for i, en := range v.Entries {
			if i > 0 {
				f.write(", ")
			}
			if en.BareKey {
				if s, ok := en.Key.(*ast.StringLit); ok {
					f.write(s.Value)
				} else {
					f.printExpr(en.Key)
				}
			} else {
				f.printExpr(en.Key)
			}
			f.write(": ")
			f.printExpr(en.Value)
		}
		f.write(" }")
	case *ast.TupleExpr:
		f.write("(")
		for i, el := range v.Elems {
			if i > 0 {
				f.write(", ")
			}
			f.printExpr(el)
		}
		if len(v.Elems) == 1 {
			f.write(",")
		}
		f.write(")")
	case *ast.RecordExpr:
		if v.TypeName != "" {
			f.write(v.TypeName + " ")
		}
		if len(v.Fields) == 0 {
			f.write("{}")
			return
		}
		f.write("{ ")
		f.printFieldInitsInline(v.Fields)
		f.write(" }")
	case *ast.Block:
		f.printBlock(v)
	case *ast.IfExpr:
		f.write("if ")
		f.printExprCtx(v.Cond, ctxNoStructLit)
		f.write(" ")
		f.printBlock(v.Then)
		if v.Else != nil {
			f.write(" else ")
			if b, ok := v.Else.(*ast.Block); ok {
				f.printBlock(b)
			} else {
				f.printExpr(v.Else)
			}
		}
	case *ast.MatchExpr:
		f.write("match ")
		f.printExprCtx(v.Target, ctxNoStructLit)
		f.write(" {\n")
		f.indent++
		for _, arm := range v.Arms {
			line := arm.Span.Line
			f.ce.emitLeading(&f.sb, f.indent, line, f.blankLines, &f.lastLine, &f.emittedAny)
			f.writeIndent()
			f.printPattern(arm.Pattern)
			if arm.Guard != nil {
				f.write(" if ")
				f.printExprCtx(arm.Guard, ctxNoStructLit|ctxNoFatArrow)
			}
			f.write(" => ")
			f.printExpr(arm.Body)
			f.write(",")
			f.emitTrailingComment(line)
			f.sb.WriteByte('\n')
			f.lastLine = line
		}
		if f.meta != nil {
			if endLine := f.meta.matchEndLine[v]; endLine > 0 {
				f.ce.emitLeading(&f.sb, f.indent, endLine, f.blankLines, &f.lastLine, &f.emittedAny)
			}
		}
		f.indent--
		f.writeIndent()
		f.write("}")
	case *ast.LambdaExpr:
		if len(v.Params) == 0 {
			f.write("||")
		} else {
			f.write("|")
			f.printParams(v.Params)
			f.write("|")
		}
		if v.ReturnType != nil {
			f.write(" -> ")
			f.printType(v.ReturnType)
		}
		f.write(" ")
		f.printExpr(v.Body)
	case *ast.QuantExpr:
		sep := v.Sep
		if sep == "" {
			sep = ":"
		}
		f.write(v.Kind + " " + v.Var + " in ")
		f.printExprCtx(v.Domain, ctxNoFatArrow)
		if sep == ":" {
			f.write(": ")
		} else {
			f.write(" " + sep + " ")
		}
		f.printExpr(v.Body)
	case *ast.MechExpr:
		f.write(v.Kind + "(")
		f.printExpr(v.Coords)
		if v.Momenta != nil {
			f.write(", ")
			f.printExpr(v.Momenta)
		}
		f.write(")")
		if v.Body != nil {
			f.write(" ")
			f.printBlock(v.Body)
		}
	case *ast.ReasonExpr:
		f.write(v.Kind + " ")
		f.printExpr(v.Goal)
		if v.Strategy != "" {
			f.write(" by " + v.Strategy)
		}
		if v.ForVar != "" {
			f.write(" for " + v.ForVar + " in ")
			f.printExpr(v.ForRange)
		}
	case *ast.SolveExpr:
		f.write("solve " + v.Kind + " {\n")
		f.indent++
		for _, st := range v.Stmts {
			f.ce.emitLeading(&f.sb, f.indent, st.Span.Line, f.blankLines, &f.lastLine, &f.emittedAny)
			f.writeIndent()
			if st.Kind == "vars" {
				f.write("vars " + strings.Join(st.Names, ", ") + ";")
			} else {
				f.write("var " + st.VarName + " in ")
				f.printExpr(st.Domain)
				f.write(";")
			}
			f.emitTrailingComment(st.Span.Line)
			f.sb.WriteByte('\n')
			f.lastLine = st.Span.Line
		}
		if v.Formula != nil {
			line := v.Formula.GetSpan().Line
			f.ce.emitLeading(&f.sb, f.indent, line, f.blankLines, &f.lastLine, &f.emittedAny)
			f.writeIndent()
			f.printExpr(v.Formula)
			f.emitTrailingComment(f.nodeEndLine(v.Formula))
			f.sb.WriteByte('\n')
			f.lastLine = line
		}
		if f.meta != nil {
			if endLine := f.meta.solveEndLine[v]; endLine > 0 {
				f.ce.emitLeading(&f.sb, f.indent, endLine, f.blankLines, &f.lastLine, &f.emittedAny)
			}
		}
		f.indent--
		f.writeIndent()
		f.write("}")
	case *ast.SimulateExpr:
		f.write("simulate ")
		f.printExprCtx(v.System, ctxNoStructLit)
		if len(v.Fields) == 0 {
			f.write(" {}")
			return
		}
		f.write(" {\n")
		f.indent++
		for _, fi := range v.Fields {
			f.ce.emitLeading(&f.sb, f.indent, fi.Span.Line, f.blankLines, &f.lastLine, &f.emittedAny)
			f.writeIndent()
			f.write(fi.Name)
			if fi.Value != nil {
				f.write(": ")
				f.printExpr(fi.Value)
			}
			f.write(",")
			f.emitTrailingComment(fi.Span.Line)
			f.sb.WriteByte('\n')
			f.lastLine = fi.Span.Line
		}
		if f.meta != nil {
			if endLine := f.meta.simEndLine[v]; endLine > 0 {
				f.ce.emitLeading(&f.sb, f.indent, endLine, f.blankLines, &f.lastLine, &f.emittedAny)
			}
		}
		f.indent--
		f.writeIndent()
		f.write("}")
	default:
		panic(fmt.Sprintf("nfmt: unhandled expr type %T", e))
	}
}

func (f *formatter) printFieldInitsInline(fields []ast.FieldInit) {
	for i, fi := range fields {
		if i > 0 {
			f.write(", ")
		}
		f.write(fi.Name)
		if fi.Value != nil {
			f.write(": ")
			f.printExpr(fi.Value)
		}
	}
}

func (f *formatter) printTypeArg(ta ast.TypeArg) {
	switch v := ta.(type) {
	case ast.TypeExpr:
		f.printType(v)
	case ast.DimExpr:
		f.printDim(v, false)
	default:
		panic(fmt.Sprintf("nfmt: unhandled type arg %T", ta))
	}
}

func (f *formatter) printType(t ast.TypeExpr) {
	if t == nil {
		return
	}
	switch v := t.(type) {
	case *ast.NamedType:
		f.write(v.Name)
		if len(v.Args) > 0 {
			f.write("[")
			for i, a := range v.Args {
				if i > 0 {
					f.write(", ")
				}
				f.printTypeArg(a)
			}
			f.write("]")
		}
	case *ast.TupleType:
		f.write("(")
		for i, el := range v.Elems {
			if i > 0 {
				f.write(", ")
			}
			f.printType(el)
		}
		f.write(")")
	case *ast.ListType:
		f.write("[")
		f.printType(v.Elem)
		f.write("]")
	case *ast.FnType:
		f.write("fn(")
		for i, pr := range v.Params {
			if i > 0 {
				f.write(", ")
			}
			f.printType(pr)
		}
		f.write(") -> ")
		f.printType(v.Return)
	case *ast.RecordType:
		if len(v.Fields) == 0 {
			f.write("{}")
			return
		}
		f.write("{ ")
		f.printFieldTypes(v.Fields)
		f.write(" }")
	case *ast.RefineType:
		f.write("{ " + v.Var + ": ")
		f.printType(v.Base)
		f.write(" | ")
		f.printExpr(v.Pred)
		f.write(" }")
	default:
		panic(fmt.Sprintf("nfmt: unhandled type expr %T", t))
	}
}

func (f *formatter) printPattern(pat ast.Pattern) {
	if pat == nil {
		return
	}
	switch v := pat.(type) {
	case *ast.WildcardPat:
		f.write("_")
	case *ast.IdentPat:
		f.write(v.Name)
	case *ast.LitPat:
		f.printExpr(v.Value)
	case *ast.VariantPat:
		f.write(v.Name + "(")
		for i, a := range v.Args {
			if i > 0 {
				f.write(", ")
			}
			f.printPattern(a)
		}
		f.write(")")
	case *ast.RecordPat:
		f.write(v.Name + " { ")
		for i, fp := range v.Fields {
			if i > 0 {
				f.write(", ")
			}
			f.write(fp.Name)
			if fp.Pattern != nil {
				f.write(": ")
				f.printPattern(fp.Pattern)
			}
		}
		f.write(" }")
	case *ast.ListPat:
		f.write("[")
		for i, el := range v.Elems {
			if i > 0 {
				f.write(", ")
			}
			f.printPattern(el)
		}
		if v.HasRest {
			if len(v.Elems) > 0 {
				f.write(", ")
			}
			f.write(".." + v.Rest)
		}
		f.write("]")
	case *ast.TuplePat:
		f.write("(")
		for i, el := range v.Elems {
			if i > 0 {
				f.write(", ")
			}
			f.printPattern(el)
		}
		f.write(")")
	case *ast.OrPat:
		for i, a := range v.Alts {
			if i > 0 {
				f.write(" | ")
			}
			f.printPattern(a)
		}
	default:
		panic(fmt.Sprintf("nfmt: unhandled pattern %T", pat))
	}
}

func (f *formatter) printSignedRat(r *ast.SignedRat) {
	if r == nil {
		return
	}
	if r.Neg || r.Den != "" {
		f.write("(")
	}
	if r.Neg {
		f.write("-")
	}
	f.write(r.Num)
	if r.Den != "" {
		f.write("/" + r.Den)
	}
	if r.Neg || r.Den != "" {
		f.write(")")
	}
}

func (f *formatter) printDim(d ast.DimExpr, spaced bool) {
	if d == nil {
		return
	}
	switch v := d.(type) {
	case *ast.DimAtom:
		f.write(v.Name)
		if v.Exp != nil {
			f.write("^")
			f.printSignedRat(v.Exp)
		}
	case *ast.DimBinary:
		f.printDim(v.Left, spaced)
		if spaced {
			f.write(" " + v.Op + " ")
		} else {
			f.write(v.Op)
		}
		if _, isBin := v.Right.(*ast.DimBinary); isBin {
			f.write("(")
			f.printDim(v.Right, spaced)
			f.write(")")
		} else {
			f.printDim(v.Right, spaced)
		}
	default:
		panic(fmt.Sprintf("nfmt: unhandled dim expr %T", d))
	}
}

func (f *formatter) printUnit(u ast.UnitExpr, spaced bool) {
	if u == nil {
		return
	}
	switch v := u.(type) {
	case *ast.UnitAtom:
		f.write(v.Name)
		if v.Exp != nil {
			f.write("^")
			f.printSignedRat(v.Exp)
		}
	case *ast.UnitBinary:
		f.printUnit(v.Left, spaced)
		if spaced {
			f.write(" " + v.Op + " ")
		} else {
			f.write(v.Op)
		}
		if _, isBin := v.Right.(*ast.UnitBinary); isBin {
			f.write("(")
			f.printUnit(v.Right, spaced)
			f.write(")")
		} else {
			f.printUnit(v.Right, spaced)
		}
	default:
		panic(fmt.Sprintf("nfmt: unhandled unit expr %T", u))
	}
}
