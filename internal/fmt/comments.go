package nfmt

import (
	"strings"
	"unicode/utf8"
)

type comment struct {
	text        string
	line        int
	endLine     int
	col         int
	inline      bool
	isBlock     bool
	blankBefore bool
	emitted     bool
}

// scanComments extracts all // and nested /* ... */ comments from src,
// matching internal/lexer's string and nested block-comment rules.
func scanComments(src string) []comment {
	var out []comment
	n := len(src)
	pos := 0
	line := 1
	col := 1
	lineHasCode := false
	prevLineBlank := false
	currLineBlank := true

	advanceRune := func() rune {
		r, size := utf8.DecodeRuneInString(src[pos:])
		pos += size
		if r == '\n' {
			line++
			col = 1
			prevLineBlank = currLineBlank
			currLineBlank = true
			lineHasCode = false
		} else if r == '\r' {
			if pos < n && src[pos] == '\n' {
				pos++
			}
			line++
			col = 1
			prevLineBlank = currLineBlank
			currLineBlank = true
			lineHasCode = false
		} else {
			col++
		}
		return r
	}

	for pos < n {
		r, _ := utf8.DecodeRuneInString(src[pos:])
		switch {
		case r == '\n' || r == '\r':
			advanceRune()
		case r == ' ' || r == '\t' || r == '\f' || r == '\v':
			advanceRune()
		case r == '"':
			lineHasCode = true
			currLineBlank = false
			advanceRune() // opening quote
			for pos < n {
				c := advanceRune()
				if c == '\\' && pos < n {
					advanceRune()
					continue
				}
				if c == '"' || c == '\n' || c == '\r' {
					break
				}
			}
		case r == '/' && pos+1 < n && src[pos+1] == '/':
			startPos := pos
			startLine := line
			startCol := col
			isInline := lineHasCode
			blankBefore := !isInline && startLine > 1 && prevLineBlank
			pos += 2
			col += 2
			for pos < n {
				c, _ := utf8.DecodeRuneInString(src[pos:])
				if c == '\n' || c == '\r' {
					break
				}
				_, sz := utf8.DecodeRuneInString(src[pos:])
				pos += sz
				col++
			}
			currLineBlank = false
			out = append(out, comment{
				text:        strings.TrimRight(src[startPos:pos], " \t"),
				line:        startLine,
				endLine:     startLine,
				col:         startCol,
				inline:      isInline,
				isBlock:     false,
				blankBefore: blankBefore,
			})
		case r == '/' && pos+1 < n && src[pos+1] == '*':
			startPos := pos
			startLine := line
			startCol := col
			isInline := lineHasCode
			blankBefore := !isInline && startLine > 1 && prevLineBlank
			pos += 2
			col += 2
			depth := 1
			for pos < n && depth > 0 {
				if src[pos] == '/' && pos+1 < n && src[pos+1] == '*' {
					pos += 2
					col += 2
					depth++
					continue
				}
				if src[pos] == '*' && pos+1 < n && src[pos+1] == '/' {
					pos += 2
					col += 2
					depth--
					continue
				}
				advanceRune()
			}
			endLine := line
			currLineBlank = false
			out = append(out, comment{
				text:        src[startPos:pos],
				line:        startLine,
				endLine:     endLine,
				col:         startCol,
				inline:      isInline,
				isBlock:     true,
				blankBefore: blankBefore,
			})
		default:
			lineHasCode = true
			currLineBlank = false
			advanceRune()
		}
	}
	return out
}

// buildBlankBeforeLine marks 1-indexed lines immediately preceded by a blank line.
func buildBlankBeforeLine(src string) []bool {
	lines := strings.Split(src, "\n")
	blank := make([]bool, len(lines)+2)
	prevEmpty := false
	for i, ln := range lines {
		lineNum := i + 1
		if lineNum > 1 && prevEmpty {
			blank[lineNum] = true
		}
		prevEmpty = strings.TrimSpace(strings.TrimRight(ln, "\r")) == ""
	}
	return blank
}

type commentEmitter struct {
	comments []comment
	idx      int
}

func newCommentEmitter(comments []comment) *commentEmitter {
	return &commentEmitter{comments: comments}
}

func (ce *commentEmitter) blankBefore(line int, blankLines []bool) bool {
	if ce == nil || line <= 1 || line >= len(blankLines) {
		return false
	}
	return blankLines[line]
}

// emitLeading writes all unemitted non-inline (or earlier-line) comments whose
// line is strictly less than targetLine.
func (ce *commentEmitter) emitLeading(sb *strings.Builder, indent int, targetLine int, blankLines []bool, lastLine *int, emittedAny *bool) {
	if ce == nil || targetLine <= 0 {
		return
	}
	for ce.idx < len(ce.comments) {
		c := &ce.comments[ce.idx]
		if c.emitted {
			ce.idx++
			continue
		}
		if c.line >= targetLine {
			break
		}
		if *emittedAny && (c.blankBefore || ce.blankBefore(c.line, blankLines)) {
			if !strings.HasSuffix(sb.String(), "\n\n") {
				sb.WriteByte('\n')
			}
		}
		writeIndent(sb, indent)
		sb.WriteString(c.text)
		sb.WriteByte('\n')
		c.emitted = true
		*lastLine = c.endLine
		*emittedAny = true
		ce.idx++
	}
}

// takeTrailing returns an unemitted inline comment anchored on line, if any.
func (ce *commentEmitter) takeTrailing(line int) string {
	if ce == nil || line <= 0 {
		return ""
	}
	for i := ce.idx; i < len(ce.comments); i++ {
		c := &ce.comments[i]
		if c.emitted {
			continue
		}
		if c.line > line {
			break
		}
		if c.line == line && c.inline && !c.isBlock {
			c.emitted = true
			if i == ce.idx {
				ce.idx++
			}
			return c.text
		}
	}
	return ""
}

// detachLeadingForLine collects tightly-bound (no blank line gap) leading comments
// strictly preceding line and after minLine, marking them emitted in the main stream.
func (ce *commentEmitter) detachLeadingForLine(minLine, line int) []comment {
	if ce == nil || line <= 0 {
		return nil
	}
	var endIdx int
	found := false
	for i := ce.idx; i < len(ce.comments); i++ {
		c := &ce.comments[i]
		if c.emitted || c.line <= minLine {
			continue
		}
		if c.line >= line {
			break
		}
		endIdx = i + 1
		found = true
	}
	if !found {
		return nil
	}
	// Walk backwards from endIdx while contiguous with target line.
	var picked []comment
	anchor := line
	for i := endIdx - 1; i >= ce.idx; i-- {
		c := &ce.comments[i]
		if c.emitted || c.line <= minLine {
			continue
		}
		if c.inline {
			break
		}
		if anchor-c.endLine > 1 {
			break
		}
		picked = append(picked, *c)
		c.emitted = true
		anchor = c.line
	}
	// Reverse into source order.
	for i, j := 0, len(picked)-1; i < j; i, j = i+1, j-1 {
		picked[i], picked[j] = picked[j], picked[i]
	}
	for ce.idx < len(ce.comments) && ce.comments[ce.idx].emitted {
		ce.idx++
	}
	return picked
}

// detachTrailingForLine removes and returns any inline comment on line.
func (ce *commentEmitter) detachTrailingForLine(line int) string {
	return ce.takeTrailing(line)
}

func (ce *commentEmitter) emitAllRemaining(sb *strings.Builder, indent int, blankLines []bool, lastLine *int, emittedAny *bool) {
	if ce == nil {
		return
	}
	for ce.idx < len(ce.comments) {
		c := &ce.comments[ce.idx]
		if c.emitted {
			ce.idx++
			continue
		}
		if *emittedAny && (c.blankBefore || ce.blankBefore(c.line, blankLines)) {
			if !strings.HasSuffix(sb.String(), "\n\n") {
				sb.WriteByte('\n')
			}
		}
		writeIndent(sb, indent)
		sb.WriteString(c.text)
		sb.WriteByte('\n')
		c.emitted = true
		*lastLine = c.endLine
		*emittedAny = true
		ce.idx++
	}
}
