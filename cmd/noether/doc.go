package main

import (
	"flag"
	"fmt"
	"os"
	"sort"
	"strings"

	"noether/internal/ast"
	"noether/internal/loader"
)

// DocEntry represents a structured documentation item for a builtin or declaration.
type DocEntry struct {
	Kind      string `json:"kind"` // "builtin" | "fn" | "type" | "dimension" | "unit" | "theorem" | "const" | "sym" | "let"
	Name      string `json:"name"`
	Category  string `json:"category,omitempty"`
	Version   string `json:"version,omitempty"` // "v1" | "v2" for builtins
	Signature string `json:"signature"`
	Summary   string `json:"summary,omitempty"`
	File      string `json:"file,omitempty"`
	Line      int    `json:"line,omitempty"`
	Pub       bool   `json:"pub,omitempty"`
}

func cmdDoc(args []string) int {
	fs := flag.NewFlagSet("doc", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	asJSON := fs.Bool("json", false, "output structured JSON")
	target, err := parseFlagsAndPositional(fs, args)
	if err != nil || target == "" {
		fmt.Fprintln(os.Stderr, "usage: noether doc [--json] <file|dir|builtin>")
		return 2
	}

	// 1. Check if target exists on disk (file or directory).
	if info, serr := os.Stat(target); serr == nil {
		var files []string
		if info.IsDir() {
			var ferr error
			files, _, ferr = collectNoeFiles([]string{target})
			if ferr != nil {
				fmt.Fprintf(os.Stderr, "error: %v\n", ferr)
				return 1
			}
			if len(files) == 0 {
				if *asJSON {
					writeJSON(map[string]any{"target": target, "entries": []DocEntry{}})
				} else {
					fmt.Printf("no .noe files found in %s\n", target)
				}
				return 0
			}
		} else {
			files = []string{target}
		}

		var entries []DocEntry
		for _, f := range files {
			g, lbag := loader.Load(f)
			if lbag != nil && lbag.HasErrors() {
				emitDiags(lbag, g.Sources, *asJSON)
				return 1
			}
			mod := g.Modules[g.Entry]
			if mod == nil || mod.File == nil {
				continue
			}
			entries = append(entries, extractFileDocs(f, mod.Source, mod.File)...)
		}

		if *asJSON {
			writeJSON(map[string]any{"target": target, "entries": entries})
		} else {
			printDocEntries(target, entries)
		}
		return 0
	}

	// 2. Check special listing keyword "builtins".
	if target == "builtins" {
		entries := allBuiltinDocs()
		if *asJSON {
			writeJSON(map[string]any{"target": "builtins", "entries": entries})
		} else {
			printDocEntries("builtins", entries)
		}
		return 0
	}

	// 3. Builtin lookup.
	if b, ok := lookupBuiltinDoc(target); ok {
		if *asJSON {
			writeJSON(b)
		} else {
			printSingleBuiltinDoc(b)
		}
		return 0
	}

	fmt.Fprintf(os.Stderr, "error: no file, directory, or builtin named %q\n", target)
	return 1
}

func extractFileDocs(path, src string, f *ast.File) []DocEntry {
	lines := strings.Split(strings.ReplaceAll(src, "\r\n", "\n"), "\n")
	var entries []DocEntry

	for _, item := range f.Items {
		switch d := item.(type) {
		case *ast.FnDecl:
			entries = append(entries, DocEntry{
				Kind:      "fn",
				Name:      d.Name,
				Signature: formatFnSig(d),
				Summary:   pickDoc(d.Doc, lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.TypeDecl:
			entries = append(entries, DocEntry{
				Kind:      "type",
				Name:      d.Name,
				Signature: formatTypeSig(d),
				Summary:   pickDoc(d.Doc, lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.DimDecl:
			sig := "dimension " + d.Name
			if d.Dim != nil {
				sig += " = " + ast.PrintNode(d.Dim)
			}
			if d.Pub {
				sig = "pub " + sig
			}
			entries = append(entries, DocEntry{
				Kind:      "dimension",
				Name:      d.Name,
				Signature: sig,
				Summary:   pickDoc(d.Doc, lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.UnitDecl:
			sig := "unit " + d.Name
			if d.Def != nil {
				sig += " = " + ast.PrintNode(d.Def)
			}
			if d.Pub {
				sig = "pub " + sig
			}
			entries = append(entries, DocEntry{
				Kind:      "unit",
				Name:      d.Name,
				Signature: sig,
				Summary:   pickDoc(d.Doc, lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.TheoremDecl:
			entries = append(entries, DocEntry{
				Kind:      "theorem",
				Name:      d.Name,
				Signature: formatTheoremSig(d),
				Summary:   pickDoc(d.Doc, lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.ConstDecl:
			sig := "const " + d.Name
			if d.Type != nil {
				sig += ": " + ast.PrintNode(d.Type)
			}
			if d.Pub {
				sig = "pub " + sig
			}
			entries = append(entries, DocEntry{
				Kind:      "const",
				Name:      d.Name,
				Signature: sig,
				Summary:   extractDocComment(lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.SymDecl:
			sig := "sym " + strings.Join(d.Names, ", ")
			if d.Type != nil {
				sig += ": " + ast.PrintNode(d.Type)
			}
			if d.Pub {
				sig = "pub " + sig
			}
			entries = append(entries, DocEntry{
				Kind:      "sym",
				Name:      strings.Join(d.Names, ", "),
				Signature: sig,
				Summary:   extractDocComment(lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		case *ast.LetDecl:
			if !d.Pub {
				continue
			}
			sig := "pub let "
			if d.Mutable {
				sig += "mut "
			}
			sig += d.Name
			if d.Type != nil {
				sig += ": " + ast.PrintNode(d.Type)
			}
			entries = append(entries, DocEntry{
				Kind:      "let",
				Name:      d.Name,
				Signature: sig,
				Summary:   extractDocComment(lines, d.Span.Line),
				File:      path,
				Line:      d.Span.Line,
				Pub:       d.Pub,
			})
		}
	}
	return entries
}

func formatFnSig(d *ast.FnDecl) string {
	var sb strings.Builder
	if d.Pub {
		sb.WriteString("pub ")
	}
	sb.WriteString("fn ")
	sb.WriteString(d.Name)
	if len(d.TypeParams) > 0 {
		sb.WriteByte('[')
		for i, tp := range d.TypeParams {
			if i > 0 {
				sb.WriteString(", ")
			}
			sb.WriteString(tp.Name)
			if tp.Bound != "" {
				sb.WriteString(": ")
				sb.WriteString(tp.Bound)
			}
		}
		sb.WriteByte(']')
	}
	sb.WriteByte('(')
	for i, p := range d.Params {
		if i > 0 {
			sb.WriteString(", ")
		}
		sb.WriteString(p.Name)
		if p.Type != nil {
			sb.WriteString(": ")
			sb.WriteString(ast.PrintNode(p.Type))
		}
	}
	sb.WriteByte(')')
	if d.ReturnType != nil {
		sb.WriteString(" -> ")
		sb.WriteString(ast.PrintNode(d.ReturnType))
	}
	for _, cl := range d.Clauses {
		sb.WriteByte(' ')
		sb.WriteString(cl.Kind)
		sb.WriteByte(' ')
		sb.WriteString(ast.PrintNode(cl.Expr))
	}
	return sb.String()
}

func formatTypeSig(d *ast.TypeDecl) string {
	var sb strings.Builder
	if d.Pub {
		sb.WriteString("pub ")
	}
	sb.WriteString("type ")
	sb.WriteString(d.Name)
	if len(d.TypeParams) > 0 {
		sb.WriteByte('[')
		for i, tp := range d.TypeParams {
			if i > 0 {
				sb.WriteString(", ")
			}
			sb.WriteString(tp.Name)
			if tp.Bound != "" {
				sb.WriteString(": ")
				sb.WriteString(tp.Bound)
			}
		}
		sb.WriteByte(']')
	}
	sb.WriteString(" = ")
	if len(d.Variants) > 0 {
		for i, v := range d.Variants {
			if i > 0 {
				sb.WriteString(" | ")
			}
			sb.WriteString(v.Name)
			if v.IsTuple {
				sb.WriteByte('(')
				for j, t := range v.TupleTypes {
					if j > 0 {
						sb.WriteString(", ")
					}
					sb.WriteString(ast.PrintNode(t))
				}
				sb.WriteByte(')')
			} else if v.IsRecord {
				sb.WriteString(" { ")
				for j, ft := range v.Fields {
					if j > 0 {
						sb.WriteString(", ")
					}
					sb.WriteString(ft.Name)
					sb.WriteString(": ")
					sb.WriteString(ast.PrintNode(ft.Type))
				}
				sb.WriteString(" }")
			}
		}
	} else if d.Alias != nil {
		sb.WriteString(ast.PrintNode(d.Alias))
	}
	return sb.String()
}

func formatTheoremSig(d *ast.TheoremDecl) string {
	var sb strings.Builder
	if d.Pub {
		sb.WriteString("pub ")
	}
	sb.WriteString("theorem ")
	sb.WriteString(d.Name)
	if len(d.Params) > 0 {
		sb.WriteByte('(')
		for i, p := range d.Params {
			if i > 0 {
				sb.WriteString(", ")
			}
			sb.WriteString(p.Name)
			if p.Type != nil {
				sb.WriteString(": ")
				sb.WriteString(ast.PrintNode(p.Type))
			}
		}
		sb.WriteByte(')')
	}
	if d.Requires != nil {
		sb.WriteString(" requires ")
		sb.WriteString(ast.PrintNode(d.Requires))
	}
	if d.Body != nil {
		sb.WriteString(" { ")
		sb.WriteString(ast.PrintNode(d.Body))
		sb.WriteString(" }")
	}
	if d.Strategy != "" {
		sb.WriteString(" by ")
		sb.WriteString(d.Strategy)
	}
	return sb.String()
}

func pickDoc(astDoc string, lines []string, line int) string {
	if s := strings.TrimSpace(astDoc); s != "" {
		return s
	}
	return extractDocComment(lines, line)
}

// extractDocComment reads contiguous // or /* ... */ comment lines immediately preceding line (1-indexed).
func extractDocComment(lines []string, line int) string {
	idx := line - 2 // 0-indexed line directly above declaration
	if idx < 0 || idx >= len(lines) {
		return ""
	}
	var rev []string
	// Handle immediately preceding single-line or multi-line block comment ending on idx.
	if strings.HasSuffix(strings.TrimSpace(lines[idx]), "*/") {
		for idx >= 0 {
			tr := strings.TrimSpace(lines[idx])
			rev = append(rev, tr)
			if strings.Contains(tr, "/*") {
				break
			}
			idx--
		}
		var out []string
		for i := len(rev) - 1; i >= 0; i-- {
			s := rev[i]
			s = strings.TrimPrefix(s, "/*")
			s = strings.TrimSuffix(s, "*/")
			s = strings.TrimPrefix(s, "*")
			s = strings.TrimSpace(s)
			if s != "" {
				out = append(out, s)
			}
		}
		return strings.Join(out, "\n")
	}

	// Handle contiguous // line comments.
	for idx >= 0 {
		tr := strings.TrimSpace(lines[idx])
		if strings.HasPrefix(tr, "//") {
			txt := strings.TrimPrefix(tr, "///")
			if txt == tr {
				txt = strings.TrimPrefix(tr, "//")
			}
			rev = append(rev, strings.TrimSpace(txt))
			idx--
			continue
		}
		break
	}
	if len(rev) == 0 {
		return ""
	}
	for i, j := 0, len(rev)-1; i < j; i, j = i+1, j-1 {
		rev[i], rev[j] = rev[j], rev[i]
	}
	return strings.Join(rev, "\n")
}

func printSingleBuiltinDoc(e DocEntry) {
	fmt.Printf("%s  [%s, %s]\n", e.Name, e.Category, e.Version)
	fmt.Printf("  %s\n", e.Signature)
	if e.Summary != "" {
		fmt.Printf("  %s\n", e.Summary)
	}
}

func printDocEntries(target string, entries []DocEntry) {
	if len(entries) == 0 {
		fmt.Printf("%s: no documented declarations found\n", target)
		return
	}
	fmt.Printf("doc %s (%d entries):\n", target, len(entries))
	for _, e := range entries {
		loc := ""
		if e.File != "" && e.Line > 0 {
			loc = fmt.Sprintf("  // %s:%d", e.File, e.Line)
		} else if e.Category != "" {
			loc = fmt.Sprintf("  // %s (%s)", e.Category, e.Version)
		}
		fmt.Printf("  %s%s\n", e.Signature, loc)
		if e.Summary != "" {
			for _, ln := range strings.Split(e.Summary, "\n") {
				fmt.Printf("    %s\n", ln)
			}
		}
	}
}

func lookupBuiltinDoc(name string) (DocEntry, bool) {
	for _, e := range builtinDocRegistry {
		if e.Name == name {
			return e, true
		}
	}
	return DocEntry{}, false
}

func allBuiltinDocs() []DocEntry {
	out := make([]DocEntry, len(builtinDocRegistry))
	copy(out, builtinDocRegistry)
	sort.Slice(out, func(i, j int) bool { return out[i].Name < out[j].Name })
	return out
}

// builtinDocRegistry covers canonical v1 and v2 Noether builtins (docs/BUILTINS.md & docs/BUILTINS_V2.md).
var builtinDocRegistry = []DocEntry{
	// Core I/O & utility (v1)
	{Kind: "builtin", Version: "v1", Category: "core", Name: "print", Signature: "print(...) -> ()", Summary: "Print values to stdout without trailing newline."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "println", Signature: "println(...) -> ()", Summary: "Print values to stdout followed by a newline."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "len", Signature: "len(x: String|List|Map|Tuple) -> Int", Summary: "Return length of a string, list, map, or tuple."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "str", Signature: "str(x: T) -> String", Summary: "Return string representation of x."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "fmt", Signature: "fmt(...) -> String", Summary: "Format arguments into a string."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "append_str", Signature: "append_str(a: String, b: String) -> String", Summary: "Concatenate two strings."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "assert", Signature: "assert(cond: Bool[, msg: String]) -> ()", Summary: "Runtime assertion; exits non-zero with E_RUNTIME_ASSERT if false."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "assert_eq", Signature: "assert_eq(a: T, b: T[, msg: String]) -> ()", Summary: "Exact equality assertion."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "steps", Signature: "steps() -> Int", Summary: "Return current execution meter step count."},
	{Kind: "builtin", Version: "v1", Category: "core", Name: "verify_cert", Signature: "verify_cert(cert: Cert) -> Bool", Summary: "Re-verify a proof certificate inside the isolated TCB kernel."},

	// Numeric, interval & elementary math (v1)
	{Kind: "builtin", Version: "v1", Category: "num", Name: "idiv", Signature: "idiv(a: Int, b: Int) -> Int", Summary: "Truncated integer quotient (b != 0)."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "floor_div", Signature: "floor_div(a: Int, b: Int) -> Int", Summary: "Floor integer quotient (b != 0)."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "abs", Signature: "abs(x: Num|Qty) -> Num|Qty", Summary: "Absolute value preserving exactness and physical dimension."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "min", Signature: "min(a: Num, b: Num) -> Num", Summary: "Exact minimum of two numbers."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "max", Signature: "max(a: Num, b: Num) -> Num", Summary: "Exact maximum of two numbers."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "floor", Signature: "floor(x: Rat|Float) -> Int", Summary: "Floor to arbitrary-precision Int."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "ceil", Signature: "ceil(x: Rat|Float) -> Int", Summary: "Ceiling to arbitrary-precision Int."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "ilog2", Signature: "ilog2(n: Int) -> Int", Summary: "Exact floor(log2(n)) for n >= 1."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "int", Signature: "int(x: Int|Rat|String|Bool) -> Int", Summary: "Explicit conversion to Int (truncates Rat)."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "rat", Signature: "rat(p: Int[, q: Int]) -> Rat", Summary: "Construct exact rational p/q (default q = 1)."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "num", Signature: "num(q: Rat) -> Int", Summary: "Numerator of canonical rational q."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "den", Signature: "den(q: Rat) -> Int", Summary: "Denominator of canonical rational q."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "to_float", Signature: "to_float(x: Int|Rat|Float) -> Float", Summary: "Explicit lossy conversion to IEEE-754 float64."},
	{Kind: "builtin", Version: "v1", Category: "num", Name: "rat_exact_ieee", Signature: "rat_exact_ieee(f: Float) -> Rat", Summary: "Exact dyadic rational representation of IEEE-754 float64."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "interval", Signature: "interval(lo: Int|Rat[, hi: Int|Rat[, prec: Int]]) -> Interval", Summary: "Outward-rounded interval enclosure (default hi = lo, prec = 128)."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "interval_from_float", Signature: "interval_from_float(f: Float) -> Interval", Summary: "Explicit point interval from IEEE-754 float64."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "interval_ulp", Signature: "interval_ulp(f: Float) -> Interval", Summary: "Explicit [next_down(f), next_up(f)] enclosure."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "lo", Signature: "lo(iv: Interval) -> Float", Summary: "Lower endpoint of interval."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "hi", Signature: "hi(iv: Interval) -> Float", Summary: "Upper endpoint of interval."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "midpoint", Signature: "midpoint(iv: Interval) -> Float", Summary: "Midpoint of interval."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "width", Signature: "width(iv: Interval) -> Float", Summary: "Width (hi - lo) of interval."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "iv_pi", Signature: "iv_pi([prec: Int]) -> Interval", Summary: "Certified outward-rounded pi."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "iv_e", Signature: "iv_e([prec: Int]) -> Interval", Summary: "Certified outward-rounded Euler's number e."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "sqrt", Signature: "sqrt(x: Float|Interval|Rat|Qty|Sym) -> ...", Summary: "Square root (halves dimension exponents; outward-rounded for Interval)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "pow", Signature: "pow(x: Num|Qty|Sym, r: Int|Rat) -> ...", Summary: "Power (equivalent to x^r)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "atan2", Signature: "atan2(y, x) -> ...", Summary: "Two-argument arctangent (requires equal physical dimensions)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "sin", Signature: "sin(x: Float|Interval|Dual|Sym) -> ...", Summary: "Sine (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "cos", Signature: "cos(x: Float|Interval|Dual|Sym) -> ...", Summary: "Cosine (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "tan", Signature: "tan(x: Float|Interval|Dual|Sym) -> ...", Summary: "Tangent (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "asin", Signature: "asin(x: Float|Dual|Sym) -> ...", Summary: "Arcsine (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "acos", Signature: "acos(x: Float|Dual|Sym) -> ...", Summary: "Arccosine (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "atan", Signature: "atan(x: Float|Interval|Dual|Sym) -> ...", Summary: "Arctangent (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "sinh", Signature: "sinh(x: Float|Dual|Sym) -> ...", Summary: "Hyperbolic sine (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "cosh", Signature: "cosh(x: Float|Dual|Sym) -> ...", Summary: "Hyperbolic cosine (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "tanh", Signature: "tanh(x: Float|Interval|Dual|Sym) -> ...", Summary: "Hyperbolic tangent (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "exp", Signature: "exp(x: Float|Interval|Dual|Sym) -> ...", Summary: "Exponential (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "ln", Signature: "ln(x: Float|Interval|Dual|Sym) -> ...", Summary: "Natural logarithm (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "log", Signature: "log(x: Float|Dual|Sym) -> ...", Summary: "Natural logarithm alias (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "log2", Signature: "log2(x: Float|Dual|Sym) -> ...", Summary: "Base-2 logarithm (dimensionless input required)."},
	{Kind: "builtin", Version: "v1", Category: "math", Name: "log10", Signature: "log10(x: Float|Dual|Sym) -> ...", Summary: "Base-10 logarithm (dimensionless input required)."},

	// Number theory & certified bounds (v1)
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "gcd", Signature: "gcd(a: Int, b: Int) -> Int", Summary: "Exact greatest common divisor."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "xgcd", Signature: "xgcd(a: Int, b: Int) -> (Int, Int, Int)", Summary: "Extended GCD returning (g, x, y) with a*x + b*y = g."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "mod_inv", Signature: "mod_inv(a: Int, m: Int) -> Int", Summary: "Modular multiplicative inverse (requires gcd(a, m) == 1)."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "pow_mod", Signature: "pow_mod(a: Int, e: Int, m: Int) -> Int", Summary: "Exact modular exponentiation a^e mod m."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "is_prime", Signature: "is_prime(n: Int) -> #{ status: String, cert: Cert }", Summary: "Deterministic MR (<2^64) or BPSW (>=2^64) primality check."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "prime_cert", Signature: "prime_cert(n: Int[, witnesses]) -> #{ status: ProofStatus, prime_status: String, cert: Cert }", Summary: "Kernel-verified Pratt/deterministic prime proof."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "prime_gaps", Signature: "prime_gaps(lo: Int, hi: Int) -> #{ count, max_gap, gap_start, gap_end }", Summary: "Exact prime gap scan over [lo, hi]."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "collatz_steps", Signature: "collatz_steps(n: Int) -> #{ steps: Int, peak: Int }", Summary: "Exact overflow-free Collatz trajectory stats."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "collatz_sieve", Signature: "collatz_sieve(k: Int) -> #{ k, rule_count, covered_residues, total_residues, rules, status, cert }", Summary: "Kernel-checked mod-2^k affine contraction rules."},
	{Kind: "builtin", Version: "v1", Category: "nt", Name: "collatz_range", Signature: "collatz_range(lo: Int, hi: Int) -> #{ lo, hi, max_steps, max_steps_n, max_peak, max_peak_n, status, cert }", Summary: "Exhaustive zero-overflow BOUNDED Collatz verification."},
	{Kind: "builtin", Version: "v1", Category: "interval", Name: "bisect_root", Signature: "bisect_root(expr: Sym, var: Sym|String, lo: Int|Rat, hi: Int|Rat, tol: Int|Rat) -> #{ status, root, width, iters, cert }", Summary: "Certified outward-rounded root isolation via Interval Newton + bisection."},
	{Kind: "builtin", Version: "v1", Category: "proof", Name: "verify_sos", Signature: "verify_sos(poly: Sym, terms: List[(Rat, Sym)], lower_bound: Rat) -> #{ status, cert }", Summary: "Kernel-verified Q-SOS identity poly - lower_bound == sum c_i * q_i^2."},

	// Symbolic CAS, AD & mechanics (v1)
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "diff", Signature: "diff(expr: Sym, var: Sym|String) -> Sym", Summary: "Exact symbolic derivative."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "grad", Signature: "grad(expr: Sym, vars: List[Sym]) -> List[Sym]", Summary: "Symbolic gradient vector."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "jacobian", Signature: "jacobian(exprs: List[Sym], vars: List[Sym]) -> List[List[Sym]]", Summary: "Symbolic Jacobian matrix."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "hessian", Signature: "hessian(expr: Sym, vars: List[Sym]) -> List[List[Sym]]", Summary: "Symbolic Hessian matrix."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "taylor", Signature: "taylor(expr: Sym, var: Sym|String, x0: Int|Rat|Sym, order: Int) -> Sym", Summary: "Exact Taylor polynomial expansion."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "simplify", Signature: "simplify(expr: Sym) -> Sym", Summary: "Canonical symbolic simplification."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "poly_eq", Signature: "poly_eq(lhs: Sym, rhs: Sym) -> #{ status, residual, witness, cert }", Summary: "Exact multivariate polynomial/rational equality proof."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "subst", Signature: "subst(expr: Sym, env_map: Map) -> Sym|Num", Summary: "Substitute variables in a symbolic expression."},
	{Kind: "builtin", Version: "v1", Category: "sym", Name: "eval_sym", Signature: "eval_sym(expr: Sym, env_map: Map) -> Num", Summary: "Evaluate symbolic expression with numeric bindings."},
	{Kind: "builtin", Version: "v1", Category: "ad", Name: "dual", Signature: "dual(val: Num|Qty, deriv: Num|Qty) -> Dual", Summary: "Construct forward-mode unit-preserving dual number."},
	{Kind: "builtin", Version: "v1", Category: "ad", Name: "dual_val", Signature: "dual_val(d: Dual) -> Num|Qty", Summary: "Extract primal value from dual number."},
	{Kind: "builtin", Version: "v1", Category: "ad", Name: "dual_deriv", Signature: "dual_deriv(d: Dual) -> Num|Qty", Summary: "Extract derivative from dual number."},
	{Kind: "builtin", Version: "v1", Category: "mech", Name: "euler_lagrange", Signature: "euler_lagrange(L: Sym, qs: List[Sym], qds: List[Sym]) -> List[Sym]", Summary: "Compute Euler-Lagrange equations d/dt(dL/dqd) - dL/dq."},
	{Kind: "builtin", Version: "v1", Category: "mech", Name: "legendre", Signature: "legendre(L: Sym, qs: List[Sym], qds: List[Sym], ps: List[Sym]) -> Sym", Summary: "Exact Bareiss Legendre transform L -> H."},
	{Kind: "builtin", Version: "v1", Category: "mech", Name: "hamilton_eqs", Signature: "hamilton_eqs(H: Sym, qs: List[Sym], ps: List[Sym]) -> #{ qd: List[Sym], pd: List[Sym] }", Summary: "Compute Hamilton's equations of motion."},
	{Kind: "builtin", Version: "v1", Category: "mech", Name: "poisson", Signature: "poisson(f: Sym, g: Sym, qs: List[Sym], ps: List[Sym]) -> Sym", Summary: "Canonical Poisson bracket {f, g}."},
	{Kind: "builtin", Version: "v1", Category: "mech", Name: "buckingham_pi", Signature: "buckingham_pi(vars_map: Map[String, Qty]) -> #{ rank, num_groups, groups, formatted, status, cert }", Summary: "Exact Q RREF dimensionless nullspace groups."},

	// Collections & SAT (v1)
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "push", Signature: "push(list: List[T], val: T) -> List[T]", Summary: "Return new list with val appended."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "slice", Signature: "slice(list: List[T], lo: Int, hi: Int) -> List[T]", Summary: "Return half-open slice list[lo..hi)."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "range", Signature: "range(lo: Int, hi: Int) -> List[Int]", Summary: "Return list of integers in half-open [lo, hi)."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "map", Signature: "map(list: List[T], fn: fn(T)->U) -> List[U]", Summary: "Map function over list."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "filter", Signature: "filter(list: List[T], fn: fn(T)->Bool) -> List[T]", Summary: "Filter list keeping elements matching predicate."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "fold", Signature: "fold(list: List[T], init: U, fn: fn(U, T)->U) -> U", Summary: "Left fold over list."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "sorted", Signature: "sorted(list: List) -> Bool", Summary: "Check whether list elements are in non-decreasing order."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "keys", Signature: "keys(map: Map) -> List", Summary: "Return keys of a map."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "values", Signature: "values(map: Map) -> List", Summary: "Return values of a map."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "has_key", Signature: "has_key(map: Map, k) -> Bool", Summary: "Check if key exists in map."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "get", Signature: "get(map: Map, k[, default]) -> V", Summary: "Look up key in map with optional default."},
	{Kind: "builtin", Version: "v1", Category: "collections", Name: "set", Signature: "set(map: Map, k, v) -> Map", Summary: "Return new map with key k mapped to v."},
	{Kind: "builtin", Version: "v1", Category: "sat", Name: "ramsey_cnf", Signature: "ramsey_cnf(n: Int, r: Int, s: Int) -> #{ vars, clauses, num_vars, num_clauses }", Summary: "Build raw CNF for R(r, s) 2-coloring of K_n."},
	{Kind: "builtin", Version: "v1", Category: "sat", Name: "solve_cnf", Signature: "solve_cnf(num_vars: Int, clauses: List[List[Int]]) -> SatResult", Summary: "Run CDCL SAT with isolated RUP/model kernel verification."},
	{Kind: "builtin", Version: "v1", Category: "sat", Name: "is_sat", Signature: "is_sat(res: SatResult) -> Bool", Summary: "Convenience accessor returning whether solver result is SAT."},
	{Kind: "builtin", Version: "v1", Category: "sat", Name: "status_of", Signature: "status_of(res: Record) -> ProofStatus", Summary: "Convenience accessor returning res.status."},

	// Parallel primitives (v2)
	{Kind: "builtin", Version: "v2", Category: "par", Name: "par_map", Signature: "par_map(xs: List[T], fn: fn(T)->U[, workers: Int]) -> List[U]", Summary: "Deterministic parallel map; rejects outer let mut capture with E_PAR_MUTABLE_CAPTURE."},
	{Kind: "builtin", Version: "v2", Category: "par", Name: "par_filter", Signature: "par_filter(xs: List[T], fn: fn(T)->Bool[, workers: Int]) -> List[T]", Summary: "Deterministic parallel filter preserving element order."},
	{Kind: "builtin", Version: "v2", Category: "par", Name: "par_reduce", Signature: "par_reduce(xs: List[T], init: U, combine: fn(U, U)->U[, workers: Int]) -> U", Summary: "Balanced binary tree reduction over chunks + left-fold with init."},
	{Kind: "builtin", Version: "v2", Category: "par", Name: "par_range", Signature: "par_range(lo: Int, hi: Int, fn: fn(Int)->U[, workers: Int]) -> List[U]", Summary: "Half-open [lo, hi) deterministic parallel map."},

	// Complex & certified inverse-trig/hyperbolic (v2)
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "complex", Signature: "complex(re: Int|Rat, im: Int|Rat) -> Complex", Summary: "Construct exact ComplexRat."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "complex_iv", Signature: "complex_iv(re: Interval|Int|Rat, im: Interval|Int|Rat) -> Complex", Summary: "Construct certified outward-rounded ComplexIV."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "complex_f64", Signature: "complex_f64(re: Float, im: Float) -> Complex", Summary: "Construct explicit IEEE-754 ComplexFloat."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_re", Signature: "c_re(z: Complex) -> Rat|Interval|Float", Summary: "Real part preserving exactness mode."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_im", Signature: "c_im(z: Complex) -> Rat|Interval|Float", Summary: "Imaginary part preserving exactness mode."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_conj", Signature: "c_conj(z: Complex) -> Complex", Summary: "Complex conjugate."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_abs2", Signature: "c_abs2(z: Complex) -> Rat|Interval|Float", Summary: "Squared modulus re^2 + im^2."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_abs", Signature: "c_abs(z: Complex) -> Interval|Float", Summary: "Modulus sqrt(re^2 + im^2)."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_arg", Signature: "c_arg(z: Complex) -> Interval|Float", Summary: "Phase angle via IVAtan2/atan2."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_exp", Signature: "c_exp(z: Complex) -> Complex", Summary: "Complex exponential."},
	{Kind: "builtin", Version: "v2", Category: "complex", Name: "c_sqrt", Signature: "c_sqrt(z: Complex) -> Complex", Summary: "Principal complex square root."},
	{Kind: "builtin", Version: "v2", Category: "interval", Name: "iv_atan", Signature: "iv_atan(iv: Interval|Int|Rat) -> Interval", Summary: "Certified outward-rounded arctangent."},
	{Kind: "builtin", Version: "v2", Category: "interval", Name: "iv_atan2", Signature: "iv_atan2(y: Interval|Int|Rat, x: Interval|Int|Rat) -> Interval", Summary: "Certified outward-rounded two-argument arctangent."},
	{Kind: "builtin", Version: "v2", Category: "interval", Name: "iv_tanh", Signature: "iv_tanh(iv: Interval|Int|Rat) -> Interval", Summary: "Certified outward-rounded hyperbolic tangent."},

	// Tensor & radix-2 FFT (v2)
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "tensor", Signature: "tensor(data: List[, shape: List[Int]]) -> Tensor", Summary: "Construct flat row-major N-D tensor (shape inferred if omitted)."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "zeros", Signature: "zeros(shape: List[Int]) -> Tensor", Summary: "Zero-filled tensor with given shape."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "ones", Signature: "ones(shape: List[Int]) -> Tensor", Summary: "One-filled tensor with given shape."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "eye", Signature: "eye(n: Int) -> Tensor", Summary: "n x n identity tensor."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "reshape", Signature: "reshape(t: Tensor, shape: List[Int]) -> Tensor", Summary: "Reshape tensor (supports one -1 inferred dimension)."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "transpose", Signature: "transpose(t: Tensor[, axes: List[Int]]) -> Tensor", Summary: "2D transpose or general axis permutation."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "matmul", Signature: "matmul(a: Tensor, b: Tensor) -> Tensor", Summary: "2D or batched matrix multiplication (E_SHAPE_MISMATCH / E_DIM_MISMATCH)."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "dot", Signature: "dot(a: Tensor, b: Tensor) -> Float", Summary: "1D tensor dot product."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "einsum", Signature: "einsum(spec: String, ...ts: Tensor) -> Tensor", Summary: "Einstein summation contraction (e.g. \"ij,jk->ik\", \"ii->\")."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "t_norm", Signature: "t_norm(t: Tensor) -> Float", Summary: "L2 norm of tensor."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "t_sum", Signature: "t_sum(t: Tensor) -> Float", Summary: "Sum of tensor elements."},
	{Kind: "builtin", Version: "v2", Category: "tensor", Name: "t_mean", Signature: "t_mean(t: Tensor) -> Float", Summary: "Mean of tensor elements."},
	{Kind: "builtin", Version: "v2", Category: "fft", Name: "fft1d", Signature: "fft1d(xs: List[Complex|Float]) -> List[Complex]", Summary: "1D radix-2 Cooley-Tukey FFT (E_FFT_SIZE if len not 2^m)."},
	{Kind: "builtin", Version: "v2", Category: "fft", Name: "ifft1d", Signature: "ifft1d(xs: List[Complex|Float]) -> List[Complex]", Summary: "1D radix-2 inverse FFT (E_FFT_SIZE if len not 2^m)."},
	{Kind: "builtin", Version: "v2", Category: "fft", Name: "fft2d", Signature: "fft2d(xs: List[Complex|Float], rows: Int, cols: Int) -> List[Complex]", Summary: "2D radix-2 FFT (E_FFT_SIZE if rows/cols not 2^m)."},
	{Kind: "builtin", Version: "v2", Category: "fft", Name: "ifft2d", Signature: "ifft2d(xs: List[Complex|Float], rows: Int, cols: Int) -> List[Complex]", Summary: "2D radix-2 inverse FFT (E_FFT_SIZE if rows/cols not 2^m)."},

	// Reverse-mode AD (v2)
	{Kind: "builtin", Version: "v2", Category: "revad", Name: "rev_grad", Signature: "rev_grad(fn: fn(List[Var])->Var, x: List[Num]) -> #{ value, grad, status: CHECKED }", Summary: "Reverse-mode gradient via Wengert tape."},
	{Kind: "builtin", Version: "v2", Category: "revad", Name: "rev_jacobian", Signature: "rev_jacobian(fn: fn(List[Var])->List[Var], x: List[Num]) -> #{ values, jacobian, status: CHECKED }", Summary: "Reverse-mode Jacobian matrix via Wengert tape."},
	{Kind: "builtin", Version: "v2", Category: "revad", Name: "rev_hessian", Signature: "rev_hessian(fn: fn(List[Var])->Var, x: List[Num]) -> #{ hessian, status: CHECKED }", Summary: "Reverse-mode Hessian matrix."},

	// Grobner basis & exact/certified linear algebra (v2)
	{Kind: "builtin", Version: "v2", Category: "sym", Name: "grobner", Signature: "grobner(gens: List[Sym], vars: List[Sym|String][, order: String]) -> #{ order, vars, basis, count }", Summary: "Compute reduced Grobner basis over Q (grevlex|grlex|lex)."},
	{Kind: "builtin", Version: "v2", Category: "sym", Name: "ideal_mem", Signature: "ideal_mem(gens: List[Sym], vars: List[Sym|String], target: Sym[, order: String]) -> #{ member, cofactors, remainder, status, cert }", Summary: "Exact ideal membership proof with RuleGrobnerIdeal certificate."},
	{Kind: "builtin", Version: "v2", Category: "sym", Name: "nullstellensatz", Signature: "nullstellensatz(gens: List[Sym], vars: List[Sym|String][, order: String]) -> #{ inconsistent, cofactors, status, cert }", Summary: "Hilbert Nullstellensatz inconsistency proof (1 = sum r_j f_j) with RuleNullstellensatz cert."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "mat_det", Signature: "mat_det(a: Mat) -> #{ det: Rat, status: PROVED, cert: Cert }", Summary: "Exact Q determinant with LU certificate (RuleMatCert)."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "mat_rref", Signature: "mat_rref(a: Mat) -> #{ rref, rank, pivots, status: PROVED, cert: Cert }", Summary: "Exact Q reduced row echelon form with RuleMatCert."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "mat_inv", Signature: "mat_inv(a: Mat) -> #{ inv: Mat, status: PROVED, cert: Cert }", Summary: "Exact Q matrix inverse with RuleMatCert (A*B=I)."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "mat_nullspace", Signature: "mat_nullspace(a: Mat) -> #{ basis, nullity, status: PROVED, cert: Cert }", Summary: "Exact Q nullspace basis with RuleMatCert."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "mat_solve", Signature: "mat_solve(a: Mat, b: Vec) -> #{ x: Vec, status: PROVED, cert: Cert }", Summary: "Exact Q linear solve A*x=b with RuleMatCert."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "mat_charpoly", Signature: "mat_charpoly(a: Mat) -> #{ coeffs: List[Rat], status: PROVED, cert: Cert }", Summary: "Exact Q characteristic polynomial (Faddeev-LeVerrier) with n+1 LU witnesses."},
	{Kind: "builtin", Version: "v2", Category: "linalg", Name: "krawczyk_solve", Signature: "krawczyk_solve(a_iv: MatIV, b_iv: VecIV[, prec: Int]) -> #{ box, unique, iters, status, cert }", Summary: "Outward-rounded Krawczyk certified interval linear solve."},

	// Combinatorics, SMT, ODE & BMC (v2)
	{Kind: "builtin", Version: "v2", Category: "sat", Name: "schur_cnf", Signature: "schur_cnf(n: Int, colors: Int) -> #{ vars, num_vars, num_clauses, clauses }", Summary: "Build raw Schur S(colors) CNF without symmetry breaking."},
	{Kind: "builtin", Version: "v2", Category: "smt", Name: "smt_solve", Signature: "smt_solve(spec: Map) -> #{ status, sat, model, rat_env, lemmas, rup_clauses, cert }", Summary: "DPLL(T) SMT-lite solver (EUF/LRA/LIA/BV/arrays) emitting RuleSmtModel or RuleSmtUnsat."},
	{Kind: "builtin", Version: "v2", Category: "ode", Name: "ode_enclose", Signature: "ode_enclose(spec: Map) -> #{ status, verified, steps, t_end, y_end, widths, cert }", Summary: "Certified ODE interval Taylor enclosure with Picard-Lindelof verification (RuleOdeEnclosure)."},
	{Kind: "builtin", Version: "v2", Category: "bmc", Name: "bmc_check", Signature: "bmc_check(spec: Map) -> #{ status, mode, bound, trace, failing_step, cert }", Summary: "Bounded model checking and k-induction emitting RuleBmcCert."},
	{Kind: "builtin", Version: "v2", Category: "bmc", Name: "synthesize", Signature: "synthesize(spec: Map) -> #{ status, candidate, params, iterations, counterexamples, cert }", Summary: "CEGIS-lite synthesis emitting RuleSynthCert."},

	// Quantum & PDE (v2)
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "pauli_x", Signature: "pauli_x() -> MatComplex", Summary: "Exact 2x2 ComplexRat Pauli-X matrix."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "pauli_y", Signature: "pauli_y() -> MatComplex", Summary: "Exact 2x2 ComplexRat Pauli-Y matrix."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "pauli_z", Signature: "pauli_z() -> MatComplex", Summary: "Exact 2x2 ComplexRat Pauli-Z matrix."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "kron", Signature: "kron(a: MatComplex, b: MatComplex) -> MatComplex", Summary: "Kronecker tensor product of complex matrices."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "is_hermitian", Signature: "is_hermitian(a: MatComplex) -> #{ ok, status, cert }", Summary: "Check Hermitian condition A† == A with RuleQuantumCert."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "is_unitary", Signature: "is_unitary(a: MatComplex) -> #{ ok, status, cert }", Summary: "Check Unitary condition U†U == I with RuleQuantumCert."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "commutator", Signature: "commutator(a: MatComplex, b: MatComplex) -> MatComplex", Summary: "Matrix commutator [A, B] = A*B - B*A."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "expect", Signature: "expect(psi: VecComplex, a: MatComplex) -> Complex", Summary: "Expectation value <psi|A|psi>."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "heisenberg_check", Signature: "heisenberg_check(psi: VecComplex, a: MatComplex, b: MatComplex) -> #{ ok, tight, status, cert }", Summary: "Verify Heisenberg-Robertson uncertainty relation with RuleQuantumCert."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "schrodinger_split_step", Signature: "schrodinger_split_step(spec: Map) -> #{ status, steps, max_norm_err, unitarity_err, energy0, max_energy_drift, mean_x, prob, x, cert }", Summary: "1D Strang Split-Step Fourier Schrodinger solver (periodic BC)."},
	{Kind: "builtin", Version: "v2", Category: "quantum", Name: "schrodinger_cn", Signature: "schrodinger_cn(spec: Map) -> #{ status, steps, max_norm_err, unitarity_err, energy0, max_energy_drift, mean_x, prob, x, cert }", Summary: "1D Crank-Nicolson Schrodinger solver (Dirichlet BC)."},
	{Kind: "builtin", Version: "v2", Category: "pde", Name: "pde_heat_1d", Signature: "pde_heat_1d(spec: Map) -> #{ status, scheme, cfl, cfl_limit, exact_err, u, x, cert }", Summary: "1D Heat equation solver (FTCS/CN) with E_CFL_VIOLATION guard and RulePdeMonitor cert."},
	{Kind: "builtin", Version: "v2", Category: "pde", Name: "pde_wave_1d", Signature: "pde_wave_1d(spec: Map) -> #{ status, scheme, cfl, cfl_limit, exact_err, u, x, cert }", Summary: "1D Wave equation leapfrog solver with CFL guard."},
	{Kind: "builtin", Version: "v2", Category: "pde", Name: "pde_burgers_1d", Signature: "pde_burgers_1d(spec: Map) -> #{ status, scheme, cfl, cfl_limit, exact_err, u, x, cert }", Summary: "1D viscous Burgers equation solver (Rusanov/upwind)."},
	{Kind: "builtin", Version: "v2", Category: "pde", Name: "navier_stokes_2d", Signature: "navier_stokes_2d(spec: Map) -> #{ status, scheme, n, adv_cfl, diff_cfl, max_div, energy0, energy_end, energy_ratio, enstrophy0, enstrophy_end, dissipation_err, exact_err, omega, cert }", Summary: "2D incompressible Navier-Stokes vorticity-streamfunction solver on [0, 2pi)^2."},
	{Kind: "builtin", Version: "v2", Category: "model", Name: "qubit_model", Signature: "qubit_model(alpha: Complex, beta: Complex) -> #{ kind, actual_hardware, claim, ket, p0, p1, norm2, normalized, status, cert }", Summary: "Mathematical qubit model. Can represent a qubit state. Not physical hardware. Exact states are PROVED or REFUTED; intervals CERTIFIED; floats CHECKED."},
	{Kind: "builtin", Version: "v2", Category: "model", Name: "qubit_apply", Signature: "qubit_apply(model: Record, gate: MatComplex) -> #{ kind, actual_hardware, claim, ket, p0, p1, norm2, normalized, status, cert }", Summary: "Apply a 2x2 model gate to a mathematical qubit record. The result remains a model, not hardware."},
	{Kind: "builtin", Version: "v2", Category: "model", Name: "bioelectric_model", Signature: "bioelectric_model(spec: Map) -> #{ kind, actual_cell, claim, model, status, verified, steps, t_end, v_end, cert }", Summary: "Mathematical leak or gap-junction membrane model. Can represent a bioelectric voltage. Not a living cell. CERTIFIED only with a verified OdeEnclosure."},

	// Scientific plot export (v2)
	{Kind: "builtin", Version: "v2", Category: "plot", Name: "plot_svg", Signature: "plot_svg(path: String, svg: String) -> String", Summary: "Write SVG string to path and return path."},
	{Kind: "builtin", Version: "v2", Category: "plot", Name: "plot_curve_svg", Signature: "plot_curve_svg(spec: Map) -> String", Summary: "Render standalone XML-escaped SVG line plot."},
	{Kind: "builtin", Version: "v2", Category: "plot", Name: "plot_heatmap_svg", Signature: "plot_heatmap_svg(spec: Map) -> String", Summary: "Render standalone XML-escaped SVG heatmap (viridis|rdbu)."},
}
