package repl

import (
	"bufio"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"noether/internal/ast"
	"noether/internal/diag"
	"noether/internal/eval"
	nfmt "noether/internal/fmt"
	"noether/internal/kernel"
	"noether/internal/loader"
	"noether/internal/types"
	"noether/internal/value"
	"noether/internal/vm"
)

const defaultEngine = "tree"

type sessionState struct {
	engine        string
	sess          *eval.Session
	out           io.Writer
	history       strings.Builder
	treeSyncedLen int
	vmObs         []kernel.Obligation
	vmOptsFn      func(eval.Options) vm.Options
}

// Start launches the interactive Noether REPL using the default engine ("tree").
func Start(in io.Reader, out io.Writer, opts eval.Options) error {
	return StartWithEngine(in, out, opts, defaultEngine)
}

// StartWithEngine launches the interactive Noether REPL with the requested execution engine ("tree" or "vm").
func StartWithEngine(in io.Reader, out io.Writer, opts eval.Options, engine string) error {
	return start(in, out, opts, engine, nil)
}

// StartWithVMOptions launches the interactive REPL with an optional hook that builds vm.Options
// (for example, attaching eval's shared domain bridge callbacks).
func StartWithVMOptions(in io.Reader, out io.Writer, opts eval.Options, engine string, vmOptsFn func(eval.Options) vm.Options) error {
	return start(in, out, opts, engine, vmOptsFn)
}

func start(in io.Reader, out io.Writer, opts eval.Options, engine string, vmOptsFn func(eval.Options) vm.Options) error {
	if engine == "" {
		engine = defaultEngine
	}
	if engine != "tree" && engine != "vm" {
		return fmt.Errorf("unknown engine %q (expected \"vm\" or \"tree\")", engine)
	}

	sess := eval.NewSession(opts)
	sess.Eval.Stdout = func(s string) {
		fmt.Fprint(out, s)
	}
	st := &sessionState{
		engine:   engine,
		sess:     sess,
		out:      out,
		vmOptsFn: vmOptsFn,
	}

	fmt.Fprintln(out, "Noether REPL — type :help for commands, :quit to exit.")

	reader := bufio.NewReader(in)
	var buf strings.Builder

	for {
		if buf.Len() == 0 {
			fmt.Fprint(out, "noether> ")
		} else {
			fmt.Fprint(out, "   ...> ")
		}
		rawLine, rerr := reader.ReadString('\n')
		if rerr != nil && rerr != io.EOF {
			return rerr
		}
		if len(rawLine) == 0 && rerr == io.EOF {
			if buf.Len() == 0 {
				fmt.Fprintln(out)
				break
			}
			input := buf.String()
			buf.Reset()
			execREPLLine(input, st)
			break
		}
		line := strings.TrimRight(rawLine, "\r\n")
		trimmed := strings.TrimSpace(line)

		// Meta-commands only when buffer is empty
		if buf.Len() == 0 && strings.HasPrefix(trimmed, ":") {
			quit := handleMetaCommand(trimmed, st)
			if quit {
				return nil
			}
			if rerr == io.EOF {
				break
			}
			continue
		}
		if buf.Len() == 0 && trimmed == "" {
			if rerr == io.EOF {
				break
			}
			continue
		}

		buf.WriteString(line)
		buf.WriteByte('\n')

		if delimiterDepth(buf.String()) > 0 && rerr != io.EOF {
			continue
		}

		input := buf.String()
		buf.Reset()
		execREPLLine(input, st)
		if rerr == io.EOF {
			break
		}
	}
	return nil
}

func handleMetaCommand(cmd string, st *sessionState) bool {
	parts := strings.SplitN(cmd, " ", 2)
	verb := parts[0]
	arg := ""
	if len(parts) > 1 {
		arg = strings.TrimSpace(parts[1])
	}
	out := st.out

	switch verb {
	case ":quit", ":q", ":exit":
		return true

	case ":help", ":h":
		fmt.Fprintln(out, "REPL commands:")
		fmt.Fprintln(out, "  :t <expr>        Inspect inferred value/type of expression")
		fmt.Fprintln(out, "  :dim <expr>      Inspect physical dimension of expression")
		fmt.Fprintln(out, "  :ast <expr>      Print parsed AST representation")
		fmt.Fprintln(out, "  :fmt [code]      Format expression/code canonically (defaults to session history)")
		fmt.Fprintln(out, "  :engine [vm|tree] Show or switch execution engine")
		fmt.Fprintln(out, "  :cert [path]     Show session obligations or write cert/v1 or cert/v2 JSON to path")
		fmt.Fprintln(out, "  :help            Show this help message")
		fmt.Fprintln(out, "  :quit            Exit REPL")

	case ":engine":
		if arg == "" {
			fmt.Fprintf(out, "engine: %s\n", st.engine)
			return false
		}
		if arg != "vm" && arg != "tree" {
			fmt.Fprintf(out, "error: unknown engine %q (expected \"vm\" or \"tree\")\n", arg)
			return false
		}
		st.engine = arg
		if arg == "tree" && st.treeSyncedLen < st.history.Len() {
			if err := syncTreeSession(st); err != nil {
				fmt.Fprintf(out, "error: failed to sync bindings to tree engine: %v\n", err)
			}
		}
		fmt.Fprintf(out, "engine: %s\n", st.engine)

	case ":fmt":
		src := arg
		if src == "" {
			if st.history.Len() == 0 {
				fmt.Fprintln(out, "usage: :fmt <code>")
				return false
			}
			src = st.history.String()
		}
		formatted, bag := nfmt.Format("<repl>", src)
		if bag != nil && bag.HasErrors() {
			fmt.Fprintln(out, bag.Render(map[string]string{"<repl>": src}))
			return false
		}
		fmt.Fprint(out, formatted)
		if !strings.HasSuffix(formatted, "\n") {
			fmt.Fprintln(out)
		}

	case ":ast":
		if arg == "" {
			fmt.Fprintln(out, "usage: :ast <expr>")
			return false
		}
		f, bag := parseSource(arg)
		if bag != nil && bag.HasErrors() {
			fmt.Fprintln(out, bag.Render(map[string]string{"<repl>": arg}))
			return false
		}
		fmt.Fprintln(out, ast.Print(*f))

	case ":t", ":type":
		if arg == "" {
			fmt.Fprintln(out, "usage: :t <expr>")
			return false
		}
		v, err := evalSnippet(arg, st)
		if err != nil {
			fmt.Fprintf(out, "error: %v\n", err)
			return false
		}
		fmt.Fprintf(out, "%s\n", describeType(v))

	case ":dim":
		if arg == "" {
			fmt.Fprintln(out, "usage: :dim <expr>")
			return false
		}
		v, err := evalSnippet(arg, st)
		if err != nil {
			fmt.Fprintf(out, "error: %v\n", err)
			return false
		}
		if q, ok := v.(value.QtyVal); ok {
			fmt.Fprintf(out, "%s\n", q.Dim.String())
		} else {
			fmt.Fprintln(out, "1")
		}

	case ":cert":
		sum := sha256.Sum256([]byte(st.history.String()))
		obs := st.allObligations()
		cert := eval.FinalizeAutoCert(hex.EncodeToString(sum[:]), obs)
		if arg != "" {
			if err := kernel.WriteJSON(arg, cert); err != nil {
				fmt.Fprintf(out, "error writing cert: %v\n", err)
			} else {
				fmt.Fprintf(out, "wrote %s (%s, %s, %d obligations)\n", arg, cert.Schema, cert.OverallStatus, len(cert.Obligations))
			}
			return false
		}
		fmt.Fprintf(out, "schema: %s\n", cert.Schema)
		fmt.Fprintf(out, "overall_status: %s (%d obligations)\n", cert.OverallStatus, len(cert.Obligations))
		for _, o := range cert.Obligations {
			fmt.Fprintf(out, "  [%s] %s (%s): %s\n", o.Status, o.ID, o.Rule, o.Goal)
		}

	default:
		fmt.Fprintf(out, "unknown command %q — try :help\n", verb)
	}
	return false
}

func (st *sessionState) allObligations() []kernel.Obligation {
	if st.engine == "vm" && len(st.vmObs) > 0 {
		return st.vmObs
	}
	return st.sess.Obligations()
}

func (st *sessionState) buildVMOpts(stdout func(string)) vm.Options {
	eopts := st.sess.Eval.Opts
	eopts.Stdout = stdout
	if st.vmOptsFn != nil {
		opts := st.vmOptsFn(eopts)
		opts.Stdout = stdout
		return opts
	}
	domainCall, domainNode, domainArith := eval.NewVMDomainBridge(eopts)
	return vm.Options{
		MaxSteps:         eopts.MaxSteps,
		MaxDepth:         eopts.MaxDepth,
		RuntimeContracts: eopts.RuntimeContracts,
		Stdout:           stdout,
		DomainCall:       domainCall,
		DomainNode:       domainNode,
		DomainArith:      domainArith,
	}
}

func parseSource(src string) (*ast.File, *diag.Bag) {
	dir, err := os.MkdirTemp("", "noether-repl-*")
	if err != nil {
		b := &diag.Bag{}
		b.Error("E_PARSE_SYNTAX", diag.Span{File: "<repl>", Line: 1, Col: 1}, err.Error())
		return nil, b
	}
	defer os.RemoveAll(dir)
	p := filepath.Join(dir, "repl.noe")
	if err := os.WriteFile(p, []byte(src), 0o600); err != nil {
		b := &diag.Bag{}
		b.Error("E_PARSE_SYNTAX", diag.Span{File: "<repl>", Line: 1, Col: 1}, err.Error())
		return nil, b
	}
	g, bag := loader.Load(p)
	if bag != nil && bag.HasErrors() {
		for i := range bag.Items {
			bag.Items[i].Span.File = "<repl>"
		}
		return nil, bag
	}
	mod := g.Modules[g.Entry]
	if mod == nil || mod.File == nil {
		return &ast.File{Path: "<repl>"}, nil
	}
	return mod.File, nil
}

func syncTreeSession(st *sessionState) error {
	if st.treeSyncedLen >= st.history.Len() {
		return nil
	}
	src := st.history.String()
	cf, bag := parseSource(src)
	if bag != nil && bag.HasErrors() {
		return fmt.Errorf("%s", bag.Render(map[string]string{"<repl>": src}))
	}
	opts := st.sess.Eval.Opts
	origStdout := st.sess.Eval.Stdout
	fresh := eval.NewSession(opts)
	// Silence stdout while replaying history so prior prints are not duplicated.
	fresh.Eval.Stdout = func(string) {}
	if _, err := fresh.ExecFile(cf); err != nil {
		return err
	}
	fresh.Eval.Stdout = origStdout
	st.sess = fresh
	st.treeSyncedLen = st.history.Len()
	return nil
}

func execREPLLine(input string, st *sessionState) {
	if st.engine == "vm" {
		execREPLLineVM(input, st)
		return
	}
	if st.treeSyncedLen < st.history.Len() {
		if err := syncTreeSession(st); err != nil {
			fmt.Fprintf(st.out, "error: %v\n", formatErr(err, st.history.String()))
			return
		}
	}
	f, bag := parseSource(input)
	if bag != nil && bag.HasErrors() {
		fmt.Fprintln(st.out, bag.Render(map[string]string{"<repl>": input}))
		return
	}
	// Run static typecheck on standalone input when no prior bindings exist
	if st.history.Len() == 0 {
		g := &loader.Graph{
			Entry:   "<repl>",
			Order:   []string{"<repl>"},
			Modules: map[string]*loader.Module{"<repl>": {Path: "<repl>", File: f, Source: input}},
			Sources: map[string]string{"<repl>": input},
		}
		_, tbag := types.CheckProgram(g, types.Options{RuntimeContracts: st.sess.Eval.Opts.RuntimeContracts})
		if tbag != nil && tbag.HasErrors() {
			fmt.Fprintln(st.out, tbag.Render(g.Sources))
			return
		}
	}
	v, err := st.sess.ExecFile(f)
	if err != nil {
		fmt.Fprintf(st.out, "error: %v\n", formatErr(err, input))
		return
	}
	st.history.WriteString(input)
	st.treeSyncedLen = st.history.Len()
	if v != nil && v.Kind() != value.KindUnit {
		fmt.Fprintln(st.out, value.FormatRepr(v))
	}
}

func execREPLLineVM(input string, st *sessionState) {
	f, bag := parseSource(input)
	if bag != nil && bag.HasErrors() {
		fmt.Fprintln(st.out, bag.Render(map[string]string{"<repl>": input}))
		return
	}
	combinedSrc := st.history.String() + input
	var cf *ast.File
	if st.history.Len() == 0 {
		cf = f
	} else {
		var cbag *diag.Bag
		cf, cbag = parseSource(combinedSrc)
		if cbag != nil && cbag.HasErrors() {
			fmt.Fprintln(st.out, cbag.Render(map[string]string{"<repl>": combinedSrc}))
			return
		}
	}
	g := &loader.Graph{
		Entry:   "<repl>",
		Order:   []string{"<repl>"},
		Modules: map[string]*loader.Module{"<repl>": {Path: "<repl>", File: cf, Source: combinedSrc}},
		Sources: map[string]string{"<repl>": combinedSrc},
	}
	prog, tbag := types.CheckProgram(g, types.Options{RuntimeContracts: st.sess.Eval.Opts.RuntimeContracts})
	if tbag != nil && tbag.HasErrors() {
		fmt.Fprintln(st.out, tbag.Render(g.Sources))
		return
	}
	// Run full combined program on VM (preserving bindings across lines).
	vmOpts := st.buildVMOpts(func(s string) {
		fmt.Fprint(st.out, s)
	})
	res, err := vm.Run(prog, vmOpts)
	if err != nil {
		fmt.Fprintf(st.out, "error: %v\n", formatErr(err, combinedSrc))
		return
	}
	// Keep history updated; tree session is lazily synced on :engine tree switch.
	st.history.WriteString(input)
	if res != nil && len(res.Obligations) > 0 {
		st.vmObs = res.Obligations
	}
	if res != nil && res.Value != nil && res.Value.Kind() != value.KindUnit {
		fmt.Fprintln(st.out, value.FormatRepr(res.Value))
	}
}

func evalSnippet(src string, st *sessionState) (value.Value, error) {
	if st.engine == "vm" {
		combinedSrc := st.history.String() + src
		cf, bag := parseSource(combinedSrc)
		if bag != nil && bag.HasErrors() {
			return nil, fmt.Errorf("%s", bag.Render(map[string]string{"<repl>": combinedSrc}))
		}
		g := &loader.Graph{
			Entry:   "<repl>",
			Order:   []string{"<repl>"},
			Modules: map[string]*loader.Module{"<repl>": {Path: "<repl>", File: cf, Source: combinedSrc}},
			Sources: map[string]string{"<repl>": combinedSrc},
		}
		prog, tbag := types.CheckProgram(g, types.Options{RuntimeContracts: st.sess.Eval.Opts.RuntimeContracts})
		if tbag != nil && tbag.HasErrors() {
			return nil, fmt.Errorf("%s", tbag.Render(g.Sources))
		}
		res, err := vm.Run(prog, st.buildVMOpts(func(string) {}))
		if err != nil {
			return nil, err
		}
		if res == nil {
			return value.Unit(), nil
		}
		return res.Value, nil
	}
	if st.treeSyncedLen < st.history.Len() {
		if err := syncTreeSession(st); err != nil {
			return nil, err
		}
	}
	f, bag := parseSource(src)
	if bag != nil && bag.HasErrors() {
		return nil, fmt.Errorf("%s", bag.Render(map[string]string{"<repl>": src}))
	}
	return st.sess.ExecFile(f)
}

func describeType(v value.Value) string {
	if v == nil {
		return "Unit"
	}
	switch x := v.(type) {
	case value.QtyVal:
		if x.Mag != nil {
			return fmt.Sprintf("Qty[%s, %s]", x.Mag.Kind(), x.Dim.String())
		}
		return fmt.Sprintf("Qty[%s]", x.Dim.String())
	case value.StatusVal:
		return "ProofStatus"
	case *value.RecordVal:
		if x.TypeName != "" {
			return x.TypeName
		}
		return "Record"
	case *value.ADTVal:
		if x.TypeName != "" {
			return x.TypeName
		}
		return x.Variant
	default:
		return v.Kind().String()
	}
}

func formatErr(err error, src string) string {
	if re, ok := err.(*diag.RuntimeError); ok {
		b := &diag.Bag{}
		b.Add(re.Diag)
		return strings.TrimRight(b.Render(map[string]string{"<repl>": src}), "\n")
	}
	return err.Error()
}

// delimiterDepth counts unclosed (, [, { ignoring strings and line comments.
func delimiterDepth(s string) int {
	depth := 0
	inStr := false
	escaped := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if inStr {
			if escaped {
				escaped = false
			} else if c == '\\' {
				escaped = true
			} else if c == '"' {
				inStr = false
			}
			continue
		}
		if c == '/' && i+1 < len(s) && s[i+1] == '/' {
			for i < len(s) && s[i] != '\n' {
				i++
			}
			continue
		}
		switch c {
		case '"':
			inStr = true
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		}
	}
	return depth
}
