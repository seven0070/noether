package main

import (
	"flag"
	"fmt"
	"os"
	"strings"

	nfmt "noether/internal/fmt"
)

func cmdFmt(args []string) int {
	fs := flag.NewFlagSet("fmt", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	check := fs.Bool("check", false, "exit 1 if any file is not canonically formatted (prints unified diff)")
	write := fs.Bool("write", false, "write formatted output back to files in place")
	paths, err := parseFlagsAndMultiPositional(fs, args)
	if err != nil || len(paths) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether fmt [--check|--write] <paths...>")
		return 2
	}
	if *check && *write {
		fmt.Fprintln(os.Stderr, "error: --check and --write are mutually exclusive")
		return 2
	}

	files, _, ferr := collectNoeFiles(paths)
	if ferr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", ferr)
		return 2
	}
	if len(files) == 0 {
		fmt.Fprintln(os.Stderr, "error: no .noe files found")
		return 2
	}

	needsFmt := false
	hasErr := false
	for _, f := range files {
		raw, rerr := os.ReadFile(f)
		if rerr != nil {
			fmt.Fprintf(os.Stderr, "error reading %q: %v\n", f, rerr)
			hasErr = true
			continue
		}
		orig := string(raw)
		formatted, bag := nfmt.Format(f, orig)
		if bag != nil && bag.HasErrors() {
			fmt.Fprintln(os.Stderr, bag.Render(map[string]string{f: orig}))
			hasErr = true
			continue
		}

		switch {
		case *check:
			if formatted != orig {
				needsFmt = true
				fmt.Print(unifiedDiff(f, orig, formatted))
			}
		case *write:
			if formatted != orig {
				info, serr := os.Stat(f)
				perm := os.FileMode(0o644)
				if serr == nil {
					perm = info.Mode().Perm()
				}
				if werr := os.WriteFile(f, []byte(formatted), perm); werr != nil {
					fmt.Fprintf(os.Stderr, "error writing %q: %v\n", f, werr)
					hasErr = true
				}
			}
		default:
			fmt.Print(formatted)
		}
	}

	if hasErr {
		return 2
	}
	if *check && needsFmt {
		return 1
	}
	return 0
}

// unifiedDiff emits a concise unified-style diff summary for a single file.
func unifiedDiff(path, a, b string) string {
	aLines := splitDiffLines(a)
	bLines := splitDiffLines(b)

	// Find common prefix and suffix to keep diffs small and readable.
	prefix := 0
	for prefix < len(aLines) && prefix < len(bLines) && aLines[prefix] == bLines[prefix] {
		prefix++
	}
	aEnd := len(aLines)
	bEnd := len(bLines)
	for aEnd > prefix && bEnd > prefix && aLines[aEnd-1] == bLines[bEnd-1] {
		aEnd--
		bEnd--
	}

	const ctx = 3
	ctxStart := max(0, prefix-ctx)
	aCtxEnd := min(len(aLines), aEnd+ctx)
	bCtxEnd := min(len(bLines), bEnd+ctx)

	var sb strings.Builder
	fmt.Fprintf(&sb, "--- %s\n", path)
	fmt.Fprintf(&sb, "+++ %s (formatted)\n", path)
	fmt.Fprintf(&sb, "@@ -%d,%d +%d,%d @@\n", ctxStart+1, aCtxEnd-ctxStart, ctxStart+1, bCtxEnd-ctxStart)

	for i := ctxStart; i < prefix; i++ {
		sb.WriteByte(' ')
		sb.WriteString(aLines[i])
		sb.WriteByte('\n')
	}
	for i := prefix; i < aEnd; i++ {
		sb.WriteByte('-')
		sb.WriteString(aLines[i])
		sb.WriteByte('\n')
	}
	for i := prefix; i < bEnd; i++ {
		sb.WriteByte('+')
		sb.WriteString(bLines[i])
		sb.WriteByte('\n')
	}
	for i := aEnd; i < aCtxEnd; i++ {
		sb.WriteByte(' ')
		sb.WriteString(aLines[i])
		sb.WriteByte('\n')
	}
	return sb.String()
}

func splitDiffLines(s string) []string {
	if s == "" {
		return nil
	}
	s = strings.TrimSuffix(s, "\n")
	return strings.Split(s, "\n")
}
