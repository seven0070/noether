package main

import (
	"flag"
	"fmt"
	"os"
	"strings"
	"time"

	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/ledger"
)

func recordMove(move, target, srcSHA, engine string, status kernel.Status, exitCode int, start time.Time, obligations int, certDigest, errCode, hint string) {
	_ = ledger.Record(ledger.Entry{
		Move:         move,
		Target:       target,
		SourceSHA256: srcSHA,
		Engine:       engine,
		Status:       status,
		ExitCode:     exitCode,
		ElapsedMs:    float64(time.Since(start).Microseconds()) / 1000.0,
		Obligations:  obligations,
		CertDigest:   certDigest,
		ErrorCode:    errCode,
		Hint:         hint,
	})
}

func firstDiagInfo(bag *diag.Bag) (string, string) {
	if bag == nil {
		return "", ""
	}
	for _, d := range bag.Items {
		if d.Severity == "error" || d.Severity == "" {
			return d.Code, d.Message
		}
	}
	if len(bag.Items) > 0 {
		return bag.Items[0].Code, bag.Items[0].Message
	}
	return "", ""
}

func errCodeAndHint(err error) (string, string) {
	if err == nil {
		return "", ""
	}
	if re, ok := err.(*diag.RuntimeError); ok {
		return re.Diag.Code, re.Diag.Message
	}
	msg := err.Error()
	if idx := strings.Index(msg, "error["); idx >= 0 {
		rest := msg[idx+len("error["):]
		if end := strings.Index(rest, "]"); end > 0 {
			return rest[:end], msg
		}
	}
	return "E_RUNTIME", msg
}

func weakestStatus(obs []kernel.Obligation) kernel.Status {
	if len(obs) == 0 {
		return kernel.StatusChecked
	}
	st := obs[0].Status
	for _, o := range obs[1:] {
		st = st.Combine(o.Status)
	}
	return st
}

func cmdLedger(args []string) int {
	fs := flag.NewFlagSet("ledger", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	asJSON := fs.Bool("json", false, "output structured JSON")
	limit := fs.Int("limit", 10, "max entries for recent view")
	ledgerPath := fs.String("path", "", "override ledger file path")

	var pos []string
	var flagArgs []string
	for i := 0; i < len(args); i++ {
		a := args[i]
		if strings.HasPrefix(a, "-") {
			flagArgs = append(flagArgs, a)
			if (a == "--limit" || a == "-limit" || a == "--path" || a == "-path") && i+1 < len(args) {
				i++
				flagArgs = append(flagArgs, args[i])
			}
		} else {
			pos = append(pos, a)
		}
	}
	if err := fs.Parse(flagArgs); err != nil {
		fmt.Fprintln(os.Stderr, "usage: noether ledger [summary|recent|recall <file.noe>] [--json] [--limit=N] [--path=file]")
		return 2
	}

	lp := *ledgerPath
	if lp == "" {
		lp = ledger.Path()
	}
	if lp == "" {
		lp = ledger.DefaultFilename
	}

	sub := "summary"
	if len(pos) > 0 {
		sub = pos[0]
	}

	switch sub {
	case "summary":
		sum, err := ledger.Summarize(lp, *limit)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading ledger: %v\n", err)
			return 1
		}
		if *asJSON {
			writeJSON(sum)
		} else {
			fmt.Print(ledger.FormatSummary(sum))
		}
		return 0

	case "recent":
		all, err := ledger.ReadAll(lp)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading ledger: %v\n", err)
			return 1
		}
		n := *limit
		if n <= 0 {
			n = 10
		}
		start := len(all) - n
		if start < 0 {
			start = 0
		}
		slice := all[start:]
		if *asJSON {
			writeJSON(slice)
			return 0
		}
		if len(slice) == 0 {
			fmt.Printf("No moves recorded yet in %s.\n", lp)
			return 0
		}
		for _, e := range slice {
			fmt.Printf("[%s] %-11s %-9s exit=%d %.1fms %s", e.TimestampUTC, e.Move, e.Status, e.ExitCode, e.ElapsedMs, e.Target)
			if e.ErrorCode != "" {
				fmt.Printf(" (%s)", e.ErrorCode)
			}
			fmt.Println()
		}
		return 0

	case "recall":
		if len(pos) < 2 {
			fmt.Fprintln(os.Stderr, "usage: noether ledger recall <file.noe> [--json]")
			return 2
		}
		target := pos[1]
		sha := ledger.FileSHA256(target)
		matches, err := ledger.Recall(lp, target, sha)
		if err != nil {
			fmt.Fprintf(os.Stderr, "error reading ledger: %v\n", err)
			return 1
		}
		if *asJSON {
			writeJSON(map[string]any{
				"target":        target,
				"source_sha256": sha,
				"matches":       matches,
			})
			return 0
		}
		if len(matches) == 0 {
			fmt.Printf("No learned moves found for %s.\n", target)
			return 0
		}
		fmt.Printf("Learned history for %s (%d moves):\n", target, len(matches))
		for _, e := range matches {
			fmt.Printf("  [%s] %-11s %-9s exit=%d %.1fms", e.TimestampUTC, e.Move, e.Status, e.ExitCode, e.ElapsedMs)
			if e.CertDigest != "" {
				d := e.CertDigest
				if len(d) > 12 {
					d = d[:12]
				}
				fmt.Printf(" digest=%s", d)
			}
			if e.Hint != "" {
				fmt.Printf(" hint=%q", e.Hint)
			}
			fmt.Println()
		}
		return 0

	default:
		fmt.Fprintf(os.Stderr, "unknown ledger subcommand %q (expected summary, recent, or recall)\n", sub)
		return 2
	}
}
