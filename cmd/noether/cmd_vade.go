package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"

	"noether/internal/vade"
)

func cmdVADE(args []string) int {
	if len(args) == 0 {
		vadeUsage()
		return 2
	}
	sub := args[0]
	rest := args[1:]
	switch sub {
	case "run":
		return cmdVADERun(rest)
	case "lift":
		return cmdVADELift(rest)
	case "audit":
		return cmdVADEAudit(rest)
	case "status":
		return cmdVADEStatus(rest)
	case "help", "-h", "--help":
		vadeUsage()
		return 0
	default:
		fmt.Fprintf(os.Stderr, "unknown vade subcommand %q\n", sub)
		vadeUsage()
		return 2
	}
}

func vadeUsage() {
	fmt.Fprintln(os.Stderr, "usage: noether vade <run|lift|audit|status> [flags]")
	fmt.Fprintln(os.Stderr, "subcommands:")
	fmt.Fprintln(os.Stderr, "  run    --campaign=<spec.json> --out=<dir> [--json]")
	fmt.Fprintln(os.Stderr, "  lift   --name=<id> --a=1 --b=1 --colors=3 [--distinct=true|false] --slope=M --intercept=B --min-shift=C0 --out=<dir> [--backend=auto] [--lean-check] [--json]")
	fmt.Fprintln(os.Stderr, "  audit  --ledger=<path/ledger.jsonl> [--check-drat=true] [--cross-check=false] [--check-lean=false] [--json]")
	fmt.Fprintln(os.Stderr, "  status --ledger=<path/ledger.jsonl> [--json]")
}

func cmdVADERun(args []string) int {
	fs := flag.NewFlagSet("vade run", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	campaignPath := fs.String("campaign", "", "path to campaign JSON specification")
	outDir := fs.String("out", "", "output directory for ledger, memory, and verified artifacts")
	asJSON := fs.Bool("json", false, "output structured JSON summary")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *campaignPath == "" || *outDir == "" {
		fmt.Fprintln(os.Stderr, "error: --campaign and --out are required")
		vadeUsage()
		return 2
	}
	data, err := os.ReadFile(*campaignPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error reading campaign %q: %v\n", *campaignPath, err)
		return 1
	}
	var spec vade.CampaignSpec
	if err := json.Unmarshal(data, &spec); err != nil {
		fmt.Fprintf(os.Stderr, "error parsing campaign %q: %v\n", *campaignPath, err)
		return 1
	}
	logOut := os.Stdout
	if *asJSON {
		logOut = os.Stderr
	}
	summary, err := vade.RunCampaign(context.Background(), spec, *outDir, logOut)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade run failed: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(summary, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("DONE: campaign=%s exact=%d bounded=%d refuted=%d mined=%d infinite_theorems=%d algebra=%d (%dms)\n",
			summary.CampaignName, summary.ExactFound, summary.BoundedFound, summary.ConjecturesRefuted,
			len(summary.ConjecturesMined), len(summary.InfiniteTheorems), summary.AlgebraChecked, summary.ElapsedMs)
	}
	return 0
}

func cmdVADELift(args []string) int {
	fs := flag.NewFlagSet("vade lift", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	name := fs.String("name", "vade_family", "family identifier")
	a := fs.Int("a", 1, "coefficient a in a*x + b*y + k*c = z")
	b := fs.Int("b", 1, "coefficient b in a*x + b*y + k*c = z")
	shiftStep := fs.Int("shift-step", 1, "multiplier k in a*x + b*y + k*c = z")
	colors := fs.Int("colors", 3, "number of colors")
	distinct := fs.Bool("distinct", true, "require pairwise-distinct variables")
	slope := fs.Int("slope", 13, "M in M*c + B")
	intercept := fs.Int("intercept", 22, "B in M*c + B")
	minShift := fs.Int("min-shift", 1, "minimum shift c0 for ∀ c >= c0")
	litNote := fs.String("literature-note", "", "honest literature attribution note")
	outDir := fs.String("out", "", "output directory for generated .lean and core certificates")
	backend := fs.String("backend", "auto", "external SAT backend (auto|kissat|cadical)")
	useLRAT := fs.Bool("use-lrat", false, "force CPS LRAT-to-Lean4 compiler even for small cores")
	leanCheck := fs.Bool("lean-check", true, "verify generated theorem in Lean 4 pure kernel")
	timeoutSec := fs.Int("timeout", 60, "SAT timeout in seconds")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *outDir == "" {
		fmt.Fprintln(os.Stderr, "error: --out is required")
		return 2
	}
	res, err := vade.LiftToLean4(context.Background(), vade.LiftSpec{
		Family: vade.FamilySpec{
			Name:           *name,
			Colors:         *colors,
			A:              *a,
			B:              *b,
			D:              1,
			ShiftStep:      *shiftStep,
			Distinct:       *distinct,
			LiteratureNote: *litNote,
		},
		Slope:       *slope,
		Intercept:   *intercept,
		MinShift:    *minShift,
		TheoremName: *name,
		Namespace:   "NoetherVADE",
		OutDir:      *outDir,
		Backend:     *backend,
		UseLRAT:     *useLRAT,
		LeanCheck:   *leanCheck,
		TimeoutSec:  *timeoutSec,
	})
	if *asJSON {
		out, _ := json.MarshalIndent(res, "", "  ")
		fmt.Println(string(out))
	} else if err == nil {
		if res.ProofEngine == "cps_lrat" {
			fmt.Printf("LIFTED: ∀ c >= %d, R = %s | engine=cps_lrat | core=%d pts / %d triples | lrat_lemmas=%d | lean=%v | %s\n",
				res.MinShift, res.Formula, res.CorePoints, res.CoreTriples, res.LRATLemmas, res.LeanVerified, res.LeanPath)
		} else {
			fmt.Printf("LIFTED: ∀ c >= %d, R = %s | engine=%s | core=%d pts / %d triples | leaves=%d splits=%d subs=%d | lean=%v | %s\n",
				res.MinShift, res.Formula, res.ProofEngine, res.CorePoints, res.CoreTriples, res.ProofLeaves, res.ProofSplits, res.SubTheorems, res.LeanVerified, res.LeanPath)
		}
		if res.LeanAxioms != "" {
			fmt.Println(res.LeanAxioms)
		}
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade lift failed: %v\n", err)
		return 1
	}
	return 0
}

func cmdVADEAudit(args []string) int {
	fs := flag.NewFlagSet("vade audit", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	ledgerPath := fs.String("ledger", "", "path to ledger.jsonl")
	checkDRAT := fs.Bool("check-drat", true, "re-verify every stored DRAT proof with internal/drat")
	crossCheck := fs.Bool("cross-check", false, "also cross-check DRAT proofs with drat-trim")
	checkLean := fs.Bool("check-lean", false, "re-verify stored Lean 4 proofs in pure kernel")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *ledgerPath == "" {
		fmt.Fprintln(os.Stderr, "error: --ledger is required")
		return 2
	}
	rep, err := vade.AuditLedger(*ledgerPath, vade.AuditOptions{
		BaseDir:    filepath.Dir(*ledgerPath),
		CheckDRAT:  *checkDRAT,
		CrossCheck: *crossCheck,
		CheckLean:  *checkLean,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade audit error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		status := "VALID"
		if !rep.Valid {
			status = "INVALID"
		}
		fmt.Printf("%s ledger %s (entries=%d hash_chain=%v artifacts=%d drat=%d certs=%d lean=%d errors=%d)\n",
			status, rep.LedgerPath, rep.EntriesChecked, rep.HashChainOK, rep.ArtifactsChecked, rep.DRATChecked, rep.CertsChecked, rep.LeanChecked, len(rep.Errors))
		for _, e := range rep.Errors {
			fmt.Fprintf(os.Stderr, "  - %s\n", e)
		}
	}
	if !rep.Valid {
		return 1
	}
	return 0
}

func cmdVADEStatus(args []string) int {
	fs := flag.NewFlagSet("vade status", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	ledgerPath := fs.String("ledger", "", "path to ledger.jsonl")
	asJSON := fs.Bool("json", false, "output structured JSON")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *ledgerPath == "" {
		fmt.Fprintln(os.Stderr, "error: --ledger is required")
		return 2
	}
	entries, err := vade.LoadLedger(*ledgerPath)
	if err != nil {
		fmt.Fprintf(os.Stderr, "vade status error: %v\n", err)
		return 1
	}
	if *asJSON {
		b, _ := json.MarshalIndent(entries, "", "  ")
		fmt.Println(string(b))
		return 0
	}
	fmt.Printf("VADE Ledger: %s (%d entries)\n", *ledgerPath, len(entries))
	for _, e := range entries {
		switch e.Kind {
		case "exact_value":
			fmt.Printf("  #%02d [%-8s] %-24s shift=%-3d exact=%-4d (solver=%s TCB=%v cross=%v)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Shift, e.ExactValue, e.Solver, e.VerifiedByTCB, e.CrossCheckOK)
		case "infinite_theorem":
			fmt.Printf("  #%02d [%-8s] %-24s INFINITE: ∀ c >= %d, R = %s (lean=%v)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.MinShift, e.Formula, e.LeanVerified)
		case "conjecture_refuted":
			fmt.Printf("  #%02d [%-8s] %-24s REFUTED %s (shift=%d actual=%d)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.Shift, e.ExactValue)
		case "algebra_cert":
			fmt.Printf("  #%02d [%-8s] %-24s ALGEBRA: %s (TCB=%v)\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Formula, e.VerifiedByTCB)
		default:
			fmt.Printf("  #%02d [%-8s] %-24s %s: %s\n",
				e.Seq, e.EpistemicStatus, e.Family, e.Kind, e.Detail)
		}
	}
	return 0
}
