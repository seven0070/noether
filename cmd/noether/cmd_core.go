package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"noether/internal/corelang"
	"noether/internal/narrate"
	"noether/internal/vade"
)

func cmdCore(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether core run [--out=<dir>] [--narrate] [--speak] [--persona=simple|referee|researcher] [--json] <file.ncore>")
		return 2
	}
	sub := args[0]
	if sub == "help" || sub == "-h" || sub == "--help" {
		fmt.Fprintln(os.Stderr, "usage: noether core run [--out=<dir>] [--narrate] [--speak] [--persona=simple|referee|researcher] [--json] <file.ncore>")
		return 0
	}
	if sub != "run" {
		fmt.Fprintf(os.Stderr, "unknown core subcommand %q (want 'run')\n", sub)
		return 2
	}
	fs := flag.NewFlagSet("core run", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	outDir := fs.String("out", "", "output workspace directory (overrides workspace directive)")
	narrateFlag := fs.Bool("narrate", false, "emit one-way spoken narration lines")
	speakFlag := fs.Bool("speak", false, "speak narration aloud via local OS TTS if available")
	personaRaw := fs.String("persona", "simple", "narration persona (simple|referee|researcher)")
	asJSON := fs.Bool("json", false, "output structured JSON")
	file, err := parseFlagsAndPositional(fs, args[1:])
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether core run [flags] <file.ncore>")
		return 2
	}
	persona, perr := narrate.ParsePersona(*personaRaw)
	if perr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", perr)
		return 2
	}
	prog, err := corelang.ParseFile(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "core parse error: %v\n", err)
		return 1
	}
	ws := *outDir
	if ws == "" {
		ws = prog.Workspace
	}
	if ws == "" {
		ws = "ncore_out"
	}

	logOut := os.Stdout
	if *asJSON {
		logOut = os.Stderr
	}
	name := strings.TrimSuffix(filepath.Base(file), filepath.Ext(file))
	result := map[string]any{
		"file":      file,
		"workspace": ws,
	}

	if len(prog.Discovers) > 0 || len(prog.Combinatorials) > 0 || len(prog.Claims) > 0 {
		sum, err := vade.RunCampaign(context.Background(), prog.ToCampaignSpec(name), ws, logOut)
		if err != nil {
			fmt.Fprintf(os.Stderr, "core campaign failed: %v\n", err)
			return 1
		}
		result["campaign"] = sum
		if *narrateFlag || *speakFlag {
			for _, co := range sum.CombinatorialOutcomes {
				ev := narrate.Render(persona, co.Kind, co.EpistemicStatus, co.Name, co.Detail, map[string]any{"exact_value": co.ExactValue, "solver": co.Solver})
				fmt.Fprintf(logOut, "[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
				if *speakFlag {
					narrate.SpeakLocal(ev.Spoken)
				}
			}
			for _, ao := range sum.AlgebraOutcomes {
				ev := narrate.Render(persona, "algebra_cert", ao.EpistemicStatus, ao.Name, ao.Detail, map[string]any{"goal": ao.Goal})
				fmt.Fprintf(logOut, "[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
				if *speakFlag {
					narrate.SpeakLocal(ev.Spoken)
				}
			}
			for _, th := range sum.InfiniteTheorems {
				if th.LeanVerified {
					ev := narrate.Render(persona, "infinite_theorem", "PROVED", th.Formula, "", map[string]any{
						"formula": th.Formula, "min_shift": th.MinShift, "engine": th.ProofEngine, "literature_status": "candidate-novel-unconfirmed",
					})
					fmt.Fprintf(logOut, "[SPEAK:%s] %s\n", ev.Persona, ev.Spoken)
					if *speakFlag {
						narrate.SpeakLocal(ev.Spoken)
					}
				}
			}
			if sum.EscalationPacketPath != "" {
				fmt.Fprintf(logOut, "[ESCALATION TIER 2] %s\n", sum.EscalationPacketPath)
			}
		}
	}

	var evolveResults []*vade.EvolveSummary
	for _, espec := range prog.ToEvolveSpecs() {
		esum, err := vade.RunEvolution(context.Background(), espec, ws, logOut)
		if err != nil {
			fmt.Fprintf(os.Stderr, "core evolve %s failed: %v\n", espec.Name, err)
			return 1
		}
		evolveResults = append(evolveResults, esum)
	}
	if len(evolveResults) > 0 {
		result["evolves"] = evolveResults
	}

	if *asJSON {
		b, _ := json.MarshalIndent(result, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Printf("CORE DONE: %s -> workspace=%s (ledger=%s)\n", file, ws, filepath.Join(ws, "ledger.jsonl"))
	}
	return 0
}

func cmdTranslate(args []string) int {
	fs := flag.NewFlagSet("translate", flag.ContinueOnError)
	fs.SetOutput(os.Stderr)
	target := fs.String("to", "english", "translation target: english, latex, lean4, json, or ncore")
	narrateFlag := fs.Bool("narrate", false, "also print one-way spoken summary")
	speakFlag := fs.Bool("speak", false, "speak translated output aloud via local OS TTS if available")
	personaRaw := fs.String("persona", "simple", "narration persona (simple|referee|researcher)")
	file, err := parseFlagsAndPositional(fs, args)
	if err != nil || file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether translate [--to=english|latex|lean4|json|ncore] [--narrate] [--speak] <file.ncore|ledger.jsonl>")
		return 2
	}
	if _, perr := narrate.ParsePersona(*personaRaw); perr != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", perr)
		return 2
	}

	var out string
	if strings.HasSuffix(strings.ToLower(file), ".jsonl") {
		out, err = corelang.TranslateLedger(file, *target)
	} else {
		var prog *corelang.Program
		prog, err = corelang.ParseFile(file)
		if err == nil {
			out, err = corelang.TranslateProgram(prog, *target)
		}
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "translate error: %v\n", err)
		return 1
	}
	fmt.Print(out)
	if *narrateFlag || *speakFlag {
		clean := narrate.HumanizeMath(out)
		if *narrateFlag {
			fmt.Fprintf(os.Stderr, "[SPEAK:%s] %s\n", *personaRaw, clean)
		}
		if *speakFlag {
			narrate.SpeakLocal(clean)
		}
	}
	return 0
}
