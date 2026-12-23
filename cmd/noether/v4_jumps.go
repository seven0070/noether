package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"noether/internal/cells"
	"noether/internal/codegen"
	"noether/internal/diag"
	"noether/internal/envelope"
	"noether/internal/kernel"
	"noether/internal/ledger"
	"noether/internal/pkgcert"
	"noether/internal/repair"
	"noether/internal/sandbox"
)

// cmdCells runs Level 7 deterministic atomic symbol-cell analysis on a .noe file.
func cmdCells(args []string) int {
	jsonMode := false
	file := ""
	for _, a := range args {
		if a == "--json" {
			jsonMode = true
		} else if !strings.HasPrefix(a, "-") && file == "" {
			file = a
		}
	}
	if file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether cells <file.noe> [--json]")
		return 2
	}
	t0 := time.Now()
	rep, err := cells.Analyze(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "cells error: %v\n", err)
		return 1
	}
	recordLedgerMove("cells", file, string(rep.OverallStatus), t0, "", "", "")
	if jsonMode {
		b, _ := json.MarshalIndent(rep, "", "  ")
		fmt.Println(string(b))
	} else {
		fmt.Print(cells.Format(rep))
	}
	if rep.OverallStatus == kernel.StatusRefuted {
		return 1
	}
	return 0
}

// cmdBuildGo runs Level 6 .noe -> Go transpilation and optional native/WASM compilation.
func cmdBuildGo(args []string) int {
	file := ""
	outGo := ""
	outBin := ""
	outWasm := ""
	for _, a := range args {
		switch {
		case strings.HasPrefix(a, "--out="):
			outGo = strings.TrimPrefix(a, "--out=")
		case strings.HasPrefix(a, "--bin="):
			outBin = strings.TrimPrefix(a, "--bin=")
		case strings.HasPrefix(a, "--wasm="):
			outWasm = strings.TrimPrefix(a, "--wasm=")
		case !strings.HasPrefix(a, "-") && file == "":
			file = a
		}
	}
	if file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether build-go <file.noe> [--out=out.go] [--bin=out] [--wasm=out.wasm]")
		return 2
	}
	t0 := time.Now()
	res, err := codegen.EmitGo(file)
	if err != nil {
		recordLedgerMove("build-go", file, "REFUTED", t0, "", "E_CODEGEN", err.Error())
		fmt.Fprintf(os.Stderr, "build-go error: %v\n", err)
		return 1
	}
	if outGo == "" {
		outGo = strings.TrimSuffix(file, ".noe") + ".gen.go"
	}
	if err := os.WriteFile(outGo, []byte(res.GoSource), 0o644); err != nil {
		fmt.Fprintf(os.Stderr, "write %s: %v\n", outGo, err)
		return 1
	}
	fmt.Printf("emitted Go source: %s (source=%s, codegen=%s)\n", outGo, res.SourceStatus, res.CodegenStatus)

	if outBin != "" {
		cmd := exec.Command("go", "build", "-o", outBin, outGo)
		cmd.Env = append(os.Environ(), "CGO_ENABLED=0")
		if out, err := cmd.CombinedOutput(); err != nil {
			fmt.Fprintf(os.Stderr, "native go build failed: %v\n%s", err, string(out))
			return 1
		}
		fmt.Printf("built native binary: %s\n", outBin)
	}
	if outWasm != "" {
		cmd := exec.Command("go", "build", "-o", outWasm, outGo)
		cmd.Env = append(os.Environ(), "GOOS=js", "GOARCH=wasm", "CGO_ENABLED=0")
		if out, err := cmd.CombinedOutput(); err != nil {
			fmt.Fprintf(os.Stderr, "wasm go build failed: %v\n%s", err, string(out))
			return 1
		}
		fmt.Printf("built WebAssembly module: %s\n", outWasm)
	}
	recordLedgerMove("build-go", file, string(res.CodegenStatus), t0, "", "", "")
	return 0
}

// cmdPack creates a Level 10 content-addressed Proof-Carrying Artifact (.noe.pkg.json).
func cmdPack(args []string) int {
	file := ""
	outPath := ""
	certPath := ""
	artifactPath := ""
	for _, a := range args {
		switch {
		case strings.HasPrefix(a, "--out="):
			outPath = strings.TrimPrefix(a, "--out=")
		case strings.HasPrefix(a, "--cert="):
			certPath = strings.TrimPrefix(a, "--cert=")
		case strings.HasPrefix(a, "--artifact="):
			artifactPath = strings.TrimPrefix(a, "--artifact=")
		case !strings.HasPrefix(a, "-") && file == "":
			file = a
		}
	}
	if file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether pack <file.noe> [--cert=cert.json] [--artifact=bin] [--out=pkg.json]")
		return 2
	}
	t0 := time.Now()
	src, err := os.ReadFile(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read %s: %v\n", file, err)
		return 1
	}

	var cert *kernel.Cert
	if certPath != "" {
		cb, err := os.ReadFile(certPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "read cert %s: %v\n", certPath, err)
			return 1
		}
		var c kernel.Cert
		if err := json.Unmarshal(cb, &c); err != nil {
			fmt.Fprintf(os.Stderr, "parse cert %s: %v\n", certPath, err)
			return 1
		}
		cert = &c
	} else {
		// If no pre-built cert is supplied, verify the file via cells and seal a Checked obligation.
		rep, err := cells.Analyze(file)
		if err != nil || rep.OverallStatus == kernel.StatusRefuted {
			fmt.Fprintf(os.Stderr, "pack refused: %s has refuted cells\n", file)
			return 1
		}
		sp := diag.Span{File: filepath.Base(file), Line: 1, Col: 1}
		ob, err := kernel.NewObligation("pack_check", sp, kernel.StatusChecked, kernel.RuleRuntimeCheck,
			fmt.Sprintf("cell_mesh_clean(%s)", filepath.Base(file)),
			kernel.RuntimeCheckEvidence{Contract: fmt.Sprintf("cells.Analyze(%d cells, 0 refuted)", rep.TotalCells), Passed: true})
		if err != nil {
			fmt.Fprintf(os.Stderr, "pack obligation error: %v\n", err)
			return 1
		}
		cert = kernel.FinalizeCert(ledger.FileSHA256(file), []kernel.Obligation{ob})
	}

	var artBytes []byte
	if artifactPath != "" {
		artBytes, err = os.ReadFile(artifactPath)
		if err != nil {
			fmt.Fprintf(os.Stderr, "read artifact %s: %v\n", artifactPath, err)
			return 1
		}
	}

	pkg, err := pkgcert.Build(filepath.Base(file), src, artBytes, cert)
	if err != nil {
		recordLedgerMove("pack", file, "REFUTED", t0, "", "E_PACK", err.Error())
		fmt.Fprintf(os.Stderr, "pack error: %v\n", err)
		return 1
	}
	if outPath == "" {
		outPath = file + ".pkg.json"
	}
	if err := pkgcert.WriteJSON(outPath, pkg); err != nil {
		fmt.Fprintf(os.Stderr, "write %s: %v\n", outPath, err)
		return 1
	}
	recordLedgerMove("pack", file, string(pkg.OverallStatus), t0, pkg.Cert.KernelDigestSHA256, "", "")
	fmt.Printf("packed proof-carrying artifact: %s (status=%s, source_sha256=%s, kernel_digest=%s)\n",
		outPath, pkg.OverallStatus, pkg.SourceSHA256[:12], pkg.Cert.KernelDigestSHA256[:12])
	return 0
}

// cmdVerifyPkg runs Level 10 offline zero-trust verification of a .noe.pkg.json artifact.
func cmdVerifyPkg(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether verify-pkg <pkg.json>")
		return 2
	}
	t0 := time.Now()
	pkg, err := pkgcert.ReadJSON(args[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "INVALID package %s: %v\n", args[0], err)
		return 1
	}
	if err := pkgcert.Verify(pkg); err != nil {
		recordLedgerMove("verify-pkg", args[0], "REFUTED", t0, "", "E_PKG_INVALID", err.Error())
		fmt.Fprintf(os.Stderr, "INVALID package %s: %v\n", args[0], err)
		return 1
	}
	recordLedgerMove("verify-pkg", args[0], string(pkg.OverallStatus), t0, pkg.Cert.KernelDigestSHA256, "", "")
	fmt.Printf("VALID package %s (status=%s, obligations=%d, source_sha256=%s)\n",
		args[0], pkg.OverallStatus, len(pkg.Cert.Obligations), pkg.SourceSHA256[:12])
	return 0
}

// cmdRepair runs a Level 8 self-aware isolated auto-patch + re-verify loop:
// diagnoses refuted symbol cells in a disposable sandbox, synthesizes candidate
// repairs, re-verifies each candidate, and only mutates the source with --apply.
//
//	noether repair <file.noe> [--apply] [--suggest] [--policy settings.json] [--json]
//
// --suggest adds ADVISORY improvement tweaks (larger dt, exact Rat, smaller interval), each measured
// inside the sealed sandbox; they are never applied, not even with --apply, and are CHECKED at most.
// Every execution runs under the strict sandbox policy (no unsandboxed fallback, no weaker nested
// sandbox); --policy can only tighten it, a weaker policy file is refused.
func cmdRepair(args []string) int {
	file := ""
	apply, suggest, asJSON := false, false, false
	policyPath := ""
	for i := 0; i < len(args); i++ {
		a := args[i]
		switch {
		case a == "--apply":
			apply = true
		case a == "--suggest":
			suggest = true
		case a == "--json":
			asJSON = true
		case a == "--policy" && i+1 < len(args):
			i++
			policyPath = args[i]
		case strings.HasPrefix(a, "--policy="):
			policyPath = strings.TrimPrefix(a, "--policy=")
		case !strings.HasPrefix(a, "-") && file == "":
			file = a
		}
	}
	if file == "" {
		fmt.Fprintln(os.Stderr, "usage: noether repair <file.noe> [--apply] [--suggest] [--policy settings.json] [--json]")
		return 2
	}
	opts := repair.Options{Suggest: suggest}
	if policyPath != "" {
		pol, perr := sandbox.LoadPolicy(policyPath)
		if perr != nil {
			// A weaker (or unreadable) policy is refused as a whole; nothing is executed.
			fmt.Fprintf(os.Stderr, "REPAIR REFUSED %s: %v\n", file, perr)
			return 3
		}
		opts.Policy = &pol
	}
	t0 := time.Now()
	res, err := repair.AttemptWith(file, opts)
	if err != nil {
		var se *repair.SealError
		if errors.As(err, &se) {
			// Fail closed: never run the candidate on the host. Nothing was executed.
			fmt.Fprintf(os.Stderr, "REPAIR CANNOT RUN SEALED %s: %v\n", file, err)
			return 3
		}
		fmt.Fprintf(os.Stderr, "repair error: %v\n", err)
		return 1
	}
	code := reportRepair(file, res, apply, t0, asJSON)
	if !asJSON {
		printSuggestions(res, apply)
	}
	return code
}

// printSuggestions prints the advisory suggestions (never applied).
func printSuggestions(res repair.Result, apply bool) {
	if len(res.Suggestions) == 0 {
		for _, r := range res.Refusals {
			if strings.HasPrefix(r, "suggest:") {
				fmt.Printf("  (no suggestions: %s)\n", strings.TrimPrefix(r, "suggest: "))
			}
		}
		return
	}
	fmt.Printf("SUGGESTIONS (advisory, %d, each evaluated in the sealed sandbox, CHECKED at most, never applied", len(res.Suggestions))
	if apply {
		fmt.Printf(" - not even by --apply")
	}
	fmt.Printf("):\n")
	for i, s := range res.Suggestions {
		fmt.Printf("  %d. [%s] %s (status=%s)\n", i+1, s.Class, s.Why, s.Status)
		fmt.Printf("     - L%d: %s\n     + L%d: %s\n", s.Line, s.OldLine, s.Line, s.NewLine)
		for _, m := range s.Metrics {
			src := "source"
			if m.Measured {
				src = "measured"
			}
			head := " "
			if m.Name == s.Primary {
				head = "*"
			}
			fmt.Printf("     %s %-20s before=%.6g after=%.6g (%s, better=%s) %s\n", head, m.Name, m.Before, m.After, src, m.Better, m.Note)
		}
		if s.Tradeoff != "" {
			fmt.Printf("     trade-off: %s\n", s.Tradeoff)
		}
	}
}

func reportRepair(file string, res repair.Result, apply bool, t0 time.Time, asJSON bool) int {
	if asJSON {
		b, _ := json.MarshalIndent(res, "", "  ")
		fmt.Println(string(b))
	}
	say := func(format string, a ...any) {
		if !asJSON {
			fmt.Printf(format, a...)
		}
	}
	switch res.Refusal {
	case "escape":
		recordLedgerMove("repair", file, "REFUTED", t0, "", repair.EscapeCode, strings.Join(res.Escape, "; "))
		say("SANDBOX REFUSED %s: ESCAPE ATTEMPT - UNREPAIRABLE (status=%s); nothing was executed\n", file, res.AfterStatus)
		for _, d := range res.Escape {
			say("  -> %s\n", d)
		}
		say("  repair never deletes or rewrites an escape attempt to make it pass\n")
		return 1
	case "not-source":
		recordLedgerMove("repair", file, "UNKNOWN", t0, "", "E_REPAIR_NOT_SOURCE", "certificate artifact")
		say("SANDBOX REFUSED %s: not Noether source - UNREPAIRABLE (status=%s)\n", file, res.AfterStatus)
		for _, r := range res.Refusals {
			say("  -> %s\n", r)
		}
		return 1
	}
	if res.BeforeRefuted == 0 {
		recordLedgerMove("repair", file, string(res.BeforeStatus), t0, "", "", "")
		say("SANDBOX CLEAN %s: 0 refuted cells (status=%s, sealed=%s)\n", file, res.BeforeStatus, res.SandboxMode)
		return 0
	}
	if !res.Repaired {
		recordLedgerMove("repair", file, "REFUTED", t0, "", "E_REPAIR_UNRESOLVED", strings.Join(res.Diagnostics, "; "))
		say("SANDBOX DIAGNOSIS %s: %d cells REFUTED (no auto-patch verified; sealed=%s)\n", file, res.BeforeRefuted, res.SandboxMode)
		for _, d := range res.Diagnostics {
			say("  -> %s\n", d)
		}
		for _, r := range res.Refusals {
			say("  x %s\n", r)
		}
		return 1
	}
	say("SANDBOX VERIFIED REPAIR %s (%s -> %s, 0 refuted cells, re-verified sealed in %s)\n", file, res.BeforeStatus, res.AfterStatus, res.SandboxMode)
	say("  strategy: %s\n", res.Strategy)
	say("  - L%d: %s\n", res.Line, res.OldLine)
	say("  + L%d: %s\n", res.Line, res.NewLine)
	if apply {
		// Only the verified repair is written; suggestions are advisory and never part of it.
		if err := os.WriteFile(file, []byte(res.PatchedSource), 0o644); err != nil {
			fmt.Fprintf(os.Stderr, "apply write error: %v\n", err)
			return 1
		}
		say("  applied verified patch to %s\n", file)
	} else {
		say("  (dry-run: original file untouched; pass --apply to write verified patch)\n")
	}
	recordLedgerMove("repair", file, string(res.AfterStatus), t0, "", "", res.Strategy)
	return 0
}

// cmdVerifyEnvelope independently verifies an untrusted Proof-Carrying Envelope
// (noether.envelope/v1) from external solvers, AI agents, or sandboxes against the TCB.
func cmdVerifyEnvelope(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether verify-envelope <envelope.json>")
		return 2
	}
	t0 := time.Now()
	env, err := envelope.ReadJSON(args[0])
	if err != nil {
		fmt.Fprintf(os.Stderr, "INVALID envelope %s: %v\n", args[0], err)
		return 1
	}
	v := envelope.Verify(env)
	recordLedgerMove("verify-envelope", args[0], string(v.VerifiedStatus), t0, v.DigestSHA256, "", v.Error)
	if !v.Valid {
		fmt.Fprintf(os.Stderr, "INVALID envelope %s (origin=%s, kind=%s, status=%s): %s\n",
			args[0], v.Origin, v.Kind, v.VerifiedStatus, v.Error)
		return 1
	}
	fmt.Printf("VALID envelope %s (origin=%s, kind=%s, verified_status=%s, digest=%s)\n",
		args[0], v.Origin, v.Kind, v.VerifiedStatus, v.DigestSHA256[:12])
	return 0
}

func recordLedgerMove(move, target, status string, start time.Time, certDigest, errCode, hint string) {
	exitCode := 0
	if status == "REFUTED" {
		exitCode = 1
	}
	recordMove(move, target, ledger.FileSHA256(target), "noether-v4", kernel.Status(status), exitCode, start, 0, certDigest, errCode, hint)
}
