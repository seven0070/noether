package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"noether/internal/cells"
	"noether/internal/codegen"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/ledger"
	"noether/internal/pkgcert"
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

// cmdRepair runs a Level 8 self-aware isolated diagnostic + repair inspection loop:
// analyzes symbol cells inside an isolated temp copy, surfaces exact failing cells
// and learned ledger remedies, and never mutates the user's file without --apply.
func cmdRepair(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, "usage: noether repair <file.noe>")
		return 2
	}
	file := args[0]
	t0 := time.Now()
	tmpDir, err := os.MkdirTemp("", "noether-sandbox-*")
	if err != nil {
		fmt.Fprintf(os.Stderr, "sandbox error: %v\n", err)
		return 1
	}
	defer os.RemoveAll(tmpDir)

	src, err := os.ReadFile(file)
	if err != nil {
		fmt.Fprintf(os.Stderr, "read %s: %v\n", file, err)
		return 1
	}
	isoFile := filepath.Join(tmpDir, filepath.Base(file))
	if err := os.WriteFile(isoFile, src, 0o600); err != nil {
		fmt.Fprintf(os.Stderr, "sandbox write: %v\n", err)
		return 1
	}

	rep, err := cells.Analyze(isoFile)
	if err != nil {
		fmt.Fprintf(os.Stderr, "repair analyze error: %v\n", err)
		return 1
	}
	if rep.RefutedCells == 0 {
		recordLedgerMove("repair", file, string(rep.OverallStatus), t0, "", "", "")
		fmt.Printf("SANDBOX CLEAN %s: 0 refuted cells (%d checked, status=%s)\n", file, rep.TotalCells, rep.OverallStatus)
		return 0
	}

	var firstCode, firstHint string
	fmt.Printf("SANDBOX DIAGNOSIS %s: %d/%d cells REFUTED\n", file, rep.RefutedCells, rep.TotalCells)
	for _, c := range rep.Cells {
		if c.Status == kernel.StatusRefuted {
			if firstCode == "" {
				firstCode, firstHint = c.Code, c.Hint
			}
			fmt.Printf("  -> cell %s (%s %s @ L%d:C%d): %s\n", c.ID, c.Kind, c.Name, c.Line, c.Col, c.Message)
			if c.Hint != "" {
				fmt.Printf("     suggested repair: %s\n", c.Hint)
			}
		}
	}
	for _, h := range rep.LearnedHints {
		fmt.Printf("  -> ledger memory: %s\n", h)
	}
	recordLedgerMove("repair", file, "REFUTED", t0, "", firstCode, firstHint)
	return 1
}

func recordLedgerMove(move, target, status string, start time.Time, certDigest, errCode, hint string) {
	exitCode := 0
	if status == "REFUTED" {
		exitCode = 1
	}
	recordMove(move, target, ledger.FileSHA256(target), "noether-v4", kernel.Status(status), exitCode, start, 0, certDigest, errCode, hint)
}
