//go:build js && wasm

// Package main compiles Noether's frozen TCB verifiers (internal/kernel, internal/drat),
// Noether-Core translator (internal/corelang), and SHA-256 ledger verifier (internal/vade)
// to WebAssembly for execution inside V8 / Cloudflare workerd or any modern browser.
//
// Zero external Go dependencies. Zero modifications to the frozen TCB.
package main

import (
	"bytes"
	"encoding/json"
	"strings"
	"syscall/js"

	"noether/internal/corelang"
	"noether/internal/drat"
	"noether/internal/kernel"
	"noether/internal/vade"
)

func toJSON(v any) string {
	b, err := json.Marshal(v)
	if err != nil {
		return `{"valid":false,"ok":false,"error":"json marshal failed"}`
	}
	return string(b)
}

func jsVerifyCert(_ js.Value, args []js.Value) any {
	if len(args) < 1 {
		return toJSON(map[string]any{"valid": false, "error": "missing certJSON argument"})
	}
	var cert kernel.Cert
	if err := json.Unmarshal([]byte(args[0].String()), &cert); err != nil {
		return toJSON(map[string]any{"valid": false, "error": "invalid cert JSON: " + err.Error()})
	}
	if err := kernel.Verify(&cert); err != nil {
		return toJSON(map[string]any{"valid": false, "error": err.Error()})
	}
	status := string(cert.OverallStatus)
	if status == "" {
		status = "PROVED"
		for _, ob := range cert.Obligations {
			if ob.Status != kernel.StatusProved {
				status = string(ob.Status)
				break
			}
		}
	}
	return toJSON(map[string]any{
		"valid":       true,
		"schema":      cert.Schema,
		"status":      status,
		"obligations": len(cert.Obligations),
		"digest":      cert.KernelDigestSHA256,
	})
}

func jsVerifyDRAT(_ js.Value, args []js.Value) any {
	if len(args) < 2 {
		return toJSON(map[string]any{"valid": false, "error": "expected (cnfText, dratText)"})
	}
	cnfText := args[0].String()
	dratText := args[1].String()
	numVars, clauses, err := drat.ParseDIMACS(strings.NewReader(cnfText), drat.Options{})
	if err != nil {
		return toJSON(map[string]any{"valid": false, "error": "parse DIMACS: " + err.Error()})
	}
	steps, err := drat.ParseDRAT(bytes.NewBufferString(dratText), numVars, drat.Options{})
	if err != nil {
		return toJSON(map[string]any{"valid": false, "error": "parse DRAT: " + err.Error()})
	}
	res, err := drat.Verify(numVars, clauses, steps, drat.Options{})
	if err != nil || !res.Valid {
		msg := "DRAT proof invalid"
		if err != nil {
			msg = err.Error()
		}
		return toJSON(map[string]any{"valid": false, "error": msg})
	}
	return toJSON(map[string]any{
		"valid":      true,
		"num_vars":   numVars,
		"clauses":    len(clauses),
		"steps":      len(steps),
		"rup_steps":  res.RUPSteps,
		"rat_steps":  res.RATSteps,
		"del_steps":  res.DelSteps,
		"prop_steps": res.PropSteps,
	})
}

func jsTranslate(_ js.Value, args []js.Value) any {
	if len(args) < 2 {
		return toJSON(map[string]any{"ok": false, "error": "expected (ncoreText, target)"})
	}
	prog, err := corelang.Parse(args[0].String())
	if err != nil {
		return toJSON(map[string]any{"ok": false, "error": err.Error()})
	}
	out, err := corelang.TranslateProgram(prog, args[1].String())
	if err != nil {
		return toJSON(map[string]any{"ok": false, "error": err.Error()})
	}
	return toJSON(map[string]any{"ok": true, "target": args[1].String(), "output": out})
}

func jsAuditLedger(_ js.Value, args []js.Value) any {
	if len(args) < 1 {
		return toJSON(map[string]any{"valid": false, "error": "missing jsonlText argument"})
	}
	var entries []vade.LedgerEntry
	for _, raw := range strings.Split(args[0].String(), "\n") {
		line := strings.TrimSpace(raw)
		if line == "" {
			continue
		}
		var e vade.LedgerEntry
		if err := json.Unmarshal([]byte(line), &e); err != nil {
			return toJSON(map[string]any{"valid": false, "entries": len(entries), "error": "invalid JSONL: " + err.Error()})
		}
		entries = append(entries, e)
	}
	if err := vade.VerifyHashChain(entries); err != nil {
		return toJSON(map[string]any{"valid": false, "entries": len(entries), "error": err.Error()})
	}
	head := ""
	if len(entries) > 0 {
		head = entries[len(entries)-1].EntryHash
	}
	return toJSON(map[string]any{"valid": true, "entries": len(entries), "head_hash": head})
}

func main() {
	g := js.Global()
	g.Set("noetherVerifyCert", js.FuncOf(jsVerifyCert))
	g.Set("noetherVerifyDRAT", js.FuncOf(jsVerifyDRAT))
	g.Set("noetherTranslate", js.FuncOf(jsTranslate))
	g.Set("noetherAuditLedger", js.FuncOf(jsAuditLedger))
	g.Set("__noetherWasmReady", true)
	select {}
}
