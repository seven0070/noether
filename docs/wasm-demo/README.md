# Noether WebAssembly demo (Level 6)

`.noe` → Go → WebAssembly, produced by `internal/codegen`. Status of every artifact: **CHECKED** (never PROVED).

| file | what |
|------|------|
| `demo.noe` | rich demo (records, recursion, floats, strings, lists, loops, match, assert_eq) |
| `../../bootstrap/noether_selfcheck.noe` | bootstrap self-check (`fib(10)`); its theorems are kernel-verified, not compiled |
| `*.gen.go` | generated Go (checked in so staleness is detectable) |
| `*.wasm` | `GOOS=js GOARCH=wasm CGO_ENABLED=0 go build -trimpath` output |
| `manifest.json` | SHA-256 of source, Go, wasm + expected stdout |
| `wasm_exec.js` | copied from this Go toolchain's `lib/wasm` |
| `index.html` | loads the manifest, runs a chosen program, checks stdout and the wasm digest |

Run it: `cd docs/wasm-demo && python3 -m http.server` then open <http://localhost:8000/index.html>.

Regenerate (also verifies native + node-executed wasm output against the interpreter):

```
UPDATE_WASM_DEMO=1 CGO_ENABLED=0 go test ./internal/codegen -run TestWasmDemo
```

Plain `go test ./internal/codegen` fails if `*.gen.go`, `manifest.json`, or `wasm_exec.js` are stale.
