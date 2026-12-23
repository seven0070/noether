# Noether Testdata Manifest

Adversarial soundness (`fail/`) and positive smoke (`pass/`) fixtures aligned with `docs/ARCHITECTURE.md` (§§2, 3, 8) and `docs/BUILTINS.md` (§§1, 6).

## Negative Soundness Fixtures (`testdata/fail/`)

| Fixture | Command | Expected Exit | Expected Diagnostic / Status | Notes |
|---|---|---:|---|---|
| `fail/01_unit_mismatch_kepler.noe` | `noether check` | `1` | `E_DIM_MISMATCH` (`dim_diff: {"M": "+1"}` or `"-1"`) | Drops mass factor `m` in Kepler potential (`0.5 * m * v^2 - G * M / r`) |
| `fail/02_transcendental_unit.noe` | `noether check` | `1` | `E_DIM_NOT_DIMENSIONLESS` | Calls `sin(3.0 [m])` on a length quantity |
| `fail/03_silent_float_to_rat.noe` | `noether check` | `1` | `E_TYPE_MISMATCH` / `E_PROMO_UNCERTIFIED` | Assigns `Float` (`3.14f`) to `Rat` and mixes `Interval` with `Float` |
| `fail/03b_interval_bool_coerce.noe` | `noether check` | `1` | `E_INTERVAL_COERCE` / `E_TYPE_MISMATCH` | Uses overlapping `interval(0, 2) == interval(1, 3)` (`TriBool`) as `Bool` |
| `fail/04_refinement_unsound.noe` | `noether check` / `prove` | `1` (or `2` under `--strict` if `UNKNOWN`) | `E_VC_UNPROVED` / `E_VC_REFUTED` / `UNKNOWN` | Declares `theorem bad(x: Int) { x >= 0 } by auto` with no hypothesis |
| `fail/05_tampered_rup_cert.json` | `noether verify-cert` | `1` | `E_CERT_INVALID` / `E_CERT_TAMPERED` | `cert/v1` `SatUnsatRup` UNSAT 2-var CNF with missing intermediate RUP step (`trace: [[]]`) and invalid digest |
| `fail/06_import_cycle_a.noe` | `noether check` | `1` | `E_IMPORT_CYCLE` | Mutual import cycle `a -> b -> a` |
| `fail/06_import_cycle_b.noe` | `noether check` | `1` | `E_IMPORT_CYCLE` | Mutual import cycle `b -> a -> b` (companion to `06_import_cycle_a.noe`) |

## Positive Smoke Fixtures (`testdata/pass/`)

| Fixture | Command | Expected Exit | Expected Status / Checks | Notes |
|---|---|---:|---|---|
| `pass/01_exact_and_units.noe` | `noether run` | `0` | Assertions pass; `ok: 01_exact_and_units` | Exact `0.1 + 0.2 == 0.3`, `(1/3)*3 == 1`, `Qty[L]` addition and `to [km]`, ADT `Shape` + exhaustive `match` |
| `pass/02_closures_and_tco.noe` | `noether run` | `0` | Assertions pass; `diff_of_squares` `PROVED`; `ok: 02_closures_and_tco` | Lexical closure, `map`/`filter`/`fold`, tail-recursive `sum_tail(2000, 0)` past `maxCallDepth=1024`, `theorem ... by poly` |

## v2.0 Negative Soundness Fixtures (`testdata/fail/07..13*`)

Aligned with `docs/ARCHITECTURE_V2.md` (§§6, 9), `docs/BUILTINS_V2.md`, and `internal/kernel/evidence_v2.go`.
The three `cert/v2` JSON fixtures (`07`, `08`, `10`) carry **valid canonical SHA-256 `kernel_digest_sha256` digests** matching `kernel.ComputeDigest` (including Go `json.Marshal` HTML-escaping of `<`/`>` inside `canonicalJSON` evidence strings for `08`), proving that the isolated TCB rule verifier itself rejects the mathematical forgery even when the digest matches.

| Fixture | Command | Expected Exit | Expected Diagnostic / Status | Notes |
|---|---|---:|---|---|
| `fail/07_tampered_grobner_cert.json` | `noether verify-cert` | `1` | `E_CERT_INVALID` | `cert/v2` `GrobnerIdeal` with valid digest but tampered cofactor `x - y` (instead of `x + y`) for `x^2 - y^2 in <x - y>` |
| `fail/08_forged_smt_farkas_cert.json` | `noether verify-cert` | `1` | `E_CERT_INVALID` | `cert/v2` `SmtUnsat` with valid digest and non-negative `farkas_y = ["2", "1"]`, forged so `y^T A = [1] != 0` |
| `fail/09_non_unitary_quantum.noe` | `noether run` / `check --strict` | `1` | `E_UNITARY_VIOLATION` / `E_RUNTIME_ASSERT` (`REFUTED`) | Checks non-unitary 2x2 `ComplexRat` matrix `[[2, 0], [0, 1]]` via `is_unitary` and asserts `res.ok` |
| `fail/10_bad_ode_enclosure_cert.json` | `noether verify-cert` | `1` | `E_CERT_INVALID` | `cert/v2` `OdeEnclosure` with valid digest and valid Picard-Lindelöf hull `[1, 3/2]` on `[0, 1/4]` for `y' = y, y(0) = 1`, but overly narrow `y_out = [12840254/10000000, 12840255/10000000]` that fails to enclose the recomputed Taylor jet + remainder |
| `fail/11_par_map_mutable_capture.noe` | `noether check` | `1` | `E_PAR_MUTABLE_CAPTURE` | Declares `let mut acc = 0` and passes `\|x: Int\| { acc = acc + x; x }` to `par_map([1, 2, 3, 4], ...)` |
| `fail/12_tensor_shape_dim_mismatch.noe` | `noether check` / `run` | `1` | `E_SHAPE_MISMATCH` | Calls `matmul(zeros([2, 3]), zeros([4, 5]))` with incompatible inner dimensions (`3 != 4`) |
| `fail/13_pde_cfl_violation.noe` | `noether run` / `check --strict` | `1` | `E_CFL_VIOLATION` | Calls `pde_heat_1d` (`ftcs`) with `length = 1.0`, 5 grid points (`dx = 0.25`), `alpha = 1.0`, `dt = 1.0` (`cfl = 16.0 > cfl_limit = 0.5`) |


## Reference values (`testdata/ref/`)

| Fixture | Used by | Notes |
|---|---|---|
| `ref/ref_80digit.json` | `TestRedTeamV2SciComplexAndIV`, `TestRedTeamV2SciODE` | High-precision elementary-function values generated with mpmath. Test oracle only; not a certificate. |
