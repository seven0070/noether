# Noether Frontier Demos

Frontier `.noe` demonstrations spanning Noether v1.0, v2.0, and the later model demo: exact arithmetic, kernel-verified `cert/v1` and `cert/v2` certificates, compile-time SI dimensions, analytical mechanics, symplectic integration, CDCL SAT/DPLL(T) with independent checking, Gröbner basis geometry proofs, deterministic parallel combinatorics, exact/certified quantum mechanics, 2D incompressible Navier-Stokes simulation, reverse-mode AD variational optimization, certified ODE enclosures, bounded model checking / CEGIS synthesis, and mathematical qubit and bioelectric models. Those models can represent the phenomena. They are not physical hardware or living cells.

> **Benchmark note:** Exact measured v2.0 runtime timings, bytecode VM speedups, and parallel scaling numbers are intentionally omitted here until full Wave 3 doc sync records verified measurements against the final integrated binary.

## Demo Index

| File | Since | Domain | What It Computes / Proves | Honest Epistemic Status |
|---|---|---|---|---|
| `01_collatz_sieve.noe` | v1.0 | Number Theory | Sanity-checks `collatz_steps(27)`, verifies kernel-checked mod-2^k affine contraction rules (`collatz_sieve(8)`), and exhaustively verifies `[1, 100000]` with zero-overflow `Int` fallback. | `BOUNDED` for `[1, 100000]` (never promoted to unbounded `PROVED`); kernel-verified sieve cert. |
| `02_sos_and_quintic_root.noe` | v1.0 | Real Algebra & Numerics | `theorem sq_diff` (`by poly`), exact `Q`-SOS proof of `x^4 - x^3 + x^2 - x + 1 >= 2/3`, and outward-rounded root isolation of `x^5 - x - 1 = 0` to width `< 1e-12`. | `PROVED` (exact `PolyEq` & `SOS`), `CERTIFIED` (outward-rounded interval enclosure). |
| `03_prime_cert_gaps.noe` | v1.0 | Computational NT | Arbitrary-precision `gcd`/`xgcd`/`mod_inv`/`pow_mod`, deterministic `< 2^64` primality + certificate, BPSW check on `2^89 - 1`, and prime gap scan on `[2, 100000]`. | `PROVED` / `"PROVED_PRIME"` (`< 2^64`), `"PROBABILISTIC_PRIME"` (BPSW `>= 2^64`), `"COMPOSITE"`. |
| `04_kepler_symplectic.noe` | v1.0 | Physics & Simulation | Compile-time SI unit check (`Qty[Energy]`, `to [J]`, custom `Erg`), plus 2D Kepler orbit (`e=0.6`, `a=1`, `dt=0.01`, `62832` steps) comparing `euler`, `rk4`, `verlet`, and `yoshida4`. | `CHECKED` (float64 within drift tolerance) or `UNKNOWN` (drift violation — never `CERTIFIED`). |
| `05_noether_buckingham.noe` | v1.0 | Mechanics & Dimensions | Central-force Lagrangian → `euler_lagrange` → exact Bareiss `legendre` → `hamilton_eqs`; proves `{H, p_phi} == 0`, refutes `{H, p_r} == 0`; pendulum `buckingham_pi`. | `PROVED` (`{H, p_phi} == 0` & `Q`-RREF nullspace), `REFUTED` (`{H, p_r} != 0` with witness). |
| `06_ramsey_r33_rup.noe` | v1.0 | Combinatorics & SAT | Solves `R(3,3)=6` via CDCL SAT: `K_5` 2-coloring witness, `K_6` UNSAT proof with independent RUP trace verification, plus native `solve sat { ... }` block. | `PROVED` (`SatModel` verified), `REFUTED` (`SatUnsatRup` verified by isolated RUP checker). |
| `07_verified_bsearch.noe` | v1.0 / v2.0 | Verified CS / Systems | Half-open `[lo, hi)` binary search with `requires sorted(a)`, loop `invariant` / `decreases hi - lo`, overflow-free `idiv` midpoint, bounds-safe `a[mid]`, and `steps()` metering against `ilog2(len(a)) + 1`. | `PROVED` for v2.0 static bounds/invariant/decreases/array-index VCs (`0<=lo<=hi<=len(a)`, `lo<=mid<hi`, termination); `CHECKED` / `BOUNDED` for nonlinear `iters <= ilog2(len(a)) + 1` and `work_steps`. |
| `08_grobner_geometry_proof.noe` | v2.0 | Computational Algebraic Geometry & Linear Algebra | Euler line collinearity for triangle `A=(0,0), B=(1,0), C=(u,v)` with Rabinowitsch non-degeneracy (`1 - t*v`) via Buchberger `grevlex` Gröbner basis and cofactor proof (`ideal_mem`), plus a `nullstellensatz` inconsistency proof and exact `Q` / Krawczyk matrix checks (`mat_det`, `mat_inv`, `mat_charpoly`, `krawczyk_solve`). | `PROVED` (`GrobnerIdeal`, `Nullstellensatz`, exact `Q` `MatCert`), `CERTIFIED` (`krawczyk_solve`). |
| `09_ramsey_r34_schur_parallel.noe` | v2.0 | Parallel Combinatorics & SAT | Concurrently solves four raw CNF theorems (zero symmetry-breaking) via `par_map`: `R(3,4)` on `K_8` (SAT) and `K_9` (UNSAT with RUP proof), and Schur `S(3)` on `n=13` (SAT) and `n=14` (UNSAT with RUP proof), plus `par_range`/`par_reduce` demo. | `PROVED` (`SatModel` verified for `K_8`, `n=13`), `REFUTED` (`SatUnsatRup` verified for `K_9`, `n=14`). |
| `10_quantum_schrodinger_unitarity.noe` | v2.0 | Quantum Mechanics | Exact `ComplexRat` Pauli matrices (`pauli_x`, `pauli_y`, `pauli_z`), `is_hermitian`, `is_unitary`, `commutator`, `kron`, `expect`, and Heisenberg-Robertson checks (`ComplexRat`, `ComplexIV`, `ComplexFloat`); 1D Schrödinger evolution via both `schrodinger_split_step` (periodic) and `schrodinger_cn` (Crank-Nicolson barrier scattering) monitoring norm, unitarity, and energy drift. | `PROVED` (`ComplexRat`), `CERTIFIED` (`ComplexIV`), `CHECKED` (`ComplexFloat` & Schrödinger float64 monitors). |
| `11_navier_stokes_2d_vortex.noe` | v2.0 | Continuum Physics / CFD | Compile-time SI unit checks (`[ω]=T^-1`, `[ψ]=[ν]=L^2/T`), 2D incompressible Navier-Stokes (`ω-ψ` on `[0,2π)²`) for Taylor-Green vortex (`rk4`) and double-shear / vortex-merging (`ab2_cn`/`rk4`) with CFL guards, 2/3 dealiasing, divergence/energy/enstrophy/dissipation monitors, plus 1D `pde_heat_1d` check. | `CHECKED` (`PdeMonitor` float64 CFL & conservation checks — never promoted to `CERTIFIED` or `PROVED`). |
| `12_variational_revad_brachistochrone.noe` | v2.0 | Variational Calculus, RevAD & ODE | Discrete brachistochrone travel-time functional with exact reverse-mode gradient (`rev_grad`), parity check against central finite differences and forward-mode `Dual`, gradient descent lowering travel time toward the cycloid, plus harmonic oscillator certified enclosure via `ode_enclose`. | `CHECKED` (`rev_grad` & gradient descent), `CERTIFIED` (`OdeEnclosure` interval Taylor + Picard-Lindelöf cert). |
| `13_bmc_protocol_and_lia_synth.noe` | v2.0 | Formal Methods, BMC & Synthesis | Bounded model checking (`bmc_check`) on `mutex_buggy` (counterexample trace) and `mutex_fixed` (`bmc` and `k_induction`), plus `smt_solve` DPLL(T)/LIA scheduling/infeasibility and CEGIS-lite invariant/expression synthesis (`synthesize`). | `REFUTED` (`mutex_buggy` verified trace), `BOUNDED` (`mutex_fixed` `k`-step unrolling), `PROVED` (`mutex_fixed` k-induction / verified `smt_solve` / `SynthCert` when closed via SMT). |
| `15_bioelectric_qubit_models.noe` | v3.0 | Mathematical models | `qubit_model` and `qubit_apply` for a state that can represent a qubit, and `bioelectric_model` for a leak or gap-junction voltage that can represent a membrane. Records set `actual_hardware` and `actual_cell` to false. | Exact qubit `PROVED` or `REFUTED`, interval qubit `CERTIFIED`, float qubit `CHECKED`, membrane enclosure `CERTIFIED`. These statuses describe the model calculation only. |

## SVG Plot Outputs

The v2.0 physics and variational demos export standalone XML-escaped SVG plots (via `internal/plot`, `plot_curve_svg`, `plot_heatmap_svg`, and `plot_svg`) under `/tmp/noether-certs/`:

| Demo | Output Path | Plot Contents |
|---|---|---|
| `10_quantum_schrodinger_unitarity.noe` | `/tmp/noether-certs/10_schrodinger.svg` | 1D Schrödinger probability density `|ψ|²` curve |
| `11_navier_stokes_2d_vortex.noe` | `/tmp/noether-certs/11_vortex.svg` | 2D Navier-Stokes vorticity `ω` heatmap (`rdbu` palette) |
| `12_variational_revad_brachistochrone.noe` | `/tmp/noether-certs/12_brachistochrone.svg` | Optimized discrete brachistochrone height profile |

## Epistemic Status Legend

- `PROVED` — exact deductive proof verified by `internal/kernel` (or a model-checked SAT/SMT witness).
- `REFUTED` — verified concrete counterexample witness (or an UNSAT RUP trace / BMC failing trace verified independently).
- `CERTIFIED` — outward-rounded interval enclosure (`lo <= exact <= hi`), Krawczyk enclosure, `ComplexIV` bound, or `OdeEnclosure`.
- `BOUNDED` — exhaustive finite-range check or `k`-step BMC unrolling only (never promoted to unbounded `PROVED`).
- `CHECKED` — runtime assertion, reverse-mode AD parity check, or float64 drift/CFL/unitarity monitor within tolerance (never promoted to `PROVED` or `CERTIFIED`).
- `UNKNOWN` — incomplete, budget exhausted, drift violation, or unproved.

## Running, Formatting, Benchmarking & Verifying Certificates

Run any demo from `/home/antigravity/noether` (selecting the bytecode VM or reference tree-walker via `--engine=vm|tree` once Wave 2B CLI wiring lands):

```bash
./bin/noether run --engine=vm examples/09_ramsey_r34_schur_parallel.noe
./bin/noether run --engine=tree examples/01_collatz_sieve.noe
```

Emit a canonical JSON certificate (`cert/v1` for v1 rules; `cert/v2` for v2 rules) and verify it solely with the isolated TCB kernel:

```bash
./bin/noether run --cert /tmp/r33.cert.json examples/06_ramsey_r33_rup.noe
./bin/noether verify-cert /tmp/r33.cert.json

./bin/noether run --cert /tmp/grobner.cert.json examples/08_grobner_geometry_proof.noe
./bin/noether verify-cert /tmp/grobner.cert.json
```

Run static checks (including `requires`/`invariant`/`decreases`, SI dimensions, tensor shapes, and `par_*` mutable capture guards):

```bash
./bin/noether check examples/04_kepler_symplectic.noe
./bin/noether check --strict examples/07_verified_bsearch.noe
```

Format `.noe` sources with the canonical idempotent AST formatter (exit `0` clean, `1` diff needed, `2` usage/syntax):

```bash
./bin/noether fmt --check examples/
./bin/noether fmt --write examples/08_grobner_geometry_proof.noe
```

Benchmark tree-walker vs bytecode VM execution and deterministic parallel worker scaling:

```bash
./bin/noether bench --engine=all --workers=1,4 --runs=5 examples/09_ramsey_r34_schur_parallel.noe
./bin/noether bench --engine=vm --json examples/11_navier_stokes_2d_vortex.noe
```

Inspect builtin documentation from the CLI:

```bash
./bin/noether doc grobner
./bin/noether doc --json examples/08_grobner_geometry_proof.noe
```
