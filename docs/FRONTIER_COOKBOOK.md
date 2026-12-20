# Noether v2.0 Frontier Problem Cookbook

A rigorous, reproducible walkthrough of all **13** frontier demonstrations in [examples/](../examples/). Every command, exit code, certificate schema, digest, obligation count, output excerpt, SVG file size, tamper-test error, and benchmark figure below was freshly captured against the statically compiled Noether v2.0 `./bin/noether` binary (`CGO_ENABLED=0`, `defaultEngine = "vm"`) in `/home/antigravity/noether`.

> **Epistemic ground rule:** Noether treats honesty as a type- and kernel-level invariant. A verified proof (`PROVED`), a verified counterexample or RUP/SMT/BMC refutation (`REFUTED`), an outward-rounded interval, Krawczyk, `ComplexIV`, or `OdeEnclosure` bound (`CERTIFIED`), a finite exhaustive check or `k`-step BMC unrolling (`BOUNDED`), a floating-point tolerance/CFL/AD/runtime monitor (`CHECKED`), and an unproved/violated result (`UNKNOWN`) are distinct statuses—never silently promoted to one another.

---

## 1. Overview of the Thirteen Frontier Demos

Note the difference between `noether run`, `noether prove`, and `noether verify-cert`:
- `noether run --cert out.json <file>` executes the program on the default bytecode VM (`--engine=vm`; pass `--engine=tree` for the reference tree-walker) and writes a `cert/v1` or `cert/v2` certificate. It exits **`0`** whenever execution and all runtime `assert(...)` statements succeed—even when individual obligations are `REFUTED`, `BOUNDED`, `CHECKED`, or `UNKNOWN`.
- `noether prove --cert out.json <file>` enforces strict static verification before emitting a certificate:
  - Exits **`2`** (`E_VC_UNPROVED`) whenever any static verification condition remains unproved (for example, an array-index bounds check on a loop variable or a call-site `requires sorted(a)`), writing no certificate file. Under `run --cert`, those obligations are emitted honestly as `RuntimeCheck` (`CHECKED`).
  - Exits **`1`** when all static VCs close and `overall_status` is **`REFUTED`** (demos `06` and `13`, which intentionally prove negative results alongside positive ones).
  - Exits **`0`** when all static VCs close and `overall_status` is `PROVED`, `CERTIFIED`, `BOUNDED`, `CHECKED`, or `UNKNOWN` (demos `02`, `03`, `04`, `11`).
- `noether verify-cert out.json` independently re-checks the canonical SHA-256 digest and re-verifies every obligation inside the isolated TCB (`internal/kernel`: 29 rules = 18 `cert/v1` + 11 `cert/v2`; imports strictly Go stdlib + `{noether/internal/diag, noether/internal/num, noether/internal/sat/rup}`, including the **148-LOC** stdlib-only [`internal/sat/rup/rup.go`](../internal/sat/rup/rup.go)). It exits **`0`** whenever the certificate is structurally valid and every obligation passes kernel verification—even when a certified obligation's honest status is `REFUTED`, `BOUNDED`, `CHECKED`, or `UNKNOWN`.

| # | Demo | Domain | Frontier Problem | Certificate Rule(s) & Schema | `overall_status` | Exact CLI Exit Codes (`run` / `prove` / `verify-cert`) | Cert Size | Obls | Digest Prefix |
|---|---|---|---|---|---|---|---|---:|---|
| 01 | [`01_collatz_sieve.noe`](../examples/01_collatz_sieve.noe) | Math (NT) | Collatz mod-$2^8$ contraction sieve & exhaustion on $[1, 10^5]$ | `CollatzSieve`, `CollatzRange`, `RuntimeCheck` (`cert/v1`) | `CHECKED` | `0` / **`2`** / `0` | 31,355 B | 3 | `606475e8eb50990c` |
| 02 | [`02_sos_and_quintic_root.noe`](../examples/02_sos_and_quintic_root.noe) | Math (Algebra / Numerics) | Difference of squares, $\mathbb{Q}$-SOS bound $x^4-x^3+x^2-x+1 \ge \frac{2}{3}$, quintic root $x^5-x-1=0$ | `PolyEq` (×3), `SOS`, `IntervalBound` (`cert/v1`) | `CERTIFIED` | `0` / `0` / `0` | 4,118 B | 5 | `1fad31f85c965aaf` |
| 03 | [`03_prime_cert_gaps.noe`](../examples/03_prime_cert_gaps.noe) | Math (Comp. NT) | Exact mod arithmetic, $p=10^{12}+39$, composite $pq$, Mersenne $M_{89}$, prime gaps on $[2, 10^5]$ | `LinArith` (×3), `PrimeCert` (×4) (`cert/v1`) | `UNKNOWN` | `0` / `0` / `0` | 8,191 B | 7 | `9f434fed5895a6ba` |
| 04 | [`04_kepler_symplectic.noe`](../examples/04_kepler_symplectic.noe) | Physics (Dynamics) | SI unit check + 2D Kepler ($e=0.6$, 100 orbits): Euler vs RK4 vs Verlet vs Yoshida-4 | `CheckedSim` (×4) (`cert/v1`) | `UNKNOWN` | `0` / `0` / `0` | 2,125 B | 4 | `7db6bde18c5e993e` |
| 05 | [`05_noether_buckingham.noe`](../examples/05_noether_buckingham.noe) | Physics (Mechanics / Dims) | Central-force Euler–Lagrange, Legendre, Hamilton, $\{H, p_\phi\}$ vs $\{H, p_r\}$, pendulum $\Pi$ group | `RuntimeCheck` (×6), `PolyEq` (×2), `BuckinghamPi` (`cert/v1`) | `REFUTED` | `0` / **`2`** / `0` | 4,251 B | 9 | `f5857679f35b6e70` |
| 06 | [`06_ramsey_r33_rup.noe`](../examples/06_ramsey_r33_rup.noe) | CS (Combinatorics / SAT) | Ramsey $R(3,3)=6$: $K_5$ SAT witness, $K_6$ UNSAT + RUP trace, native `solve sat` | `SatModel` (×2), `SatUnsatRup` (`cert/v1`) | `REFUTED` | `0` / **`1`** / `0` | 8,750 B | 3 | `0fb205144f267119` |
| 07 | [`07_verified_bsearch.noe`](../examples/07_verified_bsearch.noe) | CS (Verified Algorithms) | Half-open `[lo, hi)` binary search with inductive invariants, variant, & step metering | `LinArith` (×9 **`PROVED`**), `RuntimeCheck` (×3) (`cert/v1`) | `CHECKED` | `0` / **`2`** / `0` | 232,747 B | 12 | `7986bf8ce5787c30` |
| 08 | [`08_grobner_geometry_proof.noe`](../examples/08_grobner_geometry_proof.noe) | Math (Alg. Geom / Linalg) | Euler Line collinearity (`grevlex` Gröbner), Nullstellensatz, Hilbert $H_3$ over $\mathbb{Q}$, Krawczyk solve | `GrobnerIdeal`, `PolyEq`, `Nullstellensatz`, `MatCert` (×4), `RuntimeCheck` (×18) (`cert/v2`) | `CHECKED` | `0` / **`2`** / `0` | 21,985 B | 25 | `f658f1b935ad4b63` |
| 09 | [`09_ramsey_r34_schur_parallel.noe`](../examples/09_ramsey_r34_schur_parallel.noe) | CS (Parallel SAT) | Raw Ramsey $R(3,4)$ ($K_8$/$K_9$) & Schur $S(3)$ ($n=13$/$14$) via `par_map` + Collatz `par_range`/`par_reduce` | `SatModel` (×2), `SatUnsatRup` (×2), `RuntimeCheck` (×7) (`cert/v1`) | `REFUTED` | `0` / **`2`** / `0` | 3,279,621 B | 11 | `7087bd40f80e0839` |
| 10 | [`10_quantum_schrodinger_unitarity.noe`](../examples/10_quantum_schrodinger_unitarity.noe) | Physics (Quantum) | Exact Pauli algebra & Heisenberg (`ComplexRat`/`ComplexIV`/`ComplexF64`); Split-Step & CN 1D Schrödinger + SVG | `QuantumCert` (×11), `PdeMonitor` (×2), `RuntimeCheck` (×17) (`cert/v2`) | `CHECKED` | `0` / **`2`** / `0` | 21,124 B | 30 | `87c6d9ec77c055f8` |
| 11 | [`11_navier_stokes_2d_vortex.noe`](../examples/11_navier_stokes_2d_vortex.noe) | Physics (CFD) | SI checks + 2D incompressible NS (Taylor-Green & double-shear) + Heat 1D FTCS + SVG | `LinArith` (×2), `PdeMonitor` (×3) (`cert/v2`) | `CHECKED` | `0` / `0` / `0` | 4,537 B | 5 | `3fd3916309538770` |
| 12 | [`12_variational_revad_brachistochrone.noe`](../examples/12_variational_revad_brachistochrone.noe) | Math / Physics (AD / ODE) | Discrete brachistochrone `rev_grad` vs FD/Dual + GD + certified harmonic-oscillator `ode_enclose` + SVG | `OdeEnclosure`, `RuntimeCheck` (×16) (`cert/v2`) | `CHECKED` | `0` / **`2`** / `0` | 34,816 B | 17 | `155e6f28c5891180` |
| 13 | [`13_bmc_protocol_and_lia_synth.noe`](../examples/13_bmc_protocol_and_lia_synth.noe) | CS (Formal Methods / SMT) | `mutex_buggy`/`mutex_fixed` BMC & `k`-induction; DPLL(T) LIA scheduling & CG-cut parity; CEGIS-lite | `BmcCert` (×3), `SmtModel`, `SmtUnsat` (×2), `SynthCert` (`cert/v2`) | `REFUTED` | `0` / **`1`** / `0` | 40,145 B | 7 | `6d5ade0767b4675e` |

All **13/13** demos pass static type, dimension, tensor-shape, parallel-safety, and refinement checking cleanly with exit code `0`:

```bash
for f in examples/0*.noe examples/1*.noe; do ./bin/noether check "$f" || exit 1; done
```

*(Note: `cert/v1` vs `cert/v2` schema selection is automatic—programs emitting only v1 rules produce `cert/v1`, while programs emitting any of the 11 v2 rules automatically upgrade to `cert/v2`. The kernel rejects any `cert/v1` file attempting to smuggle a v2 rule.)*

---

## 2. Demo-by-Demo Deep Dives: Core Foundations (`01`–`06`)

### Demo 01 — Collatz Parity Sieve & Zero-Overflow Bounded Exhaustion

**File:** [`examples/01_collatz_sieve.noe`](../examples/01_collatz_sieve.noe)

#### The Frontier Problem & Why Standard Tools Fragment
The Collatz ($3n+1$) conjecture remains open: no tool can honestly claim `PROVED` for all $n \in \mathbb{N}$. In practice, researchers stitch together three disconnected artifacts: a modular-arithmetic script that enumerates contracting residue classes mod $2^k$, a high-speed C loop (which silently risks `uint64` overflow around peak trajectories unless guarded), and prose claiming what was checked. Noether unifies exact arbitrary-precision checking, mod-$2^k$ affine contraction verification, and kernel-rechecked `BOUNDED` certificates in one script.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/01_collatz.cert.json examples/01_collatz_sieve.noe
./bin/noether verify-cert /tmp/01_collatz.cert.json
# Strict `prove` exits 2 on the loop-index bounds VC: 0 <= i && i < len(sieve.rules)
./bin/noether prove examples/01_collatz_sieve.noe
```

#### Mathematical Derivation
Represent an integer by its residue class modulo $2^k$:

$$n = 2^k t + r, \qquad 0 \le r < 2^k.$$

Applying $s$ deterministic Collatz steps ($x \mapsto x/2$ when even, $x \mapsto 3x+1$ when odd) while parity remains unambiguous transforms the affine form $(a_0, b_0) = (2^k, r)$ into:

$$T^s(2^k t + r) = A t + B, \qquad A = 3^a 2^{k-b},$$

where $a$ is the number of odd steps and $b$ the number of even steps ($a + b = s$, stopping as soon as $a_s$ becomes odd so parity is no longer determined by $r$ alone). Notice that $A < 2^k$ is equivalent to $3^a < 2^b$ (when $b = k$, $3^a < 2^k$).

To guarantee strict descent $At + B < 2^k t + r$ for **all** $n \ge 2$ in the residue class, [`isContraction`](../internal/num/collatz.go#L139) checks:
1. $A < 2^k$ (asymptotic slope contraction).
2. If $r \ge 2$ (so $t = 0$ gives $n = r \ge 2$): $B < r$.
3. If $r \in \{0, 1\}$ (so $n \ge 2$ requires $t \ge 1$): $A + B < 2^k + r$.

For example, for $k = 8$ and $r = 1$, $n = 256t + 1$ evolves in 3 steps:

$$256t + 1 \xrightarrow{\text{odd}} 768t + 4 \xrightarrow{\text{even}} 384t + 2 \xrightarrow{\text{even}} 192t + 1.$$

Here $A = 192 < 256$ and $A + B = 193 < 257$, so every $n \equiv 1 \pmod{256}$ with $n \ge 2$ strictly drops below itself in 3 steps.

#### Actual Key Output Excerpt
```text
Collatz(27): steps = 111 peak = 9232
Collatz sieve (k = 8 ):
  rules: 237 covered: 237 / 256
  status: BOUNDED
  cert valid: true
  rule[ 0 ]: n = 2^8*t + 0 (n >= 2) -> 128*t + 0 < n in 1 steps
  rule[ 1 ]: n = 2^8*t + 1 (n >= 2) -> 192*t + 1 < n in 3 steps
  rule[ 2 ]: n = 2^8*t + 2 (n >= 2) -> 128*t + 1 < n in 1 steps
  rule[ 3 ]: n = 2^8*t + 3 (n >= 2) -> 144*t + 2 < n in 6 steps
  rule[ 4 ]: n = 2^8*t + 4 (n >= 2) -> 128*t + 2 < n in 1 steps
Collatz range [ 1 , 100000 ]:
  max_steps: 350 at n = 77031
  max_peak: 1570824736 at n = 77671
  status: BOUNDED
  cert valid: true
VALID: /tmp/01_collatz.cert.json (CHECKED, 3 obligations, digest=606475e8eb50990c)
```

#### What Is Actually Proved vs Bounded/Checked
- **`CollatzSieve` (`BOUNDED`):** Kernel independently re-verifies all 237/256 residue rules modulo $2^8$ via `num.VerifyCollatzRule`, rejecting duplicates, wrong `Total`, wrong `A`/`B`, or non-contracting classes. The remaining 19 residues mod $2^8$ do **not** contract within the single-run parity window, so this is strictly `BOUNDED`—never promoted to `PROVED`.
- **`CollatzRange` (`BOUNDED`):** Kernel re-executes `num.CollatzRange(1, 100000)` with checked `uint64` arithmetic and arbitrary-precision `*big.Int` overflow fallback, confirming `max_steps = 350` at `n = 77031` and `max_peak = 1570824736` at `n = 77671`. It establishes termination **only** on $[1, 100000]$; promoting either rule to `PROVED` is forbidden (`E_CERT_PROMOTION_FORBIDDEN`).
- **`vc_1` (`RuntimeCheck`, `CHECKED`):** Strict `prove` exits `2` (`E_VC_UNPROVED`) on `0 <= i && i < len(sieve.rules)` inside the printing loop; under `run --cert`, this becomes a `RuntimeCheck` guard, lowering `overall_status` from `BOUNDED` to `CHECKED`.

---

### Demo 02 — Exact $\mathbb{Q}$-SOS Positivity Proof & Certified Quintic Root Isolation

**File:** [`examples/02_sos_and_quintic_root.noe`](../examples/02_sos_and_quintic_root.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Global polynomial positivity ($p(x) \ge c$ for all $x \in \mathbb{R}$) and root isolation for unsolvable quintics ($x^5 - x - 1 = 0$, which has no closed-form radical solution by Abel–Ruffini) normally live in separate worlds: an SDP solver produces *floating-point* Gram matrices (which can be subtly infeasible due to rounding), while `numpy`/`scipy` root-finders return an uncertified `float64` approximation. Noether combines exact $\mathbb{Q}$ polynomial arithmetic, a kernel-verified rational Sum-of-Squares certificate, and outward-rounded 128-bit interval enclosures in one file.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/02_sos.cert.json examples/02_sos_and_quintic_root.noe
./bin/noether verify-cert /tmp/02_sos.cert.json
# `prove` also exits 0 (overall_status: CERTIFIED):
./bin/noether prove --cert /tmp/02_sos.prove.cert.json examples/02_sos_and_quintic_root.noe
```

#### Mathematical Derivation
1. **Algebraic identity (`by poly`):** $(a + b)(a - b) = a^2 - b^2$ is checked by canonical multivariate polynomial expansion over $\mathbb{Q}$.
2. **Exact $\mathbb{Q}$-SOS decomposition:** For $p(x) = x^4 - x^3 + x^2 - x + 1$, define:
   $$q_1(x) = x^2 - \frac{1}{2}x, \qquad q_2(x) = x - \frac{2}{3}.$$
   Expanding yields:
   $$1 \cdot q_1(x)^2 + \frac{3}{4} \cdot q_2(x)^2 + \frac{2}{3} = \left(x^4 - x^3 + \frac{1}{4}x^2\right) + \left(\frac{3}{4}x^2 - x + \frac{1}{3}\right) + \frac{2}{3} = x^4 - x^3 + x^2 - x + 1.$$
   Since every rational weight $c_i \in \{1, \tfrac{3}{4}\}$ is strictly positive and every $q_i(x)^2 \ge 0$ for all $x \in \mathbb{R}$, $p(x) \ge \tfrac{2}{3}$ holds universally over $\mathbb{R}$.
3. **Certified root enclosure for $f(x) = x^5 - x - 1$ on $[1, 2]$:** Notice $f(1) = -1 < 0$ and $f(2) = 29 > 0$. Using outward-rounded high-precision interval arithmetic (`prec = 128` bits), `bisect_root` narrows the bracket in 6 iterations to `[rLo, rHi]` with rational endpoints over $2^{127}$:
   - Exact enclosure width: $\approx 9.065 \times 10^{-21}$.
   - By the Intermediate Value Theorem (continuity of $f$), the kernel checks **two** outward-rounded `IntervalBound` obligations at `prec = 128` ([`internal/eval/builtins.go`](../internal/eval/builtins.go#L852)): $f(r_{\text{lo}}) < 0$ and $f(r_{\text{hi}}) > 0$.

#### Actual Key Output Excerpt
```text
SOS expansion identity status: PROVED
SOS positivity proof (p >= 2/3):
  status: PROVED
  cert valid: true
Quintic root (x^5 - x - 1 = 0 on [1, 2]):
  status: CERTIFIED
  lo: 1.1673039782614185
  hi: 1.1673039782614187
  width: 9.06506222373367e-21
  iters: 6
  cert valid: true
VALID: /tmp/02_sos.cert.json (CERTIFIED, 5 obligations, digest=1fad31f85c965aaf)
```

*(The certificate contains 5 obligations: `vc_1` and `sq_diff` (`PolyEq`, `PROVED`), `polyeq_1` (`PolyEq`, `PROVED`), `sos_2` (`SOS`, `PROVED`), and `root_4` (`IntervalBound`, `CERTIFIED`, with child `root_lo_3`).)*

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`PolyEq`, `SOS`):** Exact algebraic proofs over $\mathbb{Q}[a,b]$ and $\mathbb{Q}[x]$. The kernel verifies $c_i \ge 0$ and checks exact polynomial equality $p - c = \sum_i c_i q_i^2$.
- **`CERTIFIED` (`IntervalBound`):** Rigorous 128-bit outward-rounded sign-change enclosure proving existence of **at least one** root of $x^5 - x - 1$ inside $[r_{\text{lo}}, r_{\text{hi}}]$. Printing converts the 128-bit endpoints to `float64` (`1.1673039782614185`, `1.1673039782614187`), whose displayed gap ($\sim 2.2 \times 10^{-16}$) is wider than the true exact rational width ($9.065 \times 10^{-21}$). Uniqueness on $[1,2]$ follows from $f'(x) = 5x^4 - 1 > 0$.

---

### Demo 03 — Arbitrary-Precision Modular Arithmetic, Primality Certificates & Prime Gaps

**File:** [`examples/03_prime_cert_gaps.noe`](../examples/03_prime_cert_gaps.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Many programming languages label a probabilistic Miller–Rabin or Baillie–PSW check simply `is_prime(n) -> bool`, conflating deterministic proofs with probable-prime heuristics (and risking silent `int64` overflow for $n \ge 2^{63}$). Noether separates arbitrary-precision integer arithmetic, deterministic proofs (`PROVED_PRIME` / `PROVED`), composite refutations (`COMPOSITE` / `REFUTED`), and BPSW probable primes (`PROBABILISTIC_PRIME` / `UNKNOWN`).

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/03_prime.cert.json examples/03_prime_cert_gaps.noe
./bin/noether verify-cert /tmp/03_prime.cert.json
# `prove` exits 0 (overall_status: UNKNOWN):
./bin/noether prove --cert /tmp/03_prime.prove.cert.json examples/03_prime_cert_gaps.noe
```

#### Mathematical Derivation
- **Bézout's identity & modular inverse:** For $a = 12345678901234567891$ and $m = 10^9 + 7$, the extended Euclidean algorithm computes $(g, u, v)$ with $a u + m v = g = 1$, so $a u \equiv 1 \pmod{m}$. By Fermat's Little Theorem for prime $m$, $3^{m-1} \equiv 1 \pmod{m}$.
- **Deterministic primality for $n < 2^{64}$ (`det_mr`):** In [`internal/num/prime.go`](../internal/num/prime.go#L12), `detMRBases` tests the first 12 primes $\{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37\}$, proven deterministic for all $n < 3.317 \times 10^{24}$ (Sorenson–Webster bound), strictly covering all $n < 2^{64}$. Noether conservatively gates `PROVED_PRIME` on `det_mr` at $n < 2^{64}$ ([`internal/num/prime.go:46`](../internal/num/prime.go#L46)).
- **Pratt vs BPSW for $n \ge 2^{64}$:** `is_prime(n)` runs Baillie–PSW for $n \ge 2^{64}$ and **always** returns `PROBABILISTIC_PRIME` (never `PROVED_PRIME`). For Mersenne $M_{89} = 2^{89} - 1 = 618970019642690137449562111$, the obligation status is honestly `UNKNOWN`. Calling `prime_cert(n)` ([`internal/eval/builtins.go`](../internal/eval/builtins.go#L679)) additionally attempts `num.GeneratePrattCert(n)` ([`internal/num/prime.go`](../internal/num/prime.go#L468)).
- **Prime gaps on $[2, 100000]$:** Finds $\pi(10^5) = 9592$ primes and largest gap $72$ between $31397$ and $31469$.

#### Actual Key Output Excerpt
```text
Modular arithmetic:
  gcd: 1 xgcd check: true
  (a * mod_inv(a, m)) % m = 1
  pow_mod(3, m-1, m) = 1
Deterministic prime check (p = 1000000000039 ):
  is_prime: PROVED_PRIME
  prime_cert status: PROVED prime_status: PROVED_PRIME
  cert valid: true
Composite check (p*q): COMPOSITE
Mersenne prime M_89 = 2^89 - 1 = 618970019642690137449562111
  is_prime status: PROBABILISTIC_PRIME
Prime gaps on [2, 100000]:
  count: 9592
  max_gap: 72 from 31397 to 31469
VALID: /tmp/03_prime.cert.json (UNKNOWN, 7 obligations, digest=9f434fed5895a6ba)
```

*(The 7 obligations are `vc_1..vc_3` (`LinArith`, `PROVED` static division/mod guards added in v2.0), `prime_1` (`PrimeCert`, `PROVED`, $10^{12}+39$), `prime_cert_2` (`PrimeCert`, `PROVED`, `kind: "det_mr"`), `prime_3` (`PrimeCert`, `REFUTED`, $pq$), and `prime_4` (`PrimeCert`, `UNKNOWN`, $M_{89}$).)*

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`vc_1..vc_3`, `prime_1`, `prime_cert_2`):** Static linear-arithmetic guards plus `det_mr` primality certificates for $1000000000039 < 2^{64}$ (re-verified by the kernel).
- **`REFUTED` (`prime_3`):** $p \cdot q$ is proved composite.
- **`UNKNOWN` (`prime_4`):** $M_{89}$ passes BPSW, forcing `overall_status` to `UNKNOWN`—never promoted to `PROVED`.
- **Not in certificate:** `prime_gaps(2, 100000)` is checked by `assert`/`assert_eq`, without emitting a separate TCB obligation.

---

### Demo 04 — Kepler 2D Orbit: Compile-Time SI Units & Symplectic Integrator Comparison

**File:** [`examples/04_kepler_symplectic.noe`](../examples/04_kepler_symplectic.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Classical scientific simulations separate dimensional analysis (comments in a README), symbolic Hamiltonians (Mathematica/SymPy), and numerical integration (C/Fortran/Python). Generic non-symplectic integrators like Euler and RK4 steadily destroy phase-space volume and drift secularly in energy over long orbital integrations—yet floating-point runs are routinely presented without drift diagnostics or epistemic humility. Noether compiles rational-exponent SI units statically, parses a single symbolic Hamiltonian `H`, integrates it with four schemes, and tags every `float64` run honestly as `CHECKED` or `UNKNOWN`.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/04_kepler.cert.json examples/04_kepler_symplectic.noe
./bin/noether verify-cert /tmp/04_kepler.cert.json
# `prove` exits 0 (overall_status: UNKNOWN due to Euler violating tol):
./bin/noether prove --cert /tmp/04_kepler.prove.cert.json examples/04_kepler_symplectic.noe
```

#### Physical & Numerical Derivation
1. **SI dimensions:** `dimension Energy = M * L^2 / T^2` and `unit Erg = 1 / 10000000 * J`. With `m = 2.0 [kg]` and `v = 3.0 [m/s]`, $K = \tfrac{1}{2} m v^2 = 9\text{ J} = 9 \times 10^7\text{ erg}$ is dimensionally checked at compile time.
2. **2D Kepler Hamiltonian:** In canonical Cartesian coordinates $(x, y, p_x, p_y)$ with $\mu = 1, m = 1$:
   $$H(x, y, p_x, p_y) = \frac{p_x^2 + p_y^2}{2m} - \frac{\mu m}{\sqrt{x^2 + y^2}}.$$
   At perihelion for $e = 0.6$, $a = 1$: $x_0 = 0.4$, $y_0 = 0$, $p_{x,0} = 0$, $p_{y,0} = \sqrt{(1+e)/(1-e)} = 2.0$, giving exact $H_0 = -0.5$ and $L_0 = 0.8$. Running `62,832` steps at $\Delta t = 0.01$ integrates $\approx 100$ full orbits ($T = 2\pi$).
3. **Yoshida 4th-order triple-jump composition** ([`internal/sim/integrate.go`](../internal/sim/integrate.go#L10-L18)):
   $$w_1 = \frac{1}{2 - 2^{1/3}}, \qquad w_0 = 1 - 2w_1,$$
   $$c_1 = c_4 = \frac{w_1}{2}, \quad c_2 = c_3 = \frac{w_0 + w_1}{2}, \qquad d_1 = d_3 = w_1, \quad d_2 = w_0.$$
   Each drift and kick is an exact canonical shear flow, so their symmetric composition preserves the symplectic 2-form $dq \wedge dp$ (Liouville volume $\det \Phi = 1$) up to machine rounding.
4. **Diagnostics** ([`internal/sim/integrate.go`](../internal/sim/integrate.go#L298-L303)): `drift_slope` is the OLS slope of $|H(t) - H_0|$; `liouville_err` comes from the variational Jacobian $\Phi$ over `jacSteps = min(steps, 10)`. A run passes as `CHECKED` iff `max_dh` is finite and `max_dh <= tol` (`tol: 1e-2` for `verlet`; `1e-3` for `euler`, `rk4`, `yoshida4`).

#### Actual Key Output Excerpt
```text
SI unit check: KE = 9 [J] = 90000000 [Erg]
Kepler 2D comparison (e = 0.6, a = 1, dt = 0.01, 100 orbits / 62832 steps):
```

| Method | `max_dh` | `end_dh` | `rel_drift` | `drift_slope` | `max_dl` | `liouville_err` | Status |
|---|---|---|---|---|---|---|---|
| `euler` | `0.4888397107437521` | `0.4880499798092793` | `0.4888397107437521` | `0.00024627960276875377` | `0.30913374955879447` | `0.014832515575576966` | **`UNKNOWN`** |
| `rk4` | `1.1143257685475305e-06` | `1.0876757106093038e-06` | `1.1143257685475305e-06` | `1.730537342666635e-09` | `1.9318409427704353e-07` | `7.740467267147721e-09` | `CHECKED` |
| `verlet` | `0.000370680664315004` | `0.0003683388655523201` | `0.000370680664315004` | `2.746106889057199e-09` | `1.099120794378905e-14` | `1.588951192843524e-12` | `CHECKED` |
| `yoshida4` | `2.049741765208779e-07` | `7.292610959552803e-12` | `2.049741765208779e-07` | `-1.7875877867998742e-12` | `1.6431300764452317e-14` | `4.410916076835747e-10` | `CHECKED` |

```text
VALID: /tmp/04_kepler.cert.json (UNKNOWN, 4 obligations, digest=7db6bde18c5e993e)
```

#### What Is Actually Proved vs Bounded/Checked
- **`CHECKED` / `UNKNOWN` (`CheckedSim`):** All four runs are `float64` numerical simulations—**never** `PROVED` or `CERTIFIED`. (For rigorously certified ODE enclosures in v2.0, see Demo 12's `ode_enclose`.)
- **Compile-time SI guarantee:** Unit conversion (`9 [J] = 90000000 [Erg]`) is enforced statically.

---

### Demo 05 — Noether Conservation Theorem & Buckingham $\Pi$ Dimensional Analysis

**File:** [`examples/05_noether_buckingham.noe`](../examples/05_noether_buckingham.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Going from a Lagrangian $L(q, \dot{q})$ to Euler–Lagrange equations, a Hamiltonian $H(q, p)$ via Legendre transform, Poisson bracket conservation checks $\{H, I\} = 0$, and dimensionless scaling groups (Buckingham $\Pi$) usually requires hand algebra or an untrusted CAS session with no machine-checked proof of either conservation or non-conservation. Noether computes the full pipeline symbolically over exact $\mathbb{Q}$ and hands every equality, refutation witness, and dimensional nullspace vector to the kernel.

#### Exact Runnable Commands
```bash
# run exits 0 (script assertions pass):
./bin/noether run --cert /tmp/05_noether.cert.json examples/05_noether_buckingham.noe
./bin/noether verify-cert /tmp/05_noether.cert.json

# In v2.0, strict `prove` exits 2 (E_VC_UNPROVED) on tightened list-index bounds VCs
# for el[0], el[1], heq.qd[0..1], and heq.pd[0..1]:
./bin/noether prove examples/05_noether_buckingham.noe
echo $?   # prints 2
```

> **v1.0 → v2.0 exit-code note:** In v1.0, `prove` on Demo 05 exited `1` (`REFUTED`). Under v2.0's tightened static bounds checking, `prove` catches the 6 unproved constant-index list accesses (`0 <= 0 && 0 < len(el)`, `0 <= 1 && 1 < len(el)`, `heq.qd[0..1]`, `heq.pd[0..1]`) and honestly exits **`2`** (`E_VC_UNPROVED`), while `run --cert` emits those 6 obligations as `RuntimeCheck` (`CHECKED`) and verifies all 9 obligations cleanly with `overall_status: REFUTED`.

#### Mathematical & Physical Derivation
1. **Central-force Lagrangian** in polar coordinates $(r, \phi)$: $L = \frac{1}{2} m (\dot{r}^2 + r^2 \dot{\phi}^2) + \frac{k}{r}$.
2. **Euler–Lagrange equations:** $m\ddot{r} - m r \dot{\phi}^2 + \frac{k}{r^2} = 0$ and $m r^2 \ddot{\phi} + 2 m r \dot{r} \dot{\phi} = 0$.
3. **Exact Bareiss Legendre transform:** $H = \frac{p_r^2}{2m} + \frac{p_\phi^2}{2 m r^2} - \frac{k}{r}$.
4. **Poisson brackets:**
   - Rotational symmetry ($\phi$ is cyclic): $\{H, p_\phi\} = 0$ (**`PROVED`**).
   - Radial momentum is **not** conserved: $\{H, p_r\} = \frac{k}{r^2} - \frac{p_\phi^2}{m r^3} \ne 0$ (**`REFUTED`** at $k=1, m=1, p_\phi=1, r=2$, giving $\frac{1}{8} \ne 0$).
5. **Buckingham $\Pi$ over $\mathbb{Q}$:** For simple pendulum variables $(T, g, l)$, the $2 \times 3$ dimensional matrix in $(\mathsf{L}, \mathsf{T})$ has rank 2 and nullspace basis vector $(2, 1, -1)^\top$, yielding $\Pi_1 = T^2 g^1 l^{-1} = g T^2 / l$.

#### Actual Key Output Excerpt
```text
Euler-Lagrange equations:
  d/dt(dL/drd) - dL/dr     = k/r^2 - m*r*phid^2 + m*rdd
  d/dt(dL/dphid) - dL/dphi = 2*m*phid*r*rd + m*phidd*r^2
Hamiltonian H = -k/r + p_phi^2/(2*m*r^2) + p_r^2/(2*m)
Hamilton equations:
  r_dot     = p_r/m
  phi_dot   = p_phi/(m*r^2)
  p_r_dot   = -k/r^2 + p_phi^2/(m*r^3)
  p_phi_dot = 0
{H, p_phi} = 0 -> status: PROVED
  cert valid: true
{H, p_r} = k/r^2 - p_phi^2/(m*r^3) -> status: REFUTED witness: k=1, m=1, p_phi=1, r=2
Buckingham Pi (pendulum T, g, l):
  rank: 2 num_groups: 1
  groups: ["T^2 * g^1 * l^-1"]
  status: PROVED
  cert valid: true
VALID: /tmp/05_noether.cert.json (REFUTED, 9 obligations, digest=f5857679f35b6e70)
```

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`polyeq_1`, `pi_3`):** Exact rational-function conservation $\{H, p_\phi\} = 0$ and exact $\mathbb{Q}$ nullspace $Av = 0$ for `T^2 * g^1 * l^-1`.
- **`REFUTED` (`polyeq_2`):** Verified counterexample `(k=1, m=1, p_phi=1, r=2)` where $\{H, p_r\} \ne 0$, driving `overall_status` to `REFUTED`.
- **`CHECKED` (`vc_1..vc_6`):** Six `RuntimeCheck` bounds guards on the returned `el` and `heq` list accesses.

---

### Demo 06 — Ramsey Number $R(3,3) = 6$ via CDCL SAT & Independent RUP Verification

**File:** [`examples/06_ramsey_r33_rup.noe`](../examples/06_ramsey_r33_rup.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Combinatorial SAT proofs rely on trusting a fast, complex CDCL solver. In standard pipelines, a solver emits a proof log that must be fed into an external C checker (`drat-trim` / `cake_lpr`) compiled separately. Noether embeds a complete CDCL solver (`internal/sat`) *and* an isolated **148-LOC stdlib-only** Reverse Unit Propagation (RUP) proof checker ([`internal/sat/rup/rup.go`](../internal/sat/rup/rup.go)) inside the kernel TCB.

#### Exact Runnable Commands
```bash
# run exits 0:
./bin/noether run --cert /tmp/06_ramsey.cert.json examples/06_ramsey_r33_rup.noe
./bin/noether verify-cert /tmp/06_ramsey.cert.json

# prove exits 1 because overall_status is REFUTED (K_6 is UNSAT):
./bin/noether prove --cert /tmp/06_ramsey.prove.cert.json examples/06_ramsey_r33_rup.noe
echo $?   # prints 1
./bin/noether verify-cert /tmp/06_ramsey.prove.cert.json   # exits 0 (VALID)
```

#### Mathematical & Algorithmic Derivation
- One Boolean variable per edge $\{i, j\}$ ($\binom{n}{2}$ variables); two clauses per triangle forbidding all-red and all-blue ($2\binom{n}{3}$ clauses).
- **$K_5$ ($R(3,3) > 5$):** 10 variables, 20 clauses → `SAT` (`PROVED`, `SatModel`).
- **$K_6$ ($R(3,3) \le 6$):** 15 variables, 40 clauses → `UNSAT` (`REFUTED`, `SatUnsatRup`, 23 RUP clauses ending in `[]`).
- **Native `solve sat`:** `(a || b) && (!a || b) && (a || !b)` → `{a: true, b: true}` (`PROVED`, `SatModel`).

#### Actual Key Output Excerpt
```text
R(3,3) on K_5 (vars: 10 clauses: 20 )
  sat: true status: PROVED
  decisions: 5 conflicts: 1
  cert valid: true
R(3,3) on K_6 (vars: 15 clauses: 40 )
  sat: false status: REFUTED
  decisions: 23 conflicts: 23 rup_clauses: 23
  cert valid: true
Native solve sat:
  sat: true status: PROVED model: #{ "a": true, "b": true }
  cert valid: true
VALID: /tmp/06_ramsey.cert.json (REFUTED, 3 obligations, digest=0fb205144f267119)
```

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`sat_1`, `sat_3`):** Exact `SatModel` witnesses verified against every clause in the kernel.
- **`REFUTED` (`unsat_2`):** Complete machine-checked UNSAT proof of the 40-clause `K_6` encoding verified by [`internal/sat/rup/rup.go`](../internal/sat/rup/rup.go). Together they establish $R(3,3) = 6$ for the encoded CNF (note that `ramsey_cnf` itself sits outside the TCB).

---

## 3. Upgraded in v2.0: Inductive Loop Invariants (`07`)

### Demo 07 — Verified Half-Open Binary Search `[lo, hi)` (Now 9/9 `PROVED` + 3 `CHECKED`)

**File:** [`examples/07_verified_bsearch.noe`](../examples/07_verified_bsearch.noe)

#### The Frontier Problem & What Changed in v2.0
Classic binary search is infamous for subtle bugs (midpoint overflow, off-by-one loops, non-termination on `[lo, hi]`). In **Noether v1.0**, only the entry invariant (`vc_1`) was proved statically (`1 PROVED + 2 CHECKED`). In **Noether v2.0**, the verification-condition generator and Farkas linear-arithmetic prover close **all 9/9 intra-procedural obligations**—entry invariant, variant non-negativity, array bounds safety `a[mid]`, inductive invariant preservation on both branches, and strict termination decrease on both branches!

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/07_bsearch.cert.json examples/07_verified_bsearch.noe
./bin/noether verify-cert /tmp/07_bsearch.cert.json
# Strict `prove` exits 2 (E_VC_UNPROVED) only on caller-side targets[i], expected[i], and sorted(a):
./bin/noether prove examples/07_verified_bsearch.noe
```

#### Complete v2.0 Obligation Breakdown (12 Obligations, 232,747 B)
| ID | Rule | Status | Goal |
|---|---|---|---|
| `vc_1` | `LinArith` | **`PROVED`** | `(((lo >= 0) && (hi <= len(a))) && (lo <= hi))` (entry invariant) |
| `vc_2` | `LinArith` | **`PROVED`** | `decreases non-neg: (hi - lo) >= 0` |
| `vc_3` | `LinArith` | **`PROVED`** | `0 <= mid && mid < len(a)` (bounds-safe `a[mid]`) |
| `vc_4` | `LinArith` | **`PROVED`** | `inductive [path 1/2]: (((lo >= 0) && (hi <= len(a))) && (lo <= hi))` (`lo = mid + 1`) |
| `vc_5` | `LinArith` | **`PROVED`** | `decreases step [path 1/2]: (hi - lo) < __variant_5` |
| `vc_6` | `LinArith` | **`PROVED`** | `decreases non-neg after [path 1/2]: (hi - lo) >= 0` |
| `vc_7` | `LinArith` | **`PROVED`** | `inductive [path 2/2]: (((lo >= 0) && (hi <= len(a))) && (lo <= hi))` (`hi = mid`) |
| `vc_8` | `LinArith` | **`PROVED`** | `decreases step [path 2/2]: (hi - lo) < __variant_5` |
| `vc_9` | `LinArith` | **`PROVED`** | `decreases non-neg after [path 2/2]: (hi - lo) >= 0` |
| `vc_10` | `RuntimeCheck` | `CHECKED` | `0 <= i && i < len(targets)` (caller test harness) |
| `vc_11` | `RuntimeCheck` | `CHECKED` | `0 <= i && i < len(expected)` (caller test harness) |
| `vc_12` | `RuntimeCheck` | `CHECKED` | `sorted(a)` (call-site `requires` guard on literal `data`) |

*(Certificate size is 232,747 B because each of the 9 `LinArith` obligations embeds its full kernel-verifiable Farkas witness.)*

#### Actual Key Output Excerpt
```text
Sorted list length: 16 max iteration bound (ilog2(n)+1): 5
  target: 2 -> index: 0 | iters: 5 | steps: 157
  target: 23 -> index: 5 | iters: 4 | steps: 129
  target: 129 -> index: 11 | iters: 4 | steps: 132
  target: 225 -> index: 15 | iters: 4 | steps: 135
  target: 1 -> index: -1 | iters: 5 | steps: 170
  target: 50 -> index: -1 | iters: 4 | steps: 145
  target: 300 -> index: -1 | iters: 4 | steps: 151
VALID: /tmp/07_bsearch.cert.json (CHECKED, 12 obligations, digest=7986bf8ce5787c30)
```

*(Note the slight step-count difference vs v1.0—e.g. `157` vs `168` for `target: 2`—reflecting the bytecode VM execution metering.)*

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (9/9 intra-procedural VCs):** Memory safety (`a[mid]` never out of bounds), invariant preservation on both `lo = mid + 1` and `hi = mid` branches, and guaranteed termination (`decreases hi - lo`).
- **`CHECKED` (3 caller-side guards):** `sorted(a)` at the call site and `targets[i]`/`expected[i]` in the test loop remain `RuntimeCheck`, keeping `overall_status: CHECKED` and strict `prove` at exit `2`. Nonlinear iteration count `r.iters <= ilog2(len(data)) + 1` and functional correctness of the returned index are verified by runtime `assert` / `assert_eq`.

---

## 4. New v2.0 Frontier Demos (`08`–`13`)

### Demo 08 — Gröbner Basis Geometry Proof, Nullstellensatz & Exact/Certified Hilbert Matrix

**File:** [`examples/08_grobner_geometry_proof.noe`](../examples/08_grobner_geometry_proof.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Classical Euclidean theorem proving via Wu's method or Buchberger's algorithm requires exact multivariate polynomial ideal membership over $\mathbb{Q}$—and certifying ill-conditioned linear systems like the Hilbert matrix $H_n$ defeats naive `float64` solvers. Usually a computer algebra system outputs "0" with no replayable proof artifact, while a numerical library returns an approximate inverse with no rigor. Noether v2.0 emits kernel-verified `cert/v2` cofactor certificates (`GrobnerIdeal`, `Nullstellensatz`), exact $\mathbb{Q}$ matrix proofs (`MatCert`), and outward-rounded Krawczyk fixed-point enclosures in a single script.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/08_grobner.cert.json examples/08_grobner_geometry_proof.noe
./bin/noether verify-cert /tmp/08_grobner.cert.json
# Strict `prove` exits 2 (E_VC_UNPROVED) on loop-index checks in the Hilbert matrix assertions
./bin/noether prove examples/08_grobner_geometry_proof.noe
```

#### Mathematical Derivation
1. **Euler Line Collinearity (Rabinowitsch trick):** Place an arbitrary triangle at $A=(0,0)$, $B=(1,0)$, $C=(u,v)$ with centroid $G=(g_x,g_y)$, circumcenter $O=(o_x,o_y)$, and orthocenter $H=(h_x,h_y)$. The 7 ideal generators encode the geometry plus non-degeneracy ($v \ne 0 \iff 1 - tv = 0$):
   $$3g_x - (1+u), \quad 3g_y - v, \quad 2o_x - 1, \quad 2uo_x + 2vo_y - (u^2+v^2),$$
   $$h_x - u, \quad (u-1)h_x + vh_y, \quad 1 - tv.$$
   Collinearity is the signed area polynomial $p = (g_x - o_x)(h_y - o_y) - (g_y - o_y)(h_x - o_x)$. Calling `ideal_mem` under `grevlex` produces 7 explicit rational polynomial cofactors $c_1, \dots, c_7$ such that $p = \sum_{j=1}^7 c_j f_j$ with remainder $0$. The kernel ([`verifyGrobnerIdeal`](../internal/kernel/verify_v2.go#L103)) independently expands and checks $p - \sum c_j f_j = 0$—requiring zero trust in Buchberger's algorithm!
2. **Hilbert Nullstellensatz:** For $\{xy - 1, x\}$, `nullstellensatz` emits cofactors $(c_1, c_2)$ proving $1 = c_1(xy - 1) + c_2 x$ ([`verifyNullstellensatz`](../internal/kernel/verify_v2.go#L114)), certifying no common zero exists over $\mathbb{C}$.
3. **Exact $\mathbb{Q}$ Hilbert $H_3$ ($H_{ij} = \frac{1}{i+j+1}$):** Exact determinant $\det(H_3) = \frac{1}{2160}$, exact inverse $H_3^{-1} = \begin{pmatrix} 9 & -36 & 30 \\ -36 & 192 & -180 \\ 30 & -180 & 180 \end{pmatrix}$ verified via $H_3 H_3^{-1} = I$, and characteristic polynomial coeffs $\left[-\frac{1}{2160}, \frac{127}{720}, -\frac{23}{15}, 1\right]$.
4. **Certified Krawczyk linear solve (`prec = 256`):** Solves $H_3 x = [1, 1, 1]^\top$ (exact solution $x = [3, -24, 30]^\top$). One iteration satisfies the strict inclusion $K(X) \subsetneq X$, proving existence *and* uniqueness of a nonsingular solution inside the tight 256-bit outward-rounded box.

#### Actual Key Output Excerpt
```text
Euler Line Grobner basis (order: grevlex count: 7 )
Euler Line collinearity ideal_mem:
  member: true status: PROVED
  cofactors: 7 remainder: 0
  cert valid: true
Nullstellensatz inconsistency on [x*y - 1, x]:
  inconsistent: true status: PROVED
  cofactors: 2
  cert valid: true
Hilbert 3x3 mat_det:
  det: 1/2160 status: PROVED cert valid: true
Hilbert 3x3 mat_inv:
  status: PROVED cert valid: true
Hilbert 3x3 mat_charpoly:
  coeffs: [-1/2160, 127/720, -23/15, 1] status: PROVED cert valid: true
Hilbert 3x3 krawczyk_solve (H_3 * x = [1, 1, 1]):
  unique: true status: CERTIFIED iters: 1
  x[0] in [ 2.9999999999999996 , 3.0000000000000004 ]
  x[1] in [ -24.000000000000004 , -23.999999999999996 ]
  x[2] in [ 29.999999999999996 , 30.000000000000004 ]
  cert valid: true
VALID: /tmp/08_grobner.cert.json (CHECKED, 25 obligations, digest=f658f1b935ad4b63)
```

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`grobner_1`, `polyeq_2`, `nullstellensatz_3`, `mat_det_4`, `mat_inv_5`, `mat_charpoly_6`):** Exact polynomial-ring and $\mathbb{Q}$-matrix proofs re-checked in `internal/kernel/verify_v2.go`.
- **`CERTIFIED` (`krawczyk_7`):** Strict interval inclusion $K(X) \subsetneq X$ at 256-bit precision proving unique nonsingular containment of $x = [3, -24, 30]^\top$.
- **`CHECKED` (`vc_1..vc_18`):** Runtime bounds guards on the matrix verification loops (`inv_res.inv[r][c]`, `want_inv[r][c]`, `cp_res.coeffs[k]`, `kr.box[i]`), driving `overall_status` to `CHECKED` and strict `prove` to exit `2`.

---

### Demo 09 — Deterministic Parallel Ramsey $R(3,4) = 9$ & Schur $S(3) = 13$

**File:** [`examples/09_ramsey_r34_schur_parallel.noe`](../examples/09_ramsey_r34_schur_parallel.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Scaling exact combinatorial SAT proofs from toy $R(3,3)=6$ to $R(3,4)=9$ and Schur's number $S(3)=13$ requires running independent hard solver instances in parallel—where naive concurrency introduces nondeterministic output ordering, obligation-ID races, and hidden mutable state captures. Noether v2.0 adds statically checked pure-closure parallelism (`par_map`, `par_filter`, `par_reduce`, `par_range`) with per-worker isolated `Evaluator`/`Meter` state and strict ascending index-order merging, so parallel execution yields bit-for-bit identical stdout, obligations, and `kernel_digest_sha256` across worker counts and between `--engine=vm` and `--engine=tree`.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/09_ramsey.cert.json examples/09_ramsey_r34_schur_parallel.noe
./bin/noether verify-cert /tmp/09_ramsey.cert.json
# Verify bit-for-bit determinism vs reference tree-walker:
./bin/noether run --engine=tree --cert /tmp/09_tree.cert.json examples/09_ramsey_r34_schur_parallel.noe
```

#### Mathematical & Encoding Details
Four **raw** CNF instances (zero symmetry-breaking trust gap!) solved concurrently via `par_map(tasks, |id| solve_combinatorial_task(id), 2)`:
- **`R(3,4)` on `K_8`:** $\binom{8}{2} = 28$ vars, $\binom{8}{3} + \binom{8}{4} = 56 + 70 = 126$ clauses → `SAT` (`PROVED`, `SatModel`).
- **`R(3,4)` on `K_9`:** $\binom{9}{2} = 36$ vars, $\binom{9}{3} + \binom{9}{4} = 84 + 126 = 210$ clauses → `UNSAT` (`REFUTED`, `SatUnsatRup`, **`13,378` RUP clauses**).
- **`Schur S(3)` on `n=13`:** $3 \times 13 = 39$ vars, `178` clauses (sum-free 3-coloring of $\{1,\dots,13\}$) → `SAT` (`PROVED`, `SatModel`).
- **`Schur S(3)` on `n=14`:** $3 \times 14 = 42$ vars, `203` clauses → `UNSAT` (`REFUTED`, `SatUnsatRup`, **`231` RUP clauses**).
- Plus `par_range(1, 201, |n| collatz_steps(n).steps, 4)` + `par_reduce` (exact Collatz step sum `8418`, asserted equal to sequential `fold`).

#### Actual Key Output Excerpt
```text
R(3,4) on K_8 (SAT lower bound)
  sat: true status: PROVED decisions: 22 conflicts: 3 rup_clauses: 0 cert valid: true
R(3,4) on K_9 (UNSAT upper bound)
  sat: false status: REFUTED decisions: 15217 conflicts: 13378 rup_clauses: 13378 cert valid: true
Schur S(3) on n=13 (SAT lower bound)
  sat: true status: PROVED decisions: 136 conflicts: 104 rup_clauses: 0 cert valid: true
Schur S(3) on n=14 (UNSAT upper bound)
  sat: false status: REFUTED decisions: 258 conflicts: 231 rup_clauses: 231 cert valid: true
Parallel Collatz step sum on [1, 200]: 8418 (matches sequential fold: true )
VALID: /tmp/09_ramsey.cert.json (REFUTED, 11 obligations, digest=7087bd40f80e0839)
```

*(The certificate is **3,279,621 B** (~3.13 MiB) because it embeds all 13,378 RUP proof clauses for $R(3,4)$ on $K_9$ and 231 for Schur $S(3)$ on $n=14$—every single clause re-verified by the 148-LOC stdlib-only [`internal/sat/rup/rup.go`](../internal/sat/rup/rup.go).)*

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`sat_1`, `sat_3`):** Exact `SatModel` colorings for $K_8$ and Schur $n=13$.
- **`REFUTED` (`unsat_2`, `unsat_4`):** Independent RUP UNSAT proofs establishing $R(3,4) = 9$ and $S(3) = 13$ for the raw emitted CNF formulas.
- **`CHECKED` (`vc_1..vc_7`):** Runtime bounds checks on loop indexing (`results[i]`, `labels[i]`, `results[0..3]`, `step_counts[26]`); strict `prove` exits `2`.

---

### Demo 10 — Quantum Operator Algebra, Heisenberg–Robertson & 1D Schrödinger Unitarity

**File:** [`examples/10_quantum_schrodinger_unitarity.noe`](../examples/10_quantum_schrodinger_unitarity.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Quantum simulations routinely blur algebraic identities (Hermiticity, unitarity, canonical commutators over $\mathbb{Q}[i]$) with floating-point wavepacket propagation (where norm and energy drift silently). Noether v2.0 separates exact `ComplexRat` proofs (`PROVED`), outward-rounded `ComplexIV` bounds (`CERTIFIED`), and explicit `ComplexFloat` / 1D TDSE `float64` monitors (`CHECKED`)—and exports standalone XML-escaped SVG plots.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/10_quantum.cert.json examples/10_quantum_schrodinger_unitarity.noe
./bin/noether verify-cert /tmp/10_quantum.cert.json
# Inspect exported probability density curve:
ls -lh /tmp/noether-certs/10_schrodinger.svg   # 8,827 bytes
```

#### Physical & Mathematical Structure
1. **Part A (`ComplexRat` → `PROVED`):** Checks `is_hermitian` and `is_unitary` for Pauli $X, Y, Z$ and two-qubit Kronecker product $X \otimes Z$ ($4\times 4$), verifies exact $[\sigma_x, \sigma_y] = 2i\sigma_z$ over $\mathbb{Q}[i]$, computes $\langle 0|\sigma_z|0\rangle = 1$, $\langle 0|\sigma_x|0\rangle = 0$, and proves tight Heisenberg–Robertson uncertainty on $|0\rangle$:
   $$\operatorname{Var}(\sigma_x)\operatorname{Var}(\sigma_y) = 1 = \frac{1}{4}\bigl|\langle[\sigma_x, \sigma_y]\rangle\bigr|^2.$$
2. **Part B (`ComplexIV` → `CERTIFIED`, `ComplexFloat` → `CHECKED`):** Re-runs the same Heisenberg–Robertson check under 256-bit outward-rounded complex intervals (`CERTIFIED`) and explicit `float64` (`CHECKED`—the kernel forbids promoting float64 quantum checks to `PROVED`/`CERTIFIED`).
3. **Part C (1D TDSE → `CHECKED`):**
   - **C1 — Strang Split-Step Fourier** (periodic free Gaussian, $N=256$, $L=40$, $x_0=12$, $\sigma=1.5$, $k_0=2$, $\Delta t=0.02$, 200 steps → $T=4$, expected $\langle x\rangle = x_0 + k_0 T = 20.0$).
   - **C2 — Crank–Nicolson** (Dirichlet barrier scattering, $V(x)=6$ on $[19.5, 20.5]$, $N=401$, $L=40$, $\Delta t=0.01$, 200 steps) + SVG export of $|\psi(x, T)|^2$ to `/tmp/noether-certs/10_schrodinger.svg` (`8,827 B`).

#### Actual Key Output Excerpt
```text
Part A — Exact ComplexRat Pauli checks:
  is_hermitian(X/Y/Z): PROVED PROVED PROVED
  is_unitary(X/Y/Z):   PROVED PROVED PROVED
  [sx, sy] == 2i * sz verified exactly over Q[i]
  kron(sx, sz): 4x4 Hermitian = PROVED | Unitary = PROVED
  <0|sz|0> = 1 | <0|sx|0> = 0
  Heisenberg (ComplexRat): ok = true | tight = true | status = PROVED | cert valid = true
Part B — Interval-certified and Float64 Heisenberg checks:
  Heisenberg (ComplexIV):  ok = true | tight = true | status = CERTIFIED | cert valid = true
  Heisenberg (ComplexF64): ok = true | tight = true | status = CHECKED | cert valid = true
Part C1 — Split-Step Fourier (free Gaussian, n=256, steps=200):
  status: CHECKED | steps: 200
  max_norm_err: 2.9976021664879227e-15 | unitarity_err: 6.661338147750939e-16
  energy0: 2.1111111111111085 | max_energy_drift: 1.2878587085651816e-14
  mean_x: 19.999999999999986 | cert valid: true
Part C2 — Crank-Nicolson (barrier scattering, n=401, steps=200):
  status: CHECKED | steps: 200
  max_norm_err: 2.9976021664879227e-14 | unitarity_err: 1.554312234475219e-14
  energy0: 4.63206422696734 | max_energy_drift: 1.4210854715202004e-13
  mean_x: 17.84195078971517 | cert valid: true
Exported probability density SVG: /tmp/noether-certs/10_schrodinger.svg
VALID: /tmp/10_quantum.cert.json (CHECKED, 30 obligations, digest=87c6d9ec77c055f8)
```

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`quantum_1..quantum_9`):** Exact $\mathbb{Q}[i]$ Hermiticity, unitarity, Kronecker product, and Heisenberg–Robertson tightness.
- **`CERTIFIED` (`quantum_10`):** 256-bit `ComplexIV` Heisenberg bound.
- **`CHECKED` (`quantum_11`, `schrod_12`, `schrod_13`, `vc_1..vc_17`):** Explicit `float64` quantum check, Split-Step and Crank–Nicolson `PdeMonitor` conservation bounds, and 17 `RuntimeCheck` matrix/list index guards (strict `prove` exits `2`).

---

### Demo 11 — 2D Incompressible Navier–Stokes Vortex Dynamics & Heat 1D FTCS

**File:** [`examples/11_navier_stokes_2d_vortex.noe`](../examples/11_navier_stokes_2d_vortex.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Pseudo-spectral CFD codes routinely omit compile-time dimensional checks, CFL stability guards, and divergence/dissipation monitors—silently producing blow-up artifacts or presenting floating-point runs as exact. Noether v2.0 checks $[\omega]=\mathsf{T}^{-1}$ and $[\psi]=[\nu]=\mathsf{L}^2/\mathsf{T}$ statically, integrates 2D incompressible Navier–Stokes in vorticity–streamfunction ($\omega$–$\psi$) form on $[0, 2\pi)^2$ with 2/3 dealiasing and CFL enforcement, logs exact energy-dissipation identity errors $|dE/dt + 2\nu\Omega|$, and tags every `float64` PDE run honestly as `CHECKED`.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/11_ns2d.cert.json examples/11_navier_stokes_2d_vortex.noe
./bin/noether verify-cert /tmp/11_ns2d.cert.json
# Strict `prove` ALSO exits 0 (overall_status: CHECKED, zero unproved VCs!):
./bin/noether prove --cert /tmp/11_ns2d.prove.cert.json examples/11_navier_stokes_2d_vortex.noe
ls -lh /tmp/noether-certs/11_vortex.svg   # 307,781 bytes
```

#### Physical & Numerical Structure
1. **Compile-time SI checks:** `dimension Vorticity = T^(-1)`, `dimension Diffusivity = L^2 / T`, verifying `u/L` yields `T^-1`. Static `LinArith` obligations `vc_1` and `vc_2` prove `domain_ref != 0`.
2. **Taylor–Green vortex exact decay** ($N=32$, $\nu=0.05$, $\Delta t=0.01$, 100 steps, `rk4`): Analytical solution $\omega(x,y,t) = 2\cos(x)\cos(y)e^{-2\nu t}$, verified to **`exact_err = 1.11e-15`** and **`max_div = 6.67e-33`**!
3. **Double-shear vortex merging** ($N=64$, $\nu=0.01$, $\Delta t=0.01$, 150 steps, `rk4`): Divergence-free to **`5.39e-20`**, exported with a diverging `rdbu` heatmap palette to `/tmp/noether-certs/11_vortex.svg` (`307,781 B`).
4. **1D Heat equation FTCS** ($N=65$, $L=\pi$, $\alpha=0.2$, $\Delta t=0.005$, 200 steps): `cfl = 0.4150 / 0.5` (within the von Neumann stability limit).

#### Actual Key Output Excerpt
```text
SI dimension checks: omega = 2 [(1/s)] | psi = 1 [(m^2/s)] | nu = 1/20 [(m^2/s)] | u/L = 1 [T^-1]
Navier-Stokes 2D — Taylor-Green (scheme = ns2d_rk4 , n = 32 ):
  status: CHECKED | adv_cfl: 0.101859163578813 | diff_cfl: 0.012969111506219235
  max_div: 6.671182296828687e-33 | exact_err: 1.1102230246251565e-15 | dissipation_err: 6.573102127038766e-07
  energy0: 9.86960440108935 | energy_end: 8.080548643885642 | energy_ratio: 0.8187307530779813
  enstrophy0: 19.73920880217867 | enstrophy_end: 16.16109728777133
  cert valid: true
Navier-Stokes 2D — Double-Shear Vortex Merging (scheme = ns2d_rk4 , n = 64 ):
  status: CHECKED | adv_cfl: 0.11176705308117141 | diff_cfl: 0.010375289204975388
  max_div: 5.3949031406752866e-20 | dissipation_err: 4.1493483171617385e-07
  energy0: 15.816388063009152 | energy_end: 15.092713612861393 | energy_ratio: 0.9542452772867742
  enstrophy0: 26.69134030624237 | enstrophy_end: 22.048035215538953
  cert valid: true
Exported vorticity heatmap SVG: /tmp/noether-certs/11_vortex.svg
Heat 1D — FTCS (n=65, alpha=0.2, dt=0.005, steps=200):
  status: CHECKED | scheme: heat1d_ftcs | cfl: 0.4150115681990155 / 0.5
  cert valid: true
VALID: /tmp/11_ns2d.cert.json (CHECKED, 5 obligations, digest=3fd3916309538770)
```

#### What Is Actually Proved vs Bounded/Checked
- **`PROVED` (`vc_1`, `vc_2`):** Static `LinArith` division-by-zero checks (`domain_ref != 0`).
- **`CHECKED` (`ns2d_1`, `ns2d_2`, `pde_3`):** `PdeMonitor` certificates verifying finite energy/enstrophy, CFL compliance, and non-negativity—never promoted to `CERTIFIED` or `PROVED`.

---

### Demo 12 — Variational Brachistochrone (`rev_grad`) & Certified ODE Enclosure

**File:** [`examples/12_variational_revad_brachistochrone.noe`](../examples/12_variational_revad_brachistochrone.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Scientific ML and optimal control pipelines combine reverse-mode automatic differentiation with unverified ODE solvers. Noether v2.0 puts a Wengert-tape reverse-mode AD engine (`rev_grad`), forward-mode `Dual` parity checks, gradient-descent optimization with SVG curve export, *and* a kernel-verified Picard–Lindelöf + interval Taylor ODE enclosure solver (`ode_enclose` → `CERTIFIED`) in one file.

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/12_brach.cert.json examples/12_variational_revad_brachistochrone.noe
./bin/noether verify-cert /tmp/12_brach.cert.json
# Strict `prove` exits 2 on dynamic list-index checks in the AD/GD loops:
./bin/noether prove examples/12_variational_revad_brachistochrone.noe
ls -lh /tmp/noether-certs/12_brachistochrone.svg   # 3,347 bytes
```

#### Mathematical Derivation
1. **Discrete brachistochrone functional** ($N=8$ segments, $L=1$, $y_0=0.01$, $Y=1$, $g=9.81$):
   $$T(y_1, \dots, y_{N-1}) = \sum_{i=0}^{N-1} \sqrt{\frac{\Delta x^2 + (y_{i+1} - y_i)^2}{g (y_i + y_{i+1})}}.$$
   Cross-checks `rev_grad` against central finite differences ($h = 10^{-6}$) and forward-mode `Dual` numbers at coordinate `2`, then runs 40 steps of gradient descent (`lr = 0.12`), asserting strict descent at every step and exporting `/tmp/noether-certs/12_brachistochrone.svg` (`3,347 B`).
2. **Certified harmonic oscillator (`ode_enclose`):** Integrates $x' = v,\ v' = -x$ from $(x(0), v(0)) = (1, 0)$ over $t \in [0, 1]$ with 16 steps of $\Delta t = \frac{1}{16}$ and Taylor order $6$. Each step's a priori Picard–Lindelöf hull `y_hull` and Taylor remainder enclosure `y_out` are independently re-verified inside `internal/kernel/verify_v2.go` ([`verifyOdeEnclosure`](../internal/kernel/verify_v2.go#L2150)).
   - Exact analytical check: $\cos(1) \approx 0.54030230586813977 \in [0.54030230586783782,\, 0.54030230586875242]$ and $-\sin(1) \approx -0.84147098480789650 \in [-0.84147098480852984,\, -0.84147098480774286]$.

#### Actual Key Output Excerpt
```text
Brachistochrone discrete functional (N = 8 segments, y0 = 0.01 , L = 1 , Y = 1 ):
  initial ramp time T0: 0.5533541027460526 | status: CHECKED
  max |rev_grad - central_FD|: 5.894018606511509e-11
  Dual parity (coord 2 ): rev = -0.04620867250923549 | dual = -0.04620867250923549 | abs_diff = 0
Gradient descent ( 40 iters, lr = 0.12 ):
  initial time: 0.5533541027460526
  final time:   0.49772158454718923
  improvement:  0.055632518198863334
  optimized interior y: [0.37878816920044467, 0.47959202407120693, 0.5702173321465812, 0.6572509073550055, 0.7441919827210621, 0.8319919616833398, 0.9187487913393118]
  SVG exported: /tmp/noether-certs/12_brachistochrone.svg
Harmonic oscillator ode_enclose (x'=v, v'=-x, [0, 1], dt=1/16, order=6):
  status: CERTIFIED | verified: true | steps: 16
  t_end: [1, 1]
  y_end: [[0.54030230586783782, 0.54030230586875242], [-0.84147098480852984, -0.84147098480774286]]
  widths: [9.146016246410495e-13, 7.869786104889291e-13]
  cert valid: true
  analytical check: cos(1) in x_end, -sin(1) in v_end [OK]
VALID: /tmp/12_brach.cert.json (CHECKED, 17 obligations, digest=155e6f28c5891180)
```

#### What Is Actually Proved vs Bounded/Checked
- **`CERTIFIED` (`ode_1`):** Rigorous 16-step interval Taylor + Picard–Lindelöf enclosure (`OdeEnclosure`) with width $\le 9.15 \times 10^{-13}$—unlike Demo 04's `float64` Kepler runs, this certifies mathematically guaranteed containment of the exact ODE solution.
- **`CHECKED` (`rev_grad` + `vc_1..vc_16`):** Reverse-mode AD parity matches `Dual` to `0` (`float64` bit-exact) and central FD to `5.89e-11`, lowering travel time from `0.5534` to `0.4977`. Sixteen `RuntimeCheck` bounds guards keep `overall_status: CHECKED`.

---

### Demo 13 — Bounded Model Checking, `k`-Induction, DPLL(T) LIA & CEGIS-lite Synthesis

**File:** [`examples/13_bmc_protocol_and_lia_synth.noe`](../examples/13_bmc_protocol_and_lia_synth.noe)

#### The Frontier Problem & Why Standard Tools Fragment
Formal methods workflows normally split across a model checker (CBMC/nuXmv), an SMT solver (Z3/CVC5), and a program synthesizer (Sketch/Rosette)—often trusting solver outputs without proof-producing certificates. Noether v2.0 integrates all three with kernel-verified `cert/v2` proof objects (`BmcCert`, `SmtModel`, `SmtUnsat`, `SynthCert`) and strictly separates bounded unrolling (`BOUNDED`) from unbounded `k`-induction (`PROVED`) and counterexample traces (`REFUTED`).

#### Exact Runnable Commands
```bash
./bin/noether run --cert /tmp/13_bmc.cert.json examples/13_bmc_protocol_and_lia_synth.noe
./bin/noether verify-cert /tmp/13_bmc.cert.json
# `prove` exits 1 cleanly (zero unproved VCs; overall_status is REFUTED):
./bin/noether prove --cert /tmp/13_bmc.prove.cert.json examples/13_bmc_protocol_and_lia_synth.noe
echo $?   # prints 1
./bin/noether verify-cert /tmp/13_bmc.prove.cert.json   # exits 0 (VALID)
```

#### Formal Artifacts & Kernel-Verified Certificates
1. **Part A — `mutex_buggy` (BMC, `k=6`) → `REFUTED`:** Check-then-act race violates mutual exclusion at step 1! Kernel verifies the concrete trace `step 0: {cs0: 0, cs1: 0}` → `step 1: {cs0: 1, cs1: 1}`.
2. **Part B — `mutex_fixed` (BMC, `k=6`) → `BOUNDED`:** Contains 1 RUP sub-proof (`bmc_base_4`) proving no violation within 6 steps—honestly staying `BOUNDED`, never promoted to unbounded `PROVED`.
3. **Part C — `mutex_fixed` (`k_induction`, `k=1`) → `PROVED`:** Contains **3 RUP sub-proofs** (`bmc_base_7: NOT(base_unsafe)`, `bmc_step_8: NOT(ind_step_unsafe)`, `bmc_safe_9: NOT(safety_violated_inductive)`), establishing unbounded safety!
4. **Part D.1 — LIA scheduling (`t2 <= 6`) → `PROVED`:** `SmtModel` witness `#{ "t0": 0, "t1": 2, "t2": 5 }`.
5. **Part D.2 — LIA scheduling (`t2 <= 4`) → `REFUTED`:** `SmtUnsat` with 1 `farkas` lemma + RUP trace.
6. **Part D.3 — LIA parity (`2x + 2y = 3` over $\mathbb{Z}$) → `REFUTED`:** Feasible over $\mathbb{Q}$, infeasible over $\mathbb{Z}$! `SmtUnsat` emits **3 kernel-verified lemmas (`cg_cut`, `cg_cut`, `farkas`)**:
   - CG cut 1 ($y = \tfrac{1}{2}$ on $2x + 2y \le 3$): $x + y \le \lfloor 3/2 \rfloor = 1$.
   - CG cut 2 ($y = \tfrac{1}{2}$ on $-2x - 2y \le -3$): $-x - y \le \lfloor -3/2 \rfloor = -2$.
   - Farkas ($y = [1, \tfrac{1}{2}]$ on $x+y \le 1$ and $-2x-2y \le -3$): $0 \le -\tfrac{1}{2} < 0$.
7. **Part D.4 — CEGIS-lite linear synthesis (`2x + 1`) → `BOUNDED`:** Converges in 3 iterations / 2 counterexamples to `#{ "p0": 2, "p1": 1 }` (`2*x + 1`). Because `exact_domain: false` checks only finite examples without an SMT equivalence proof, `SynthCert` honestly stays `BOUNDED`.

#### Actual Key Output Excerpt
```text
Part A — mutex_buggy (BMC, k=6):
  status: REFUTED | mode: bmc | bound: 6
  failing_step: 1 | trace_len: 7
  cert valid: true
Part B — mutex_fixed (BMC, k=6):
  status: BOUNDED | mode: bmc | bound: 6
  cert valid: true
Part C — mutex_fixed (k-induction, k=1):
  status: PROVED | mode: k_induction | bound: 1
  cert valid: true
Part D.1 — LIA scheduling (deadline t2 <= 6):
  sat: true | status: PROVED
  rat_env: #{ "t0": 0, "t1": 2, "t2": 5 }
  lemmas: 0 | cert valid: true
Part D.2 — LIA scheduling (deadline t2 <= 4):
  sat: false | status: REFUTED
  lemmas: 1 | rup_clauses: 1
  cert valid: true
Part D.3 — LIA parity (2*x + 2*y == 3 over Z):
  sat: false | status: REFUTED
  lemmas: 1 | rup_clauses: 1
  cert valid: true
Part D.4 — CEGIS-lite linear synthesis (target 2*x + 1):
  status: BOUNDED | candidate: 2*x + 1
  params: #{ "p0": 2, "p1": 1 }
  iterations: 3 | counterexamples: 2
  cert valid: true
VALID: /tmp/13_bmc.cert.json (REFUTED, 7 obligations, digest=6d5ade0767b4675e)
```

---

## 5. Measured Benchmarks (v2.0 VM vs Tree-Walker, Parallel Scaling & v1 Baseline)

**Environment:** `linux/amd64`, `Intel(R) Xeon(R) CPU @ 2.00GHz` (4 vCPUs), Go `CGO_ENABLED=0`. All timings below were freshly measured in this environment via subprocess-spawning Go benchmarks (each timing includes OS process startup, lexing, parsing, typechecking, and execution).

### 5.1 v2.0 Engine Comparison: Bytecode VM vs Reference Tree-Walker & Parallel Speedup

Measured via:
```bash
CGO_ENABLED=0 go test -bench='BenchmarkV2EngineComparison' -benchmem -benchtime=1x ./tests/...
```
Suite total: `33.824s`.

| Workload ([`tests/v2_diff_test.go`](../tests/v2_diff_test.go)) | `tree` (`ns/op`) | `tree` (`ms/run`) | `vm` (`ns/op`) | `vm` (`ms/run`) | VM Speedup (`tree / vm`) |
|---|---:|---:|---:|---:|---:|
| `tight_loop` (50k loop iters) | `223,447,275` | `223.4` | `27,536,426` | **`27.53`** | **`8.11×`** |
| `collatz` (`01_collatz_sieve.noe`) | `109,725,711` | `109.7` | `112,283,933` | `112.3` | `0.98×` *(native Go kernel)* |
| `kepler` (`04_kepler_symplectic.noe`) | `85,022,415` | `85.02` | `83,646,417` | `83.64` | `1.02×` *(native Go integrator)* |
| `ramsey_r33` (`06_ramsey_r33_rup.noe`) | `6,065,008` | `6.061` | `7,082,634` | `7.080` | `0.86×` *(tiny run; compile cost)* |
| `ns2d` (`11_navier_stokes_2d_vortex.noe`) | `1,095,299,279` | `1,095` | `975,743,262` | **`975.7`** | `1.12×` |
| `par_collatz_w1` (`w=1`, 2,000 nums) | `1,033,172,936` | `1,033` | `616,879,338` | **`616.9`** | **`1.67×`** |
| `par_collatz_w4` (`w=4`, 2,000 nums) | `813,629,173` | `813.6` | `448,334,183` | **`448.3`** | **`1.81×`** |

**Parallel scaling summary (`par_collatz`, `w=1` → `w=4`):**
- `tree` parallel speedup (`w=1` → `w=4`): **`1.27×`** (`1,033 ms` → `813.6 ms`)
- `vm` parallel speedup (`w=1` → `w=4`): **`1.38×`** (`616.9 ms` → `448.3 ms`)
- Combined **`vm` (`w=4`) vs `tree` (`w=1`)**: **`2.30×`** (`1,033 ms` → `448.3 ms`)

### 5.2 v1 Baseline Benchmarks on the v2.0 Binary (`defaultEngine = "vm"`)

Measured via:
```bash
CGO_ENABLED=0 go test -bench='^Benchmark(CollatzSieve|SOSAndQuinticRoot|KeplerSymplectic|RamseyR33RUP|RamseyVerifyCert)$' -benchmem -benchtime=1x ./tests/...
```
Suite total: `21.708s`.

| Benchmark ([`tests/bench_test.go`](../tests/bench_test.go)) | Target | `ns/op` | Wall Metric | Harness `B/op` | Harness `allocs/op` | Extra |
|---|---|---:|---:|---:|---:|---|
| `BenchmarkCollatzSieve-4` | `01_collatz_sieve.noe` | `103,825,929` | `103.8 ms/run` | `18,456` | `81` | — |
| `BenchmarkSOSAndQuinticRoot-4` | `02_sos_and_quintic_root.noe` | `8,030,560` | `8.027 ms/run` | `14,680` | `78` | — |
| `BenchmarkKeplerSymplectic-4` | `04_kepler_symplectic.noe` | `118,746,496` | `118.7 ms/run` | `17,592` | `79` | — |
| `BenchmarkRamseyR33RUP-4` | `06_ramsey_r33_rup.noe` | `12,468,891` | `12.47 ms/run` | `14,744` | `78` | — |
| `BenchmarkRamseyVerifyCert-4` | `verify-cert` on `06` cert | `6,095,337` | `6.092 ms/verify` | `14,536` | `78` | `8,750 cert_bytes` |

**Measurement caveats:**
1. **Single cold sample (`-benchtime=1x`):** Cloud VM CPU scheduling causes substantial single-shot variance (for instance, an earlier Wave 2B run on this same host measured `tight_loop` at `213.3 ms` tree vs `21.80 ms` vm = `9.78×`, `par_collatz_w4` vm at `354.4 ms` = `1.50×` over `w=1` and `2.80×` over tree `w=1`).
2. **Subprocess overhead & memory metrics:** Both harnesses spawn a fresh `./bin/noether` OS process per iteration (`exec.Command`), so `ms/run` and `ms/verify` include startup/parse/typecheck overhead, and `B/op` / `allocs/op` reflect only the Go test harness wrapper, **not** Noether's internal heap allocations.

---

## 6. Tamper-Testing Proof Certificates (`cert/v1` & `cert/v2`)

Noether's certificate verifier enforces **two independent layers** of defense:
1. **Integrity layer (`E_CERT_TAMPERED`):** SHA-256 digest verification over the canonicalized payload (`schema`, `lang`, `source_sha256`, `overall_status`, `obligations`, excluding `generated_at` and `kernel_digest_sha256`—see [`ComputeDigest`](../internal/kernel/verify.go#L192-L216)).
2. **Soundness layer (`E_CERT_INVALID`):** Even if an attacker **recomputes a completely valid canonical SHA-256 digest** after altering a proof, `internal/kernel` re-verifies every obligation from scratch using its isolated mathematical, SMT, ODE, and 148-LOC RUP checkers.

All tests below were executed live against `./bin/noether verify-cert --json` (every single one exits **`1`**):

### 6.1 `cert/v1` Integrity & RUP Forgery Tests

- **Bundled fixture [`testdata/fail/05_tampered_rup_cert.json`](../testdata/fail/05_tampered_rup_cert.json)** (bad digest `deadbeef...`, exit `1`):
```json
{
  "error": "error[E_CERT_TAMPERED]: digest mismatch: expected e4e5894d9f5cf21fc3dbadcfc5019f71a3cad52a7558aa198316be74f33f3b3e, got deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef (:0:0)",
  "valid": false
}
```
- **Drop `evidence.trace[0]` on `06_ramsey_r33_rup.noe` *with* forged valid digest** (exit `1`):
```json
{
  "error": "error[E_CERT_INVALID]: [unsat_2] RUP verification failed: rup: trace clause 1 is not RUP (:0:0)",
  "valid": false
}
```
- **Drop final empty clause `[]` on `06_ramsey_r33_rup.noe` *with* forged valid digest** (exit `1`):
```json
{
  "error": "error[E_CERT_INVALID]: [unsat_2] RUP verification failed: rup: trace ended without deriving empty clause (:0:0)",
  "valid": false
}
```

### 6.2 `cert/v2` Digest-Valid Forgery Fixtures (`testdata/fail/07, 08, 10`)

Each bundled `cert/v2` fixture carries a **valid canonical SHA-256 digest**, bypassing Layer 1 completely so Layer 2 (`E_CERT_INVALID`) catches the mathematical forgery directly:

- **[`testdata/fail/07_tampered_grobner_cert.json`](../testdata/fail/07_tampered_grobner_cert.json)** (wrong cofactor `x - y` instead of `x + y` for $x^2 - y^2 \in \langle x - y \rangle$, exit `1`):
```json
{
  "error": "error[E_CERT_INVALID]: [grobner_ideal_tampered_1] GrobnerIdeal identity failed: target - Σ cofactors[j]*gens[j] != 0 (:0:0)",
  "valid": false
}
```
- **[`testdata/fail/08_forged_smt_farkas_cert.json`](../testdata/fail/08_forged_smt_farkas_cert.json)** (forged dual weights `farkas_y: ["2", "1"]` failing $y^\top A = 0$, exit `1`):
```json
{
  "error": "error[E_CERT_INVALID]: [smt_farkas_forged_1] SmtUnsat lemma 0 (farkas): y^T A[0] = 1 != 0 (:0:0)",
  "valid": false
}
```
- **[`testdata/fail/10_bad_ode_enclosure_cert.json`](../testdata/fail/10_bad_ode_enclosure_cert.json)** (over-narrow `y_out` failing to enclose the kernel's recomputed Taylor bound for $y'=y, y(0)=1$ on $[0, \frac{1}{4}]$, exit `1`):
```json
{
  "error": "error[E_CERT_INVALID]: [ode_enclosure_bad_1] OdeEnclosure step 0 y_out for y does not enclose Taylor bound [1.284025065104167,1.284029134114583] (:0:0)",
  "valid": false
}
```

---

## 7. Future Directions — Beyond Noether v2.0

> **Note:** Everything in this section is a *future, unimplemented* research direction—not a current capability of Noether v2.0.

- **DRAT deletion proofs & symmetry-breaking certificates:** `09_ramsey_r34_schur_parallel.noe` already proves $R(3,4) = 9$ and $S(3) = 13$ with raw RUP traces (~3.28 MB for $K_9$). Scaling to $R(4,4) = 18$ or larger Schur instances requires DRAT (clause deletion) support inside the minimal TCB checker plus certified lex-leader symmetry-breaking predicates.
- **Pocklington / ECPP primality certificates beyond $2^{64}$:** Extending `prime_cert` with elliptic-curve primality proving (Atkin–Morain ECPP) so large primes like $M_{89}$ can graduate from BPSW `PROBABILISTIC_PRIME` (`UNKNOWN`) to compact, independently verifiable `PROVED_PRIME` certificates without factoring $n - 1$.
- **Quantified array-element Hoare postconditions:** Demo 07 now closes 9/9 intra-procedural `LinArith` obligations (bounds safety, inductive invariant preservation, termination). Extending the verifier with quantified array axioms and automatic `sorted(a)` propagation would allow full functional correctness (`ensures res == -1 ==> forall i. a[i] != target`) and eliminate caller-side `RuntimeCheck` guards.
- **Taylor-model / higher-order validated ODE & PDE enclosures:** Generalizing `ode_enclose` from interval Taylor methods to Taylor models (reducing the wrapping effect over long integrations such as 100-orbit Kepler) and eventually producing `CERTIFIED` enclosures for 1D PDEs alongside `float64` `PdeMonitor` (`CHECKED`) runs.
- **Proof-producing CEGIS via SMT equivalence closure:** Upgrading Demo 13's `exact_domain: false` linear synthesis from finite-example `BOUNDED` status to SMT-closed `PROVED` synthesis certificates over unbounded integer domains.
- **Verified certificates for `prime_gaps`:** Emitting compact segmented-sieve proof certificates for prime-gap records like `max_gap = 72` on $[2, 10^5]$.
