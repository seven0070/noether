# Autonomous distinct-variable campaign

This note records one repeated, checker-gated search. It does not claim that any value is a first discovery, and it does not replace [`../RESULTS.md`](../RESULTS.md).

The search is [`scripts/autonomous_discover.sh`](../../scripts/autonomous_discover.sh). It proposes an equation, probes bounds with `bin/noether`, and keeps a lesson only after `bin/noether-verify` and `scripts/rado_witness` accept the artifact. Two runs on 2026-12-21 produced the same thresholds. The machine record is [`results.json`](results.json). Stored certificates are listed in [`manifest.json`](manifest.json) and rechecked by [`scripts/check_autonomous_proofs.sh`](../../scripts/check_autonomous_proofs.sh).

`R(L, r; distinct)` below means the least `N` such that every `r`-coloring of `{1..N}` contains a monochromatic solution of `L` with pairwise distinct variables.

## Literature anchors

These values were rediscovered by the search and match published results. They are checks of the pipeline.

| Equation | Colors | Checked threshold | Published comparison |
| --- | ---: | ---: | --- |
| `x + 2y = z` | 2 | 15 | Towell, April 2026, lists the same equation as `2x + y = z` with value 15 |
| `x + y = z` | 3 | 24 | `WS(3) + 1`, with `WS(3) = 23` |
| `x + y = 2z` | 3 | 27 | van der Waerden number `W(3; 3)` |
| `x + y = 3z` | 3 | 99 | Towell, 2026, reports 99 |

Sources:

- Alexander Towell, *Rado numbers for x + y = kz: computation, closed-form formula, and complete proof*, April 2026. Table 3 lists `2x + y = z` with 2-color distinct value 15. The paper also lists `R(x + y = 3z, 3) = 99`.
- Alexander Towell, *Distinct-Variable Rado Numbers Across Multiple Equation Families*, 2026, DOI [10.5281/zenodo.19212447](https://doi.org/10.5281/zenodo.19212447). Table 7 lists the 3-color distinct values 24, 27, and 99 for `x + y = kz`.

## Family search for `x + 2y = kz`

The search was not given these thresholds.

| k | Checked result | SAT witness | UNSAT proof |
| ---: | --- | ---: | ---: |
| 1 | exact 58 | 57 | 58 |
| 2 | exact 24 | 23 | 24 |
| 3 | exact 29 | 28 | 29 |
| 4 | lower bound 221 | 220 | search stopped at the limit 220 |
| 5 | exact 85 | 84 | 85 |
| 6 | exact 88 | 87 | 88 |
| 7 | exact 183 | 182 | 183 |
| 8 | lower bound 221 | 220 | search stopped at the limit 220 |

Values 24 and 29 for `k = 2` and `k = 3` were already in the earlier Noether grid. Value 58 was rechecked earlier. Values 85, 88, and 183 are additional certified computations from this campaign.

On the stored proofs, `drat-trim` printed `s VERIFIED` for the UNSAT sides 24, 29, 58, 85, 88, and 183.

## Withdrawn conjecture

After the exact family values were known, the program proposed that each later exact threshold is at least the previous one. The checked value 24 at `k = 2` is smaller than the checked value 58 at `k = 1`, so the conjecture was withdrawn. The counterexample is the checked threshold, not the proposal.

## Literature status

A search on 2026-12-21 did not find published 3-color distinct-variable values for `x + 2y = kz`. That search was not exhaustive. Towell's 2026 note computes 2-color values of this family for odd `k ≥ 13`, and 3-color values for the different family `x + y = kz`. No priority claim is made for 58, 85, 88, or 183.

The lower bounds for `k = 4` and `k = 8` show only that a valid coloring exists on `{1..220}`. They do not decide whether those thresholds are finite.

## How to repeat

```bash
make build
./scripts/autonomous_discover.sh
./scripts/check_autonomous_proofs.sh
# optional external UNSAT checker:
# DRAT_TRIM=/path/to/drat-trim ./scripts/check_autonomous_proofs.sh
```
