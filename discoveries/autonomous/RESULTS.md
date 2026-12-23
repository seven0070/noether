# Autonomous distinct-variable campaign

This note records one repeated, checker-gated search. It does not claim that any value is a first discovery, and it does not replace [`../RESULTS.md`](../RESULTS.md).

The search is [`scripts/autonomous_discover.sh`](../../scripts/autonomous_discover.sh). It proposes an equation, probes bounds with `bin/noether`, and keeps a lesson only after `bin/noether-verify` and `scripts/rado_witness` accept the artifact. Two runs on 2026-12-21 produced the same thresholds. The machine record is [`results.json`](results.json). Stored certificates are listed in [`manifest.json`](manifest.json) and rechecked by [`scripts/check_autonomous_proofs.sh`](../../scripts/check_autonomous_proofs.sh). The one-command outsider path is [`scripts/outsider_recheck.sh`](../../scripts/outsider_recheck.sh). The literature dossier is [`LITERATURE.md`](LITERATURE.md).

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

The search was not given these thresholds. The family search limit is 800.

| k | Checked result | SAT witness | UNSAT proof |
| ---: | --- | ---: | ---: |
| 1 | exact 58 | 57 | 58 |
| 2 | exact 24 | 23 | 24 |
| 3 | exact 29 | 28 | 29 |
| 4 | infinite | 800 | published valuation coloring |
| 5 | exact 85 | 84 | 85 |
| 6 | exact 88 | 87 | 88 |
| 7 | exact 183 | 182 | 183 |
| 8 | exact 786 | 785 | 786 |
| `k ≥ 9` | infinite | published Lemma 3.1 coloring | published lemma |

Values 24 and 29 for `k = 2` and `k = 3` were already in the earlier Noether grid. Value 58 was rechecked earlier. Values 85, 88, 183, and 786 are additional certified computations from this campaign.

On the stored proofs, `drat-trim` printed `s VERIFIED` for the UNSAT sides 24, 29, 58, 85, 88, 183, and 786. A later recheck with `drat-trim` at commit `2e3b2dc` and `cake_lpr` at tag `cake_lpr/v1.0.0` accepted the same seven proofs: `drat-trim` printed `s VERIFIED`, and `cake_lpr` printed `s VERIFIED UNSAT` after `drat-trim -L` wrote the LRAT file. [`scripts/recheck_external_proofs.sh`](../../scripts/recheck_external_proofs.sh) repeats that check. Those checkers did not produce the proofs. The pass is not a novelty claim.

The finite search found a checked coloring of `{1..800}` for `k = 4`, so that search alone gives only the lower bound 801. The same run also checked the published 3-coloring `χ(n) = v_2(n) mod 3`: the coefficient valuations of `1`, `2`, and `4` are `0`, `1`, and `2`, and a scan through 800 found no monochromatic solution. Chang, De Loera, and Wesley, Example 3.3 and Lemma 3.4, prove that this coloring has no monochromatic solution of `x + 2y = 4z` on the positive integers. Their Table 6 records the ordinary value `R_3(x + 2y = 4z) = ∞`. A coloring that avoids every monochromatic solution also avoids every pairwise-distinct monochromatic solution, so the distinct-variable threshold is infinite as well. The finite scan is a consistency check. The infinite conclusion rests on the published lemma.

The same lemma applies whenever `v_2(k) ≡ 2 (mod 3)`, because the coefficient valuations of `1`, `2`, and `k` are then pairwise distinct modulo 3. The checker rechecked that hypothesis, and a scan through 4000, for `k = 4, 12, 20, 28, 32, 36`. For each of those equations the ordinary 3-color threshold is infinite by Lemma 3.4, and the distinct-variable threshold is infinite for the same reason. These infinite cases are applications of the published lemma. They are not new theorems.

A second published coloring covers every integer `k ≥ 9`. Chang, De Loera, and Wesley, Lemma 3.1 condition (ii), say that `a x + b y = c z` is not 3-regular when `a + b ≤ sqrt(a c)`. For `x + 2y = k z` that inequality is `3 ≤ sqrt(k)`, which holds for every integer `k ≥ 9`. The proof of their Theorem 1.7 records the same inequality. The lemma's coloring is `χ(n) = ceil(log_d n) mod 3` with `d = 1/sqrt(k)`. [`scripts/lemma_coloring`](../../scripts/lemma_coloring/main.go) checks the hypothesis with integer arithmetic and scans that coloring. Scans through 4000 found no monochromatic solution for `k = 9` through `24`, and for `k = 100`. The hypothesis fails at `k = 8`, where the campaign already certified the finite threshold 786. A coloring that avoids every monochromatic solution also avoids every pairwise-distinct monochromatic solution, so the distinct-variable threshold is infinite for every integer `k ≥ 9`. The finite scans are consistency checks. The infinite conclusion rests on the published lemma. These cases are applications of that lemma. They are not new theorems.

## Checker-gated research loop

[`scripts/research_loop.sh`](../../scripts/research_loop.sh) follows the keep-or-discard rule used by checker-driven search: a fixed evaluator decides, and an unchecked proposal is discarded. The loop rechecks the stored family certificates, discards the proposal that `k = 8` is infinite by Lemma 3.1, and proposes `k = 9` through `24`. It keeps a proposal only after `scripts/lemma_coloring` accepts the hypothesis and the finite scan. Two runs on 2026-12-21 kept the same 24 results. The machine record is [`research_loop.json`](research_loop.json).

The loop again withdrew the monotonicity conjecture, because the checked value 24 at `k = 2` is smaller than the checked value 58 at `k = 1`. The proposal that every checked `k` from 9 through 24 is infinite survived those checks. The infinite conclusion still rests on the published lemma.

## Ordinary lower bounds

A distinct-variable threshold is at least the ordinary threshold for the same equation and the same number of colors, because every distinct solution is a solution. The checked distinct values satisfy that comparison:

| k | Distinct checked value | Ordinary comparison | Source |
| ---: | ---: | --- | --- |
| 1 | 58 | 43 | Chang, De Loera, Wesley, Table 3 |
| 2 | 24 | 14 | Chang, De Loera, Wesley, Table 4 |
| 3 | 29 | 1 | Chang, De Loera, Wesley, Table 5 |
| 4 | infinite | infinite | Chang, De Loera, Wesley, Table 6 and Example 3.3 |
| 5 | 85 | 45 | Chang, De Loera, Wesley, Table 7 |
| 6 | 88 | 40 | Chang, De Loera, Wesley, Table 8 |
| 7 | 183 | 171 | Sario, 2026, Table 1, listed as `2x + y = 7z` |
| 8 | 786 | 422, locally certified | Chang tables stop at coefficient 6; Sario Table 1 does not list `2x + y = 8z` |
| `k ≥ 9` | infinite | infinite | Chang, De Loera, Wesley, Lemma 3.1(ii), because `3 ≤ sqrt(k)` |

Sources:

- Yuan Chang, Jesús A. De Loera, and William J. Wesley, *Rado Numbers and SAT Computations*, ISSAC 2022, arXiv:[2210.03262](https://arxiv.org/abs/2210.03262). The tables give ordinary 3-color Rado numbers, with variables not required to be distinct.
- Lou Jean Philippe Sario, *Three-colour Rado numbers for ax + by = cz with three distinct coefficients*, Version 3.1, November 2026, DOI [10.5281/zenodo.24497791](https://doi.org/10.5281/zenodo.24497791). Table 1 certifies ordinary values. The note states that swapping the coefficients of `x` and `y` leaves the equation unchanged.

The ordinary comparison for `k = 8` is a local computation, recorded in [`ordinary_k8.json`](ordinary_k8.json). Two runs agreed: a checked coloring of `{1..421}` avoids every monochromatic solution of `x + 2y = 8z`, including solutions with repeated variables, and the formula at `n = 422` is unsatisfiable. `bin/noether-verify` accepted the model and the DRAT proof. `scripts/rado_witness --distinct=false` accepted the coloring. `drat-trim` printed `s VERIFIED`, and `cake_lpr` printed `s VERIFIED UNSAT`. The ordinary threshold is therefore 422, and 422 is less than the distinct-variable value 786. The checked tables above do not publish this ordinary value. The local computation is a lower comparison for 786. It is not a priority claim.

## Withdrawn conjecture

After the exact family values were known, the program proposed that each later exact threshold is at least the previous one. The checked value 24 at `k = 2` is smaller than the checked value 58 at `k = 1`, so the conjecture was withdrawn. The counterexample is the checked threshold, not the proposal.

## Literature status

A search on 2026-12-21 did not find published 3-color distinct-variable values for `x + 2y = kz` with `k = 1, 2, 3, 5, 6, 7, 8`. That search was not exhaustive. The per-candidate record is [`LITERATURE.md`](LITERATURE.md). A later screen of the 2026 research-paper index, recorded in [`docs/PAPER_INDEX_SCREEN.md`](../../docs/PAPER_INDEX_SCREEN.md), again did not find those distinct values. That screen was not exhaustive either. Towell's 2026 notes compute 2-color values of this family for odd `k ≥ 13`, and 3-color values for the different family `x + y = kz`. His October 2026 packet, DOI [10.5281/zenodo.23497759](https://doi.org/10.5281/zenodo.23497759), studies the 2-color distinct conjecture for this family and says exact novelty remains unresolved. OEIS [A083074](https://oeis.org/A083074) records the ordinary 3-color values, with variables not required to be distinct: the entry says `x`, `y`, and `z` need not be distinct, and the term for `x + 2y = z` is 43. Khamseh and Safareh, arXiv:[2611.01714](https://arxiv.org/abs/2611.01714), prove that ordinary formula and say it was already known. The ordinary comparisons above give lower bounds only. No priority claim is made for 58, 24, 29, 85, 88, 183, 786, or the locally certified ordinary value 422. The infinite distinct-variable conclusions for `k = 4` and for every integer `k ≥ 9` follow from the published ordinary lemmas. No independent mathematician has confirmed novelty, so Level 3 remains open.

## How to repeat

```bash
./scripts/outsider_recheck.sh
make build
./scripts/autonomous_discover.sh
./scripts/check_autonomous_proofs.sh
./scripts/research_loop.sh
# ordinary comparison for k=8 is included in the stored-certificate check
for k in 4 12 20 28 32 36; do
  go run ./scripts/valuation_coloring --colors=3 --a=1 --b=2 --c="$k" --prime=2 --n=4000
done
for k in 9 10 16 24 100; do
  go run ./scripts/lemma_coloring --k="$k" --n=4000
done
# optional external UNSAT checker:
# DRAT_TRIM=/path/to/drat-trim ./scripts/check_autonomous_proofs.sh
# DRAT_TRIM=/path/to/drat-trim CAKE_LPR=/path/to/cake_lpr ./scripts/recheck_external_proofs.sh
```
