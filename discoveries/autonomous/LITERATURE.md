# Literature dossier for 3-color distinct-variable `x + 2y = kz`

This note records a literature check of the certified campaign values. It does not claim that any finite value is a first discovery. The machine record is [`literature.json`](literature.json). The certificates remain in [`RESULTS.md`](RESULTS.md) and are rechecked by [`scripts/outsider_recheck.sh`](../../scripts/outsider_recheck.sh).

`R(L, 3; distinct)` below means the least `N` such that every 3-coloring of `{1..N}` contains a monochromatic solution of `L` with pairwise distinct variables. An ordinary 3-color Rado number allows repeated variables. Every distinct solution is a solution, so a finite distinct-variable threshold is at least the ordinary threshold for the same equation.

## Search scope

The search date is 2026-12-21. The search was not exhaustive. GitHub code search of `queelius/open-problems` was not available. No independent mathematician has confirmed novelty. A missing match in the checked sources is not a priority claim.

Checked sources:

- Yuan Chang, Jesús A. De Loera, and William J. Wesley, *Rado Numbers and SAT Computations*, ISSAC 2022, arXiv:[2210.03262](https://arxiv.org/abs/2210.03262). Tables 3 through 8 give ordinary 3-color values for coefficients up to 6. Lemma 3.1 and Lemma 3.4 give ordinary infiniteness criteria. Variables need not be distinct.
- Lou Jean Philippe Sario, *Three-colour Rado numbers for ax + by = cz with three distinct coefficients*, Version 3.1, November 2026, DOI [10.5281/zenodo.24497791](https://doi.org/10.5281/zenodo.24497791). Table 1 gives ordinary 3-color values. The note states that `x`, `y`, and `z` need not be distinct, and that swapping the coefficients of `x` and `y` leaves the equation unchanged.
- Alexander Towell, *Distinct-Variable Rado Numbers Across Multiple Equation Families*, Version 2, June 2026, DOI [10.5281/zenodo.20636179](https://doi.org/10.5281/zenodo.20636179). Section 3.1 tabulates 2-color distinct-variable values of `x + 2y = kz` for odd `k = 13` through `49`. Section 6 tabulates 3-color distinct-variable values only for the different family `x + y = kz`.
- Alexander Towell, *Rado numbers for x + y = kz: computation, closed-form formula, and complete proof*, April 2026, DOI [10.5281/zenodo.19372727](https://doi.org/10.5281/zenodo.19372727). Table 3 lists the 2-color distinct-variable values `2x + y = z = 15` and `2x + y = 3z = 13`. The 3-color distinct-variable values in that paper are `x + y = z = 14` and `x + y = 3z = 99`.
- Alexander Richard Towell, *Verified partial results and reproducible certificates for distinct Rado numbers of x+2y=kz*, 21 October 2026, DOI [10.5281/zenodo.23497759](https://doi.org/10.5281/zenodo.23497759). The packet studies the 2-color distinct-variable conjecture for odd `k ≥ 11`. The note states that the uniform upper bound remains open.
- OEIS [A394445](https://oeis.org/A394445) lists 2-color distinct-variable values for `x + y = n z`, not for `x + 2y = kz`.
- arXiv:[2611.01714](https://arxiv.org/abs/2611.01714) records the ordinary 3-color value `43` for `x + 2y = z`, with variables not required to be distinct.
- MathWorld, [Rado Number](https://mathworld.wolfram.com/RadoNumber.html), defines the ordinary Rado number and allows repeated values.

## Per-candidate record

| k | Certified campaign result | Ordinary published comparison | 3-color distinct-variable literature | Status |
| ---: | --- | --- | --- | --- |
| 1 | exact 58 | 43, Chang Table 3; also arXiv:2611.01714 | not found in the checked sources | certified candidate, novelty unconfirmed |
| 2 | exact 24 | 14, Chang Table 4 | not found in the checked sources | certified candidate, novelty unconfirmed |
| 3 | exact 29 | 1, Chang Table 5 | not found in the checked sources | certified candidate, novelty unconfirmed |
| 4 | infinite | infinite, Chang Table 6 and Example 3.3 | follows from the published ordinary lemma | published-lemma application |
| 5 | exact 85 | 45, Chang Table 7 | not found in the checked sources | certified candidate, novelty unconfirmed |
| 6 | exact 88 | 40, Chang Table 8 | not found in the checked sources | certified candidate, novelty unconfirmed |
| 7 | exact 183 | 171, Sario Table 1, listed as `2x + y = 7z` | not found in the checked sources | certified candidate, novelty unconfirmed |
| 8 | exact 786 | 422, locally certified; not in the checked tables | not found in the checked sources | certified candidate, novelty unconfirmed |
| `k ≥ 9` | infinite | infinite, Chang Lemma 3.1(ii) | follows from the published ordinary lemma | published-lemma application |

The finite certified values satisfy the ordinary lower-bound comparison: 58 ≥ 43, 24 ≥ 14, 29 ≥ 1, 85 ≥ 45, 88 ≥ 40, 183 ≥ 171, and 786 ≥ 422. For `k = 3`, the ordinary value 1 is the non-distinct solution `x = y = z = 1`. That comparison is weak and remains valid. The ordinary value 422 for `k = 8` is a local certified computation in [`ordinary_k8.json`](ordinary_k8.json). It is not a published table entry.

Towell's 2-color distinct-variable values `15` for `2x + y = z` and `13` for `2x + y = 3z` are different problems. They do not determine the 3-color distinct-variable thresholds.

Chang's tables stop at coefficient 6. Sario's Table 1 does not list `2x + y = 8z`. No ordinary 3-color value for `k = 8` was taken from those tables. The later local certificate for ordinary 422 is recorded separately and is not treated as a published source.

## Infinite cases

For `k = 4`, Chang, De Loera, and Wesley prove that the ordinary 3-color threshold is infinite. A coloring that avoids every monochromatic solution also avoids every pairwise-distinct monochromatic solution, so the distinct-variable threshold is infinite for the same reason. The same published valuation argument applies whenever `v_2(k) ≡ 2 (mod 3)`.

For every integer `k ≥ 9`, Lemma 3.1 condition (ii) gives an ordinary 3-coloring with no monochromatic solution of `x + 2y = kz`, because `3 ≤ sqrt(k)`. The distinct-variable threshold is infinite for the same reason. The local coloring scans in [`RESULTS.md`](RESULTS.md) are consistency checks. These infinite cases are applications of published lemmas. They are not new theorems.

The Lemma 3.1 hypothesis fails at `k = 8`. The campaign certified the finite threshold 786 for that equation.

## What this dossier does not close

Level 3 needs a previously unsolved problem, a novelty check, and confirmation by independent mathematicians. This dossier is a bounded literature check. It is not that confirmation. Levels 3, 4, and 5 remain open. See [`docs/MATURITY.md`](../../docs/MATURITY.md).

## How to recheck

```bash
./scripts/outsider_recheck.sh
```

The script builds the verifier if needed, checks that this dossier agrees with the stored campaign thresholds, and rechecks the stored certificates. It then runs [`scripts/check_distinct_rado.sh`](../../scripts/check_distinct_rado.sh), which rebuilds the formulas from the equation. It does not rerun the search. The manuscript draft is [`paper/distinct_rado_x2y.md`](../../paper/distinct_rado_x2y.md).
