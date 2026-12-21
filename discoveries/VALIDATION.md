# Independent validation note

This note records one rechecked exactness pair and one literature correction. It does not replace [`RESULTS.md`](RESULTS.md). The stored `results.json` digests are unchanged.

## Rechecked pair

Equation: `x + 2y = z`, three colors, `x`, `y`, and `z` pairwise distinct.

| Side | Artifact | Check performed on 2026-12-21 |
| --- | --- | --- |
| Lower bound | `proofs/track_a/wr3_1_2_1_n57.model.json` | `bin/noether-verify` accepted the certificate and the DIMACS model. `scripts/rado_witness` decoded the coloring and found **0** monochromatic pairwise-distinct solutions on `{1..57}`. |
| Upper bound | `proofs/track_a/wr3_1_2_1_n58.drat` | `bin/noether-verify` accepted the certificate and the DRAT proof (`UNSAT`, 174 vars, 2611 clauses, 4972 RUP steps). `drat-trim` separately printed `s VERIFIED` on the same CNF and DRAT files. |

The pair was also recomputed from a fresh `export-cnf` / `solve-dimacs` run. The clause bodies of the fresh CNF files matched the stored CNF files. The fresh coloring again had 0 monochromatic pairwise-distinct solutions, and the fresh DRAT proof verified.

Conclusion of the recheck: the least `N` such that every 3-coloring of `{1..N}` has a monochromatic pairwise-distinct solution of `x + 2y = z` is **58**. A witness exists at 57, and none exists at 58.

## Literature status of that pair

This is a certified computational result. It is not claimed as a confirmed first discovery.

- The ordinary 3-color Rado number for `x + 2y = z`, where variables need not be distinct, is the published value **43**. That is a different definition.
- A search on 2026-12-21 did not find a published distinct-variable value **58** for this equation and three colors. That search was not exhaustive. The later family dossier is [`autonomous/LITERATURE.md`](autonomous/LITERATURE.md).
- `results.json` therefore keeps `literature_status: "newly-certified-grid-entry"` for this pair.

## Literature correction for Track B

Boza, Marín, Revuelta, and Sanz proved that the 3-color weak Rado number of `x1 + x2 + c = x3`, with `x1 ≠ x2`, equals `13c + 22` for every integer `c > 0`:

- Electronic Notes in Discrete Mathematics 54 (2016), 241–245. DOI [10.1016/j.endm.2016.09.042](https://doi.org/10.1016/j.endm.2016.09.042)
- Experimental Mathematics 28 (2019), no. 2, 194–208. DOI [10.1080/10586458.2017.1382403](https://doi.org/10.1080/10586458.2017.1382403)

For positive integers and `c ≥ 0`, `x + y + c = z` with `x ≠ y` already forces `z` to differ from both `x` and `y`, because `z = x + y + c` is strictly larger than each summand. Noether's pairwise-distinct encoding and the published weak condition therefore describe the same solutions for Track B with `c ≥ 0`.

Noether's certified instances for `c = 1..10` match that theorem: SAT at `13c + 21` and UNSAT at `13c + 22`. Those instances are independent computational checks of published values. They are not a new general theorem, and Noether does not reprove the theorem for every `c > 0`.

The formula does not apply to `c = 0`, where the weak Schur threshold remains `WS(3) = 23` and the forcing integer is 24. Negative shifts `c = -4..-1` are outside the published `c > 0` theorem. Their stored values stay `newly-certified-grid-entry`, with no priority claim.

## How to repeat the pair check

```bash
make build
./scripts/validate_discovery_pair.sh
# optional external UNSAT checker:
# DRAT_TRIM=/path/to/drat-trim ./scripts/validate_discovery_pair.sh
```
