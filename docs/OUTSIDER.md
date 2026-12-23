# Checking a Noether discovery without joining the project

This page is for a researcher who did not build Noether. It explains how to recheck the stored certificates and how to run the same search on another equation. It does not record any outside discovery. None has been submitted here.

## Recheck the stored certificates

```bash
./scripts/outsider_recheck.sh
```

That one command builds `bin/noether-verify` if it is missing, checks that [`discoveries/autonomous/literature.json`](../discoveries/autonomous/literature.json) agrees with the stored campaign thresholds, runs [`scripts/check_autonomous_proofs.sh`](../scripts/check_autonomous_proofs.sh), and then runs [`scripts/check_distinct_rado.sh`](../scripts/check_distinct_rado.sh). The second checker rebuilds each stored formula from the equation `x + 2y = kz` and checks the interval coloring of `{1..785}`. The certificate script checks file digests, asks `bin/noether-verify` to accept each stored model or DRAT proof, and asks `scripts/rado_witness` to confirm that each stored distinct-variable coloring has no monochromatic pairwise-distinct solution. The same certificate script also checks the ordinary 3-color pair for `x + 2y = 8z`: a coloring of `{1..421}` with `--distinct=false`, and an UNSAT proof at `n = 422`. It also runs `scripts/valuation_coloring`, which checks the published valuation hypothesis for `x + 2y = kz` when `v_2(k) ≡ 2 (mod 3)` and scans that coloring on a finite interval. It then runs `scripts/lemma_coloring` for `k = 9` through `24`, which checks the hypothesis of Chang, De Loera, and Wesley, Lemma 3.1, and scans that coloring. If `drat-trim` is installed, the same script also requires that external checker to print `s VERIFIED`.

The mathematical claims are in [`discoveries/autonomous/RESULTS.md`](../discoveries/autonomous/RESULTS.md). The literature dossier is in [`discoveries/autonomous/LITERATURE.md`](../discoveries/autonomous/LITERATURE.md). The manuscript draft is [`paper/distinct_rado_x2y.md`](../paper/distinct_rado_x2y.md). A pinned certificate commit is recorded in [`research/RELEASE.md`](../research/RELEASE.md). The infinite cases for `x + 2y = kz` with `v_2(k) ≡ 2 (mod 3)` follow from the published valuation lemma, rechecked here as a coloring hypothesis and a finite scan. The infinite cases for every integer `k ≥ 9` follow from Lemma 3.1 of the same paper, rechecked here for `k = 9` through `24`. Rechecking the certificates does not close Levels 3, 4, or 5.

## Recheck the UNSAT proofs with outside checkers

`drat-trim` and `cake_lpr` are separate programs. They read the stored DIMACS formula and the stored proof. They do not run the Noether solver. `cake_lpr` checks LRAT, so `drat-trim` first writes that file with `-L`.

```bash
# drat-trim, commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
# cake_lpr, tag cake_lpr/v1.0.0, commit 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2
DRAT_TRIM=/path/to/drat-trim CAKE_LPR=/path/to/cake_lpr ./scripts/recheck_external_proofs.sh
```

The script checks the eight stored UNSAT sides: 58, 24, 29, 85, 88, 183, 786, and the ordinary side 422. `drat-trim` must print a line `s VERIFIED` and exit 0. `cake_lpr` must print a line `s VERIFIED UNSAT`. This `cake_lpr` build can exit 0 after a failed check and write `Checking failed` to standard error, so the script treats that line as a rejection even when the exit status is 0. The SAT sides stay with `noether-verify` and `scripts/rado_witness`, because these two checkers decide unsatisfiability.

A pass means those checkers accepted the stored proofs. It does not say the threshold was previously unknown, and it does not replace confirmation by a mathematician who did not produce the certificates.

## Repeat the search

```bash
make build
./scripts/autonomous_discover.sh
```

The campaign proposes equations, raises a bound after each checked coloring, and stops a bound only after a checked UNSAT proof. Two runs must agree. A lesson is kept only when the checker accepts it.

```bash
./scripts/research_loop.sh
```

The research loop rechecks the stored family certificates, discards a proposal the checker rejects, and keeps a later infinite case only after the Lemma 3.1 coloring check accepts it.

## Try another equation

The encoder accepts `a*x + b*y + d = c*z`. One bound can be exported and checked directly:

```bash
./bin/noether export-cnf --kind=rado --n=57 --colors=3 --a=1 --b=2 --c=1 --d=0 --distinct --out=/tmp/rado.cnf
./bin/noether solve-dimacs --mode=v3 --model=/tmp/rado.model.json --drat=/tmp/rado.drat --json /tmp/rado.cnf
./bin/noether-verify --dimacs /tmp/rado.cnf --model /tmp/rado.model.json
go run ./scripts/rado_witness --n=57 --colors=3 --a=1 --b=2 --c=1 --d=0 --distinct=true --model=/tmp/rado.model.json
```

A SAT result needs the model check and the witness check. An UNSAT result needs the DRAT check. Solver output alone is not a verdict.

## What would count as outside use

An outside discovery would be a result obtained by someone who did not build Noether, with certificates that another checker accepts. Publishing that result, or sending the certificate record, is what would change the adoption status in [`MATURITY.md`](MATURITY.md).
