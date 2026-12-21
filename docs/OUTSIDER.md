# Checking a Noether discovery without joining the project

This page is for a researcher who did not build Noether. It explains how to recheck the stored certificates and how to run the same search on another equation. It does not record any outside discovery. None has been submitted here.

## Recheck the stored certificates

```bash
./scripts/outsider_recheck.sh
```

That one command builds `bin/noether-verify` if it is missing, checks that [`discoveries/autonomous/literature.json`](../discoveries/autonomous/literature.json) agrees with the stored campaign thresholds, runs [`scripts/check_autonomous_proofs.sh`](../scripts/check_autonomous_proofs.sh), and then runs [`scripts/check_distinct_rado.sh`](../scripts/check_distinct_rado.sh). The second checker rebuilds each stored formula from the equation `x + 2y = kz` and checks the interval coloring of `{1..785}`. The certificate script checks file digests, asks `bin/noether-verify` to accept each stored model or DRAT proof, and asks `scripts/rado_witness` to confirm that each stored coloring has no monochromatic pairwise-distinct solution. It also runs `scripts/valuation_coloring`, which checks the published valuation hypothesis for `x + 2y = kz` when `v_2(k) ≡ 2 (mod 3)` and scans that coloring on a finite interval. It then runs `scripts/lemma_coloring` for `k = 9` through `24`, which checks the hypothesis of Chang, De Loera, and Wesley, Lemma 3.1, and scans that coloring. If `drat-trim` is installed, the same script also requires that external checker to print `s VERIFIED`.

The mathematical claims are in [`discoveries/autonomous/RESULTS.md`](../discoveries/autonomous/RESULTS.md). The literature dossier is in [`discoveries/autonomous/LITERATURE.md`](../discoveries/autonomous/LITERATURE.md). The manuscript draft is [`paper/distinct_rado_x2y.md`](../paper/distinct_rado_x2y.md). A pinned certificate commit is recorded in [`research/RELEASE.md`](../research/RELEASE.md). The infinite cases for `x + 2y = kz` with `v_2(k) ≡ 2 (mod 3)` follow from the published valuation lemma, rechecked here as a coloring hypothesis and a finite scan. The infinite cases for every integer `k ≥ 9` follow from Lemma 3.1 of the same paper, rechecked here for `k = 9` through `24`. Rechecking the certificates does not close Levels 3, 4, or 5.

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
