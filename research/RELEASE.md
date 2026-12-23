# Pinned evidence for reviewers

Reviewers should use a commit hash. Branch names move.

## Certificate commit

The stored models, DIMACS formulas, and DRAT proofs for the 3-color distinct-variable family `x + 2y = kz` are present at

`6d81be9b744e8c7479e30e3786e4afe9b68086d9`

That commit also contains the literature dossier and the one-command outsider recheck.

## What a reviewer can recheck

```bash
git checkout 6d81be9b744e8c7479e30e3786e4afe9b68086d9
./scripts/outsider_recheck.sh
```

The independent encoding check and the interval-coloring check were added in commit `2aaa84d5c9af0269e917798a860db51109389093`. Use that commit, or a later commit that contains the same checker, for those commands:

```bash
./scripts/check_distinct_rado.sh
```

## What a reviewer should not be asked to assume

- Novelty of the seven finite candidate values.
- Independent confirmation by a mathematician.
- That Levels 3, 4, or 5 are closed.
- That any outreach note has been sent.

The manuscript draft is [`paper/distinct_rado_x2y.md`](../paper/distinct_rado_x2y.md).
