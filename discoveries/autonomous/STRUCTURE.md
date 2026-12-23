# Structural note for the candidate threshold 786

This note records a human-readable lower-bound coloring for the 3-color distinct-variable equation `x + 2y = 8z`. It does not claim novelty, and it does not close Levels 3, 4, or 5. The machine check is [`scripts/check_distinct_rado.sh`](../../scripts/check_distinct_rado.sh). The manuscript draft is [`paper/distinct_rado_x2y.md`](../../paper/distinct_rado_x2y.md).

`D_3(8)` means the least `N` such that every 3-coloring of `{1..N}` contains a monochromatic solution of `x + 2y = 8z` with pairwise distinct variables.

## Two different colorings of `{1..785}`

The stored search witness is [`proofs/family-3color-x-2y-8z_n785.model.json`](proofs/family-3color-x-2y-8z_n785.model.json). It has 113 color runs. An independent enumeration of 76,590 pairwise-distinct solutions found no monochromatic solution. That witness proves the candidate lower bound `D_3(8) >= 786`.

A separate interval coloring also avoids:

| Color | Integers |
| ---: | --- |
| 0 | `1`, `[3,5]`, `[41,109]`, `785` |
| 1 | `2`, `[6,14]`, `[110,293]` |
| 2 | `[15,40]`, `[294,784]` |

After the best renaming of colors, the stored witness still differs from this interval coloring on 52 integers. The two colorings are both avoiding colorings. They are not the same coloring.

The interval coloring has exactly four monochromatic ordinary solutions, and each repeats a variable:

`(2,7,2)`, `(12,2,2)`, `(40,40,15)`, `(784,784,294)`.

## Free odd integers

Let `F` be the odd integers from 417 through 783. There are 184 such integers. Every coloring that agrees with the interval coloring outside `F`, and that colors `F` with color 0 or color 2, avoids. The written argument is in the manuscript. The checker confirms that no pairwise-distinct solution uses two elements of `F`, and that recoloring `F` does not create a monochromatic distinct solution.

This gives at least `2^184` labeled avoiding colorings of `{1..785}`.

A reviewer first proposed the smaller free set of odd integers from 437 through 783, which has 174 elements, and the bound `2^174`. That smaller claim is included in the checked bound. Recoloring 415 with color 0 produces the distinct monochromatic solution `(42,415,109)`, so 417 is the first odd integer in this range that can join the free set for this interval coloring.

## What remains open

The upper bound 786 still rests on the stored DRAT proof. No short mathematical proof of that upper bound is recorded here. Novelty of the finite candidate values is unconfirmed. No independent mathematician has confirmed them.
