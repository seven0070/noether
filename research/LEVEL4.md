# Level 4 problem registration

This note registers two problems before any Level 4 experiment. Registration is not an experiment, and it does not close Level 4. The history log is [`history.jsonl`](history.jsonl).

Level 4 needs a previously unknown result established with little human intervention, together with a record of the original statement, human hints, conjectures, counterexamples, proofs, interventions, and computational resources.

## Problem A — externally documented 2-color conjecture

**Identifier.** `towell-2color-x2y-kz`

**Statement.** For every odd integer `k >= 11`,
\[
R(x+2y=kz,\ 2;\ \mathrm{distinct})=\left\lfloor\frac{k(k+1)}{3}\right\rfloor+1.
\]

**Origin.** Alexander Richard Towell, *Verified partial results and reproducible certificates for distinct Rado numbers of x+2y=kz*, 21 October 2026, DOI [10.5281/zenodo.23497759](https://doi.org/10.5281/zenodo.23497759). The version DOI of that record is `10.5281/zenodo.23497760`. The public description, read on 2026-12-21, states that the uniform upper bound remains open and that the packet is not a proof of the conjecture.

**Earlier public form.** A March 2026 note stated the same closed form for odd `k >= 13`. The June 2026 corrected table confirmed the tested odd values from 13 through 49. The October packet states the conjecture for odd `k >= 11`. The experiment, if it starts, uses the October statement and records that earlier range.

**Evaluation.** A proof must cover every odd `k >= 11`. Further finite checks are evidence. A counterexample is one odd `k` together with a checked avoiding coloring at the conjectured threshold, or a checked failure of that threshold.

**Status.** Registered. The experiment has not started.

## Problem B — structural discovery from the candidate 786

**Identifier.** `extremal-3color-x2y-8z`

**Statement.** Discover and prove structural properties of 3-colorings of `{1..785}` that avoid pairwise-distinct monochromatic solutions of `x + 2y = 8z`.

**Origin.** The stored campaign candidate `D_3(8) = 786`, and a reviewer simplification of one avoiding coloring. The checked interval coloring and the free set of 184 odd integers are recorded in [`discoveries/autonomous/STRUCTURE.md`](../discoveries/autonomous/STRUCTURE.md). Those checks were human-directed. They are hints and partial structure, not an autonomous theorem.

**Questions left open.**

- Are all extremal colorings related to interval constructions?
- Which integers have forced colors under a fixed normalization?
- How many inequivalent extremal colorings exist?
- Can the upper bound 786 be explained by a short mathematical argument?
- Does the interval construction generalize to other coefficients?

**Evaluation.** A structural claim must follow from an explicit coloring or a written argument that a checker or a reader can recheck. A SAT witness alone is not a structural theorem. The stored witness and the interval coloring remain separate objects.

**Status.** Registered. No autonomy run has been made.

## Human hints already recorded

The history log records the reviewer interval coloring and the proposed free set of odd integers from 437 through 783. A later repository check extended that free set to the odd integers from 417 through 783. Both the hint and the extension are human-directed. They do not count as Level 4 autonomy.

## What a later experiment must preserve

- The original problem statement.
- Every human-provided mathematical hint.
- Agent-generated conjectures.
- Failed attempts and counterexamples.
- Accepted proofs.
- Human interventions.
- Computational resources consumed.

A lesson is kept only when the trusted checker accepts the model, the proof, or the written finite argument. Solver output alone is not a result.
