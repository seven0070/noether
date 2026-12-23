# Screen of the 2026 research-paper index

This note records a screen of *2026 Research Papers Master Index* (OpenAlex snapshot dated 2026-12-21) against the open levels in [`MATURITY.md`](MATURITY.md). The index lists about 1.23 million 2026 computer-science papers through field links, and it features the 20 most-cited papers in each of 10 fields. Those featured lists are citation rankings. They are not a bibliography of Rado numbers.

The screen asked whether any opened source closes Level 3, 4, or 5, or publishes the finite 3-color distinct-variable values that the campaign certified for `x + 2y = kz`. A search that finds no match is not exhaustive, and it is not a priority claim.

## What the featured papers cover

The computational-theory list includes MathArena (arXiv:[2605.00674](https://arxiv.org/abs/2605.00674)), *Advancing mathematics research with AI-driven formal proof search* (DOI [10.1126/science.aej2213](https://doi.org/10.1126/science.aej2213), arXiv:[2605.22763](https://arxiv.org/abs/2605.22763)), and *Ten Advances in Mathematics and Theoretical Computer Science* (DOI [10.5281/zenodo.21865782](https://doi.org/10.5281/zenodo.21865782)). The artificial-intelligence list includes *Towards end-to-end automation of AI research* (DOI [10.1038/s41586-026-10265-5](https://doi.org/10.1038/s41586-026-10265-5)).

Those sources were opened.

- MathArena is an evaluation platform for language models on mathematics. It does not certify a Rado threshold.
- The formal-proof-search paper reports AlphaProof Nexus. The full-featured agent solved 9 of 353 Erdős problems, and experts checked that the Lean statements matched the conjectures. The paper does not state a Rado number for `x + 2y = kz`.
- *Ten Advances* covers sphere packing, codes, nonsofic groups, Connes rigidity, the permanent, quantum parallel repetition, closest vector, Ehrhart volume, multicolor Ramsey numbers `R_k(3)`, and two extremal-graph conjectures. The only nearby string in the extracted text is the Radon–Nikodym derivative. The note states no threshold for `x + 2y = kz`.
- The AI Scientist paper describes an end-to-end machine-learning research pipeline and an automated reviewer. That pipeline is not a mathematical certificate, and it is not outside use of Noether.

None of these papers confirms novelty of a Noether candidate, establishes a previously unknown theorem inside Noether, or records a researcher outside the project using Noether. Levels 3, 4, and 5 stay open.

## Sources reached through the field links

The computational-theory field link covers 41,916 papers. A title search of 2026 OpenAlex records for Rado numbers, and for distinct-variable Rado numbers, returned specialized notes that the citation lists omit. The sources below were opened. The search was not a reading of all 41,916 papers.

| Source | What it states | Fit to the open levels |
| --- | --- | --- |
| Chang, De Loera, and Wesley, arXiv:[2210.03262](https://arxiv.org/abs/2210.03262), Tables 3–8 | Ordinary 3-color values for `ax + by = kz` with coefficients at most 6. For `x + 2y = kz` those cells are 43, 14, 1, infinite, 45, and 40. The tables stop at coefficient 6. | Published ordinary comparisons for `k = 1` through `6`. No `k = 8` cell. |
| Khamseh and Safareh, arXiv:[2611.01714](https://arxiv.org/abs/2611.01714) | Ordinary 3-color formula for `x + (k − 1)y = z`. The paper says `x`, `y`, and `z` need not be distinct, and that the formula was already known. | Ordinary comparison for `k = 1`. Not a distinct-variable value. |
| Sario, *Three-colour Rado numbers for ax + by = cz with three distinct coefficients*, Version 3.1, DOI [10.5281/zenodo.24497791](https://doi.org/10.5281/zenodo.24497791) | Ordinary values. Table 1 lists `2x + 1y = 7z = 171`, which is ordinary `x + 2y = 7z`. The table does not list `2x + 1y = 8z`. Groups 3 to 6 of the scan are not certified values, and the note does not publish those cells. | Ordinary comparison for `k = 7`. No published ordinary value for `k = 8`. |
| Towell packet, DOI [10.5281/zenodo.23497759](https://doi.org/10.5281/zenodo.23497759) | Two-color distinct partial results for `x + 2y = kz`. The note says exact novelty remains unresolved. | Different color count. Not the 3-color distinct values. |
| Towell, *Distinct-Variable Rado Numbers Across Multiple Equation Families*, DOI [10.5281/zenodo.20636179](https://doi.org/10.5281/zenodo.20636179) | Three-color distinct values for the different family `x + y = kz`. | Anchors already used by the campaign. Not `x + 2y = kz`. |
| Lodha, *The three-colour Rado numbers of ax + by = bz*, December 2026, DOI [10.5281/zenodo.25131076](https://doi.org/10.5281/zenodo.25131076) | Ordinary 3-color values for `ax + by = bz`. Solutions need not use distinct integers. | Different equation. |
| Kernel-certified pipeline note, DOI [10.5281/zenodo.20753302](https://doi.org/10.5281/zenodo.20753302) | Reproduces ordinary `x + 2y = z = 43` as a machinery check. | Self-validation of a known ordinary value. |

A web synthesis that assigned 80 to `x + 2y = 8z` was rejected. Sario Table 1 lists 80 for the different equation `3x + 2y = 8z`.

The opened sources do not state the 3-color distinct-variable values 58, 24, 29, 85, 88, 183, or 786. That absence is not a claim that those values were previously unknown.

## Work the screen left open

The ordinary 3-color value of `x + 2y = 8z` was missing from the checked tables, so the distinct-variable value 786 had no published ordinary lower comparison. The equation meets Sario’s scan description: coefficients at most 16, pairwise distinct, greatest common divisor 1, and largest coefficient at least 7. The published note still does not list the cell.

Two local runs then certified the ordinary pair. A coloring of `{1..421}` has no monochromatic solution, including solutions with repeated variables. The formula at `n = 422` is unsatisfiable. `bin/noether-verify` accepted the model and the DRAT proof. `scripts/rado_witness --distinct=false` accepted the coloring. `drat-trim` printed `s VERIFIED`, and `cake_lpr` printed `s VERIFIED UNSAT`. The stored certificates are listed in [`discoveries/autonomous/manifest.json`](../discoveries/autonomous/manifest.json). The machine record is [`discoveries/autonomous/ordinary_k8.json`](../discoveries/autonomous/ordinary_k8.json).

The ordinary threshold 422 is a lower comparison for the distinct-variable value 786. The computation is not a published table value, and it is not a priority claim. It does not close Level 3, 4, or 5.

## What would still be required

Level 3 still needs independent mathematicians to confirm that a candidate was previously unsolved. Level 4 still needs a previously unknown theorem established by the loop. Level 5 still needs a researcher who did not build Noether to use it for a discovery. This screen does not supply those.
