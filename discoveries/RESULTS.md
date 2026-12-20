# Noether v3.0 — Computational Discovery Report

**Machine-Verified Raw RUP/DRAT Certification of Weak Rado, Rado, and van der Waerden Exactness Pairs**

> Generated programmatically from canonical artifact [`discoveries/results.json`](results.json), [`discoveries/verify_report.txt`](verify_report.txt), and the 252 DIMACS/DRAT/model/certificate files under [`discoveries/proofs/`](proofs/). Every numeric field, digest, status tag, and path is copied verbatim with zero skipped cells.

---

## 1. Executive Summary

| Metric | Value |
| --- | --- |
| Total certified entries | **84** (`SAT`: **42** `PROVED`, `UNSAT`: **42** `REFUTED`) |
| Exactness pairs `(n, n+1)` | **42** (Track A: **15**, Track B: **15**, Track C: **12**) |
| Problem families covered | **7** (`R_3(x+ky=z)` (8), `R_3(x+y=3z)` (2), `W(2;3,6)` (2), `W(2;4,4)` (2), `WR_2(x+y+c=z)` (10), `WR_3(ax+by=cz)` (30), `WR_3(x+y+c=z)` (30)) |
| Proof encoding mode | `proof_mode: "raw"` (**84 / 84**) — symmetry-free, zero-trust-gap CNF encodings |
| Independent TCB verification | **PASS** — `bin/noether-verify` **84 / 84** entries (**168 / 168** checks: 84 certs + 42 models + 42 DRAT proofs; **0** failed, **0** missing, **0** orphans) |
| Literature status breakdown | `literature-validated`: **28** (14 pairs), `newly-certified-grid-entry`: **56** (28 pairs) |
| Total RUP proof clauses (UNSAT) | **775,926** |
| Total `.drat` proof bytes (exact) | **36,803,113** bytes (35.10 MiB; matches `results.json` sum byte-for-byte) |
| Total `.cnf` bytes (exact) | **3,883,481** bytes (3.70 MiB) |
| Total `.model.json` bytes (exact) | **75,609** bytes (0.07 MiB) |
| Total `.cert.json` bytes (exact) | **190,623,136** bytes (181.79 MiB) |
| Total proof artifacts on disk | **252** files, **231,385,339** bytes (220.67 MiB; `222M` disk usage via `du -sh`) |
| Cumulative recorded `solve_ms` | **10875.197 ms** (10.88 s) |
| Cumulative recorded `verify_ms` | **815508.470 ms** (815.51 s) |
| `discoveries/results.json` size | **63,249** bytes |
| `discoveries/results.json` SHA-256 | `da850bfa467160aa229415ee0013441875b3ce7407c921975bb9c5a90d50d699` |
| `discoveries/verify_report.txt` SHA-256 | `b6f7310f973b82dfb20fb537807618d80105aa1744ab03e450433dcb78803452` |
| `bin/noether` SHA-256 | `d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e` |
| `bin/noether-verify` SHA-256 | `756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3` |

### Per-Track Summary

| Track | Families | Pairs | Entries (`SAT` / `UNSAT`) | `literature-validated` | `newly-certified-grid-entry` | `rup_clauses` | `drat_bytes` | `.cnf` bytes | `.cert.json` bytes | `solve_ms` sum | `verify_ms` sum | Disk (`du -sh`) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Track A** | `WR_3(ax+by=cz)` | 15 | 30 (15 / 15) | 2 | 28 | 552,176 | 27,513,136 | 1,065,775 | 132,460,611 | 8695.133 | 763758.632 | `154M` |
| **Track B** | `WR_3(x+y+c=z)` | 15 | 30 (15 / 15) | 2 | 28 | 216,928 | 9,078,633 | 2,195,597 | 53,995,945 | 1963.873 | 48967.625 | `63M` |
| **Track C** | `R_3(x+ky=z)`, `R_3(x+y=3z)`, `W(2;3,6)`, `W(2;4,4)`, `WR_2(x+y+c=z)` | 12 | 24 (12 / 12) | 24 | 0 | 6,822 | 211,344 | 622,109 | 4,166,580 | 216.191 | 2782.213 | `5.0M` |
| **Total** | **7 families** | **42** | **84 (42 / 42)** | **28** | **56** | **775,926** | **36,803,113** | **3,883,481** | **190,623,136** | **10875.197** | **815508.470** | **`222M`** |

### Why `proof_mode: "raw"` Matters (Zero-Trust-Gap Encoding)

Every single one of the **84** entries uses `proof_mode: "raw"`: **no symmetry-breaking predicates (SBPs) are added** to any `.cnf` file. Consequently:

- A `SAT` certificate verifies a complete, explicit 2- or 3-coloring witness against the exact unreduced problem formula.
- An `UNSAT` certificate proves unsatisfiability of the **unreduced** canonical encoding via pure RUP/DRAT clause derivation from the raw DIMACS clauses directly to the empty clause `0`.
- An external auditor never has to trust a separate soundness proof for symmetry breaking — checking the `.cnf` encoder and running any independent DRAT checker (such as `noether-verify`, `drat-trim`, or `cake_lpr`) suffices.

> **Note on DIMACS `vars` / `clauses` columns:** `discoveries/results.json` stores `id`, `family`, `params`, `n`, `verdict`, `status`, `solve_ms`, `verify_ms`, `rup_clauses`, `drat_bytes`, `proof_mode`, `literature_status`, `literature_ref`, `cnf_path`, `model_path` (SAT) / `drat_path` (UNSAT), `cert_path`, `cert_digest`, and `verified_by_noether_verify`. The `vars` and `clauses` counts shown below are parsed directly from each referenced `.cnf` file's `p cnf <vars> <clauses>` header on disk. All **252** referenced files were verified present on disk with **0** missing files, **0** orphaned files, and **0** `drat_bytes` discrepancies.

---

## 2. Honesty & Novelty Legend

| Tag (`literature_status`) | Count (entries / pairs) | Exact Meaning |
| --- | ---: | --- |
| `literature-validated` | **28 / 14** | Cross-checked against known published benchmark anchors (e.g., $WS(3)=23$, $S(3)=13$, $R_3(x+2y=z)=43$, $R_3(x+3y=z)=94$, $R_3(x+4y=z)=173$, $R_3(x+y=3z)=54$, $W(2;3,6)=32$, $W(2;4,4)=35$, $WS(2)=8$, and $WR_2(x+y+c=z)$ shift checks). |
| `newly-certified-grid-entry` | **56 / 28** | Entries in the systematic Noether v3.0 `WR_3` grids (`Track A` homogeneous coefficients and `Track B` shifted sums) for which this dataset supplies fresh, end-to-end machine-verified `raw` RUP/DRAT + model certificates. |

**Explicit Scope & Non-Claim Statement:**

We do **NOT** claim unverified global priority over all published, preprint, thesis, or unpublished computational literature for any entry tagged `newly-certified-grid-entry`. Many small 3-color weak Rado numbers may already appear in specialized Ramsey-theory papers, theses, or online tables not exhaustively surveyed here. What this report **does** claim — and backs with verifiable cryptographic artifacts — is **complete, self-contained, symmetry-free (`proof_mode: "raw"`), machine-verified SAT-witness and UNSAT RUP/DRAT certification** for all **42 exactness pairs (84 entries)** within this reproducible dataset.

**Exactness Pair Convention:**

Every exactness pair certifies two consecutive integers `(n_SAT, n_UNSAT)` with `n_UNSAT = n_SAT + 1`:
- **`n_SAT` (`verdict: SAT`, `status: PROVED`)** — lower-bound witness: there exists a valid coloring of $\{1, \dots, n_{\mathrm{SAT}}\}$ avoiding all monochromatic solutions (explicit `.model.json`).
- **`n_UNSAT` (`verdict: UNSAT`, `status: REFUTED`)** — upper-bound/forcing threshold: every coloring of $\{1, \dots, n_{\mathrm{UNSAT}}\}$ contains a monochromatic solution (explicit `.drat` RUP proof).

Note that different literature sources use either the maximum colorable integer (e.g., $WS(3) = 23$, $S(3) = 13$, $WS(2) = 8$ — matching `n_SAT`) or the minimum forcing integer (e.g., $R_3(x+3y=z) = 94$, $W(2;3,6) = 32$, $W(2;4,4) = 35$, $WR_3(x+y+c=z) = 13c+22$ — matching `n_UNSAT`). Both `n_SAT` and `n_UNSAT` are always printed explicitly in every table below.

---

## 3. Track A — Homogeneous 3-Color Weak Rado Numbers `WR_3(ax+by=cz)`

**Scope:** 15 exactness pairs (30 entries), all `proof_mode: "raw"`, `distinct=true` ($x, y, z$ pairwise distinct in $\{1, \dots, n\}$), 3 colors. Includes the classic literature anchor $WS(3) = 23$ (`a=1,b=1,c=1`, `literature-validated`) and 14 systematic grid & boundary (`a+b=c`) entries (`newly-certified-grid-entry`).

### 3.1 Track A — Exactness Pair Summary (15 pairs, zero skipped cells)

| # | Params | SAT `n` | SAT Vars / Clauses | SAT `solve_ms` / `verify_ms` | UNSAT `n` | UNSAT Vars / Clauses | `rup_clauses` | `drat_bytes` | UNSAT `solve_ms` / `verify_ms` | `proof_mode` | `literature_status` | `literature_ref` |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| 1 | `a=1,b=1,c=1,d=0,distinct=true` | 23 | 69 / 455 | 12.048 / 28.410 | 24 | 72 / 492 | 6,069 | 180,802 | 33.156 / 929.325 | `raw` | `literature-validated` | WS(3)=23 (Beeler & O'Neil 1979) |
| 2 | `a=1,b=1,c=2,d=0,distinct=true` | 26 | 78 / 572 | 3.275 / 25.952 | 27 | 81 / 615 | 6,520 | 230,526 | 42.417 / 1180.795 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 3 | `a=1,b=1,c=3,d=0,distinct=true` | 98 | 294 / 5,000 | 138.771 / 176.516 | 99 | 297 / 5,100 | 36,653 | 1,725,764 | 395.468 / 11884.420 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 4 | `a=1,b=2,c=1,d=0,distinct=true` | 57 | 171 / 2,523 | 2.218 / 96.465 | 58 | 174 / 2,611 | 4,972 | 163,853 | 37.256 / 885.190 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 5 | `a=1,b=2,c=2,d=0,distinct=true` | 23 | 69 / 599 | 1.227 / 26.647 | 24 | 72 / 666 | 1,421 | 41,876 | 7.260 / 202.627 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 6 | `a=1,b=2,c=3,d=0,distinct=true` | 28 | 84 / 814 | 6.523 / 32.827 | 29 | 87 / 872 | 4,991 | 175,412 | 35.788 / 919.768 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 7 | `a=1,b=3,c=1,d=0,distinct=true` | 117 | 351 / 7,050 | 13.273 / 265.637 | 118 | 354 / 7,171 | 9,340 | 345,868 | 91.054 / 2171.573 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 8 | `a=1,b=3,c=2,d=0,distinct=true` | 80 | 240 / 4,883 | 30.230 / 182.867 | 81 | 243 / 5,004 | 13,703 | 579,660 | 191.740 / 3344.697 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 9 | `a=1,b=3,c=3,d=0,distinct=true` | 29 | 87 / 716 | 5.621 / 30.610 | 30 | 90 / 804 | 2,328 | 73,393 | 31.863 / 368.622 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 10 | `a=1,b=3,c=4,d=0,distinct=true` | 53 | 159 / 2,162 | 6.488 / 78.044 | 54 | 162 / 2,244 | 16,871 | 717,085 | 189.991 / 4167.659 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 11 | `a=2,b=2,c=3,d=0,distinct=true` | 89 | 267 / 3,635 | 172.509 / 130.991 | 90 | 270 / 3,747 | 91,203 | 5,177,837 | 1296.998 / 75610.810 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 12 | `a=2,b=3,c=2,d=0,distinct=true` | 72 | 216 / 2,730 | 1.791 / 112.081 | 73 | 219 / 2,806 | 8,509 | 327,092 | 68.770 / 1516.240 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 13 | `a=2,b=3,c=3,d=0,distinct=true` | 39 | 117 / 1,071 | 3.060 / 45.083 | 40 | 120 / 1,111 | 6,237 | 215,266 | 38.347 / 1052.201 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 homogeneous grid |
| 14 | `a=1,b=4,c=5,d=0,distinct=true` | 54 | 162 / 1,806 | 41.916 / 64.701 | 55 | 165 / 1,870 | 198,636 | 10,253,653 | 3558.315 / 414110.978 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 a+b=c boundary |
| 15 | `a=2,b=3,c=5,d=0,distinct=true` | 47 | 141 / 1,376 | 84.952 / 50.329 | 48 | 144 / 1,434 | 144,723 | 7,305,049 | 2152.808 / 244066.567 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3 a+b=c boundary |

### 3.2 Track A — Complete Verbatim Entry Manifest (30 entries, all fields & paths)

| `id` | `family` | `params` | `n` | `verdict` | `status` | `vars` | `clauses` | `rup_clauses` | `drat_bytes` | `solve_ms` | `verify_ms` | `proof_mode` | `literature_status` | `verified_by_noether_verify` | `cert_digest` | `cnf_path` | `model_path` / `drat_path` | `cert_path` |
| --- | --- | --- | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- | --- | --- | --- | --- |
| `wr3_1_1_1_n23` | `WR_3(ax+by=cz)` | `a=1,b=1,c=1,d=0,distinct=true` | 23 | `SAT` | `PROVED` | 69 | 455 | 0 | 0 | 12.048 | 28.41 | `raw` | `literature-validated` | `true` | `5f8cd8cdfad4908862fa5a10e70ca0d08022b1ddbfbc5d56fe7f69c725a65313` | `discoveries/proofs/track_a/wr3_1_1_1_n23.cnf` | `discoveries/proofs/track_a/wr3_1_1_1_n23.model.json` | `discoveries/proofs/track_a/wr3_1_1_1_n23.cert.json` |
| `wr3_1_1_1_n24` | `WR_3(ax+by=cz)` | `a=1,b=1,c=1,d=0,distinct=true` | 24 | `UNSAT` | `REFUTED` | 72 | 492 | 6069 | 180802 | 33.156 | 929.325 | `raw` | `literature-validated` | `true` | `b4880258d9e7ccefbcf780f3b73779964072360fd90923f55ada264bbb3afcfb` | `discoveries/proofs/track_a/wr3_1_1_1_n24.cnf` | `discoveries/proofs/track_a/wr3_1_1_1_n24.drat` | `discoveries/proofs/track_a/wr3_1_1_1_n24.cert.json` |
| `wr3_1_1_2_n26` | `WR_3(ax+by=cz)` | `a=1,b=1,c=2,d=0,distinct=true` | 26 | `SAT` | `PROVED` | 78 | 572 | 0 | 0 | 3.275 | 25.952 | `raw` | `newly-certified-grid-entry` | `true` | `b39f620e14b0cd02fd0602a316898410b65d1287d47b3203d22aa80f1cbdf090` | `discoveries/proofs/track_a/wr3_1_1_2_n26.cnf` | `discoveries/proofs/track_a/wr3_1_1_2_n26.model.json` | `discoveries/proofs/track_a/wr3_1_1_2_n26.cert.json` |
| `wr3_1_1_2_n27` | `WR_3(ax+by=cz)` | `a=1,b=1,c=2,d=0,distinct=true` | 27 | `UNSAT` | `REFUTED` | 81 | 615 | 6520 | 230526 | 42.417 | 1180.795 | `raw` | `newly-certified-grid-entry` | `true` | `a2d0e4d6cd06d9fad1f8cf972b2f8fab51cee5cac88939efb6deb40c8858ae52` | `discoveries/proofs/track_a/wr3_1_1_2_n27.cnf` | `discoveries/proofs/track_a/wr3_1_1_2_n27.drat` | `discoveries/proofs/track_a/wr3_1_1_2_n27.cert.json` |
| `wr3_1_1_3_n98` | `WR_3(ax+by=cz)` | `a=1,b=1,c=3,d=0,distinct=true` | 98 | `SAT` | `PROVED` | 294 | 5000 | 0 | 0 | 138.771 | 176.516 | `raw` | `newly-certified-grid-entry` | `true` | `edfb3e0077d014d37afcc8a719da4f2f088cd43c67876c43ff1bfc2e0ce62cc3` | `discoveries/proofs/track_a/wr3_1_1_3_n98.cnf` | `discoveries/proofs/track_a/wr3_1_1_3_n98.model.json` | `discoveries/proofs/track_a/wr3_1_1_3_n98.cert.json` |
| `wr3_1_1_3_n99` | `WR_3(ax+by=cz)` | `a=1,b=1,c=3,d=0,distinct=true` | 99 | `UNSAT` | `REFUTED` | 297 | 5100 | 36653 | 1725764 | 395.468 | 11884.42 | `raw` | `newly-certified-grid-entry` | `true` | `aca6a248ddf93f49ad54083ae5e9564d4668004f36e57ad742811274bb4cc109` | `discoveries/proofs/track_a/wr3_1_1_3_n99.cnf` | `discoveries/proofs/track_a/wr3_1_1_3_n99.drat` | `discoveries/proofs/track_a/wr3_1_1_3_n99.cert.json` |
| `wr3_1_2_1_n57` | `WR_3(ax+by=cz)` | `a=1,b=2,c=1,d=0,distinct=true` | 57 | `SAT` | `PROVED` | 171 | 2523 | 0 | 0 | 2.218 | 96.465 | `raw` | `newly-certified-grid-entry` | `true` | `41239f18ca492c66085e82d7ab6b4b7ee8a56a359f37e46afc2811c6dd098580` | `discoveries/proofs/track_a/wr3_1_2_1_n57.cnf` | `discoveries/proofs/track_a/wr3_1_2_1_n57.model.json` | `discoveries/proofs/track_a/wr3_1_2_1_n57.cert.json` |
| `wr3_1_2_1_n58` | `WR_3(ax+by=cz)` | `a=1,b=2,c=1,d=0,distinct=true` | 58 | `UNSAT` | `REFUTED` | 174 | 2611 | 4972 | 163853 | 37.256 | 885.19 | `raw` | `newly-certified-grid-entry` | `true` | `24972e18b6853159599cd85ae5a58057a93397acb4723ddcfd4caa18a01669aa` | `discoveries/proofs/track_a/wr3_1_2_1_n58.cnf` | `discoveries/proofs/track_a/wr3_1_2_1_n58.drat` | `discoveries/proofs/track_a/wr3_1_2_1_n58.cert.json` |
| `wr3_1_2_2_n23` | `WR_3(ax+by=cz)` | `a=1,b=2,c=2,d=0,distinct=true` | 23 | `SAT` | `PROVED` | 69 | 599 | 0 | 0 | 1.227 | 26.647 | `raw` | `newly-certified-grid-entry` | `true` | `7106163928ca5cb26dd75ed37b4582795b4c1ee994c589cfacd3c588bed8400e` | `discoveries/proofs/track_a/wr3_1_2_2_n23.cnf` | `discoveries/proofs/track_a/wr3_1_2_2_n23.model.json` | `discoveries/proofs/track_a/wr3_1_2_2_n23.cert.json` |
| `wr3_1_2_2_n24` | `WR_3(ax+by=cz)` | `a=1,b=2,c=2,d=0,distinct=true` | 24 | `UNSAT` | `REFUTED` | 72 | 666 | 1421 | 41876 | 7.26 | 202.627 | `raw` | `newly-certified-grid-entry` | `true` | `3d28da54d53e23eba66f4aa1281a8ab9af3e585b48dfa4b954c797a50652e02a` | `discoveries/proofs/track_a/wr3_1_2_2_n24.cnf` | `discoveries/proofs/track_a/wr3_1_2_2_n24.drat` | `discoveries/proofs/track_a/wr3_1_2_2_n24.cert.json` |
| `wr3_1_2_3_n28` | `WR_3(ax+by=cz)` | `a=1,b=2,c=3,d=0,distinct=true` | 28 | `SAT` | `PROVED` | 84 | 814 | 0 | 0 | 6.523 | 32.827 | `raw` | `newly-certified-grid-entry` | `true` | `d02067b9dd4bcb3e6c0c29cf6f53ab089c17377c56a384771c15072ef4846ed1` | `discoveries/proofs/track_a/wr3_1_2_3_n28.cnf` | `discoveries/proofs/track_a/wr3_1_2_3_n28.model.json` | `discoveries/proofs/track_a/wr3_1_2_3_n28.cert.json` |
| `wr3_1_2_3_n29` | `WR_3(ax+by=cz)` | `a=1,b=2,c=3,d=0,distinct=true` | 29 | `UNSAT` | `REFUTED` | 87 | 872 | 4991 | 175412 | 35.788 | 919.768 | `raw` | `newly-certified-grid-entry` | `true` | `a0cc0b660c17889afb11fd3d12b740015a04ada2230402e1597649760c972323` | `discoveries/proofs/track_a/wr3_1_2_3_n29.cnf` | `discoveries/proofs/track_a/wr3_1_2_3_n29.drat` | `discoveries/proofs/track_a/wr3_1_2_3_n29.cert.json` |
| `wr3_1_3_1_n117` | `WR_3(ax+by=cz)` | `a=1,b=3,c=1,d=0,distinct=true` | 117 | `SAT` | `PROVED` | 351 | 7050 | 0 | 0 | 13.273 | 265.637 | `raw` | `newly-certified-grid-entry` | `true` | `c68894c74ad799b9468a6198b20f080642c3ea71cb7e91e9a01d84de4789285a` | `discoveries/proofs/track_a/wr3_1_3_1_n117.cnf` | `discoveries/proofs/track_a/wr3_1_3_1_n117.model.json` | `discoveries/proofs/track_a/wr3_1_3_1_n117.cert.json` |
| `wr3_1_3_1_n118` | `WR_3(ax+by=cz)` | `a=1,b=3,c=1,d=0,distinct=true` | 118 | `UNSAT` | `REFUTED` | 354 | 7171 | 9340 | 345868 | 91.054 | 2171.573 | `raw` | `newly-certified-grid-entry` | `true` | `f0f715402545ab5b30e399d82ccc3e22d4a4f51fa5639706726bc7f2902a72dd` | `discoveries/proofs/track_a/wr3_1_3_1_n118.cnf` | `discoveries/proofs/track_a/wr3_1_3_1_n118.drat` | `discoveries/proofs/track_a/wr3_1_3_1_n118.cert.json` |
| `wr3_1_3_2_n80` | `WR_3(ax+by=cz)` | `a=1,b=3,c=2,d=0,distinct=true` | 80 | `SAT` | `PROVED` | 240 | 4883 | 0 | 0 | 30.23 | 182.867 | `raw` | `newly-certified-grid-entry` | `true` | `d1f5b20d0c9c36025d544a73e6ecdec831a2c1a0d84454148fa8a1a0e86669e6` | `discoveries/proofs/track_a/wr3_1_3_2_n80.cnf` | `discoveries/proofs/track_a/wr3_1_3_2_n80.model.json` | `discoveries/proofs/track_a/wr3_1_3_2_n80.cert.json` |
| `wr3_1_3_2_n81` | `WR_3(ax+by=cz)` | `a=1,b=3,c=2,d=0,distinct=true` | 81 | `UNSAT` | `REFUTED` | 243 | 5004 | 13703 | 579660 | 191.74 | 3344.697 | `raw` | `newly-certified-grid-entry` | `true` | `1a8a6a59657b05e98f2cfa7d1f788cf1494c4afe6bfc1d138a60a9bc3515c122` | `discoveries/proofs/track_a/wr3_1_3_2_n81.cnf` | `discoveries/proofs/track_a/wr3_1_3_2_n81.drat` | `discoveries/proofs/track_a/wr3_1_3_2_n81.cert.json` |
| `wr3_1_3_3_n29` | `WR_3(ax+by=cz)` | `a=1,b=3,c=3,d=0,distinct=true` | 29 | `SAT` | `PROVED` | 87 | 716 | 0 | 0 | 5.621 | 30.61 | `raw` | `newly-certified-grid-entry` | `true` | `a341b9731699d1ff0ad56be1eb42827a109a4c74139e5c5c0bb6faa096c9d43e` | `discoveries/proofs/track_a/wr3_1_3_3_n29.cnf` | `discoveries/proofs/track_a/wr3_1_3_3_n29.model.json` | `discoveries/proofs/track_a/wr3_1_3_3_n29.cert.json` |
| `wr3_1_3_3_n30` | `WR_3(ax+by=cz)` | `a=1,b=3,c=3,d=0,distinct=true` | 30 | `UNSAT` | `REFUTED` | 90 | 804 | 2328 | 73393 | 31.863 | 368.622 | `raw` | `newly-certified-grid-entry` | `true` | `a07228b8592b1e3a3d96a2a8aedf57af50148f8de3b262519c3f4a320de69f34` | `discoveries/proofs/track_a/wr3_1_3_3_n30.cnf` | `discoveries/proofs/track_a/wr3_1_3_3_n30.drat` | `discoveries/proofs/track_a/wr3_1_3_3_n30.cert.json` |
| `wr3_1_3_4_n53` | `WR_3(ax+by=cz)` | `a=1,b=3,c=4,d=0,distinct=true` | 53 | `SAT` | `PROVED` | 159 | 2162 | 0 | 0 | 6.488 | 78.044 | `raw` | `newly-certified-grid-entry` | `true` | `ac902951537cbc60050657e6d526489e0b67c96f227cd719118a79350f4fb201` | `discoveries/proofs/track_a/wr3_1_3_4_n53.cnf` | `discoveries/proofs/track_a/wr3_1_3_4_n53.model.json` | `discoveries/proofs/track_a/wr3_1_3_4_n53.cert.json` |
| `wr3_1_3_4_n54` | `WR_3(ax+by=cz)` | `a=1,b=3,c=4,d=0,distinct=true` | 54 | `UNSAT` | `REFUTED` | 162 | 2244 | 16871 | 717085 | 189.991 | 4167.659 | `raw` | `newly-certified-grid-entry` | `true` | `272c0ae283eff750d5a1f0bc2924b67e0b89cf2148ea5f7c3ad5455efa981066` | `discoveries/proofs/track_a/wr3_1_3_4_n54.cnf` | `discoveries/proofs/track_a/wr3_1_3_4_n54.drat` | `discoveries/proofs/track_a/wr3_1_3_4_n54.cert.json` |
| `wr3_2_2_3_n89` | `WR_3(ax+by=cz)` | `a=2,b=2,c=3,d=0,distinct=true` | 89 | `SAT` | `PROVED` | 267 | 3635 | 0 | 0 | 172.509 | 130.991 | `raw` | `newly-certified-grid-entry` | `true` | `1b1cb3dd991b5d8f524b23b57df3a7b630d55dc4acd8b609fe6d9426292684f2` | `discoveries/proofs/track_a/wr3_2_2_3_n89.cnf` | `discoveries/proofs/track_a/wr3_2_2_3_n89.model.json` | `discoveries/proofs/track_a/wr3_2_2_3_n89.cert.json` |
| `wr3_2_2_3_n90` | `WR_3(ax+by=cz)` | `a=2,b=2,c=3,d=0,distinct=true` | 90 | `UNSAT` | `REFUTED` | 270 | 3747 | 91203 | 5177837 | 1296.998 | 75610.81 | `raw` | `newly-certified-grid-entry` | `true` | `2ac9a146c5109e9678bf8e7d17f69fba049a45e7cc6f688bed1f1d0d424ba8ce` | `discoveries/proofs/track_a/wr3_2_2_3_n90.cnf` | `discoveries/proofs/track_a/wr3_2_2_3_n90.drat` | `discoveries/proofs/track_a/wr3_2_2_3_n90.cert.json` |
| `wr3_2_3_2_n72` | `WR_3(ax+by=cz)` | `a=2,b=3,c=2,d=0,distinct=true` | 72 | `SAT` | `PROVED` | 216 | 2730 | 0 | 0 | 1.791 | 112.081 | `raw` | `newly-certified-grid-entry` | `true` | `375181349f03e0e93f47fccab91288d73bd35856905afa892227cce182125a8c` | `discoveries/proofs/track_a/wr3_2_3_2_n72.cnf` | `discoveries/proofs/track_a/wr3_2_3_2_n72.model.json` | `discoveries/proofs/track_a/wr3_2_3_2_n72.cert.json` |
| `wr3_2_3_2_n73` | `WR_3(ax+by=cz)` | `a=2,b=3,c=2,d=0,distinct=true` | 73 | `UNSAT` | `REFUTED` | 219 | 2806 | 8509 | 327092 | 68.77 | 1516.24 | `raw` | `newly-certified-grid-entry` | `true` | `d8261760ad38d02d5b070641b38d5ec434e557f152a15d1c809faf2695504ca1` | `discoveries/proofs/track_a/wr3_2_3_2_n73.cnf` | `discoveries/proofs/track_a/wr3_2_3_2_n73.drat` | `discoveries/proofs/track_a/wr3_2_3_2_n73.cert.json` |
| `wr3_2_3_3_n39` | `WR_3(ax+by=cz)` | `a=2,b=3,c=3,d=0,distinct=true` | 39 | `SAT` | `PROVED` | 117 | 1071 | 0 | 0 | 3.06 | 45.083 | `raw` | `newly-certified-grid-entry` | `true` | `4b7501db46db7c08df3fb5d8802657cda248e1504e6e5750e45d0bef889ef7ee` | `discoveries/proofs/track_a/wr3_2_3_3_n39.cnf` | `discoveries/proofs/track_a/wr3_2_3_3_n39.model.json` | `discoveries/proofs/track_a/wr3_2_3_3_n39.cert.json` |
| `wr3_2_3_3_n40` | `WR_3(ax+by=cz)` | `a=2,b=3,c=3,d=0,distinct=true` | 40 | `UNSAT` | `REFUTED` | 120 | 1111 | 6237 | 215266 | 38.347 | 1052.201 | `raw` | `newly-certified-grid-entry` | `true` | `d4117c09ba4c0609969a03909d53e5ecf03335c45c64113074294b6d6f873fbe` | `discoveries/proofs/track_a/wr3_2_3_3_n40.cnf` | `discoveries/proofs/track_a/wr3_2_3_3_n40.drat` | `discoveries/proofs/track_a/wr3_2_3_3_n40.cert.json` |
| `wr3_1_4_5_n54` | `WR_3(ax+by=cz)` | `a=1,b=4,c=5,d=0,distinct=true` | 54 | `SAT` | `PROVED` | 162 | 1806 | 0 | 0 | 41.916 | 64.701 | `raw` | `newly-certified-grid-entry` | `true` | `96dc99c2036d264f9c6da558e790ffdbeffef70b0c58320774c5b430dfd24d71` | `discoveries/proofs/track_a/wr3_1_4_5_n54.cnf` | `discoveries/proofs/track_a/wr3_1_4_5_n54.model.json` | `discoveries/proofs/track_a/wr3_1_4_5_n54.cert.json` |
| `wr3_1_4_5_n55` | `WR_3(ax+by=cz)` | `a=1,b=4,c=5,d=0,distinct=true` | 55 | `UNSAT` | `REFUTED` | 165 | 1870 | 198636 | 10253653 | 3558.315 | 414110.978 | `raw` | `newly-certified-grid-entry` | `true` | `5b5260eb56ccfc7d048ca49d13d99037d112d061e008d2824af031781c95991d` | `discoveries/proofs/track_a/wr3_1_4_5_n55.cnf` | `discoveries/proofs/track_a/wr3_1_4_5_n55.drat` | `discoveries/proofs/track_a/wr3_1_4_5_n55.cert.json` |
| `wr3_2_3_5_n47` | `WR_3(ax+by=cz)` | `a=2,b=3,c=5,d=0,distinct=true` | 47 | `SAT` | `PROVED` | 141 | 1376 | 0 | 0 | 84.952 | 50.329 | `raw` | `newly-certified-grid-entry` | `true` | `f036abea2745e5891548349f4a2471cda4a0a8d88f107ff818717fec3f6df1cc` | `discoveries/proofs/track_a/wr3_2_3_5_n47.cnf` | `discoveries/proofs/track_a/wr3_2_3_5_n47.model.json` | `discoveries/proofs/track_a/wr3_2_3_5_n47.cert.json` |
| `wr3_2_3_5_n48` | `WR_3(ax+by=cz)` | `a=2,b=3,c=5,d=0,distinct=true` | 48 | `UNSAT` | `REFUTED` | 144 | 1434 | 144723 | 7305049 | 2152.808 | 244066.567 | `raw` | `newly-certified-grid-entry` | `true` | `48297286077c4d170884dcbaa70e8375afc9cf9d608891f50d89cba62b58dff8` | `discoveries/proofs/track_a/wr3_2_3_5_n48.cnf` | `discoveries/proofs/track_a/wr3_2_3_5_n48.drat` | `discoveries/proofs/track_a/wr3_2_3_5_n48.cert.json` |

---

## 4. Track B — Shifted 3-Color Weak Rado Numbers `WR_3(x+y+c=z)`

**Scope:** 15 exactness pairs (30 entries), all `proof_mode: "raw"`, `distinct=true`, 3 colors, sweeping shift $c \in \{-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10\}$. In `discoveries/results.json` and the DIMACS comment headers, the shift $c$ of the equation $x + y + c = z$ is stored as parameter `d` in `a=1,b=1,c=1,d=<shift>,distinct=true` (confirmed directly in raw `.cnf` clauses: e.g., `d=1` forbids `(1, 2, 4)` since $1+2+1=4$, and `d=-4` forbids `(1, 5, 2)` since $1+5+(-4)=2$).

> **Literature match for positive shifts**
>
> Within this certified dataset, for every tested positive shift $c \in \{1, 2, \dots, 10\}$ (all **10 / 10** pairs verified verbatim from `discoveries/results.json`):
>
> $$WR_3(x + y + c = z) = 13c + 22 \quad (\text{forcing threshold, UNSAT at } n = 13c + 22\text{; colorable witness, SAT at } n = 13c + 21).$$
>
> This matches the published theorem $WR_2(3,c)=13c+22$ for $c>0$ (Boza, Marín, Revuelta, and Sanz, Experimental Mathematics 28 (2019), DOI 10.1080/10586458.2017.1382403). The ten certified instances check that theorem; they do not reprove it for every $c>0$. The formula does **not** extend to $c \le 0$ (see deviations below for $c \in \{-4, -3, -2, -1, 0\}$). Stored `literature_ref` strings still say "empirical 13c+22"; [`VALIDATION.md`](VALIDATION.md) records the corrected reading.

#### Verification of `13c + 22` Against `discoveries/results.json` ($c \in \{-4, \dots, 10\}$)

| `c` (`d`) | Observed `SAT` (`n`) | Observed `UNSAT` (`n`) | `13c + 21` | `13c + 22` | `UNSAT - (13c+22)` | Status |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| -4 | 21 | 22 | -31 | -30 | +52 | Deviation (+52) |
| -3 | 20 | 21 | -18 | -17 | +38 | Deviation (+38) |
| -2 | 23 | 24 | -5 | -4 | +28 | Deviation (+28) |
| -1 | 24 | 25 | 8 | 9 | +16 | Deviation (+16) |
| 0 | 23 | 24 | 21 | 22 | +2 | Deviation (+2) |
| 1 | 34 | 35 | 34 | 35 | +0 | Exact match |
| 2 | 47 | 48 | 47 | 48 | +0 | Exact match |
| 3 | 60 | 61 | 60 | 61 | +0 | Exact match |
| 4 | 73 | 74 | 73 | 74 | +0 | Exact match |
| 5 | 86 | 87 | 86 | 87 | +0 | Exact match |
| 6 | 99 | 100 | 99 | 100 | +0 | Exact match |
| 7 | 112 | 113 | 112 | 113 | +0 | Exact match |
| 8 | 125 | 126 | 125 | 126 | +0 | Exact match |
| 9 | 138 | 139 | 138 | 139 | +0 | Exact match |
| 10 | 151 | 152 | 151 | 152 | +0 | Exact match |

*Result from programmatic check:* **10 / 10** positive shifts ($c \in \{1, \dots, 10\}$) match `SAT = 13c + 21` and `UNSAT = 13c + 22` with **0** deviation. All **5 / 5** non-positive shifts ($c \in \{-4, -3, -2, -1, 0\}$) deviate from `13c + 22` as shown above.

### 4.1 Track B — Exactness Pair Summary (15 pairs, zero skipped cells)

| # | Shift `c` (`d`) | Params | SAT `n` | SAT Vars / Clauses | SAT `solve_ms` / `verify_ms` | UNSAT `n` | UNSAT Vars / Clauses | `rup_clauses` | `drat_bytes` | UNSAT `solve_ms` / `verify_ms` | `proof_mode` | `literature_status` | `literature_ref` |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| 1 | -4 | `a=1,b=1,c=1,d=-4,distinct=true` | 21 | 63 / 432 | 2.128 / 29.301 | 22 | 66 / 469 | 3,563 | 109,424 | 25.295 / 559.586 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 2 | -3 | `a=1,b=1,c=1,d=-3,distinct=true` | 20 | 60 / 374 | 0.847 / 17.551 | 21 | 63 / 408 | 3,460 | 104,268 | 18.271 / 490.464 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 3 | -2 | `a=1,b=1,c=1,d=-2,distinct=true` | 23 | 69 / 455 | 2.604 / 28.424 | 24 | 72 / 492 | 5,296 | 157,384 | 35.479 / 798.062 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 4 | -1 | `a=1,b=1,c=1,d=-1,distinct=true` | 24 | 72 / 459 | 17.489 / 21.417 | 25 | 75 / 496 | 5,532 | 171,821 | 28.257 / 849.423 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 5 | 0 | `a=1,b=1,c=1,d=0,distinct=true` | 23 | 69 / 455 | 11.191 / 23.706 | 24 | 72 / 492 | 6,069 | 180,802 | 32.010 / 955.110 | `raw` | `literature-validated` | WS(3)=23 (Beeler & O'Neil 1979) |
| 6 | 1 | `a=1,b=1,c=1,d=1,distinct=true` | 34 | 102 / 904 | 1.436 / 35.774 | 35 | 105 / 956 | 12,756 | 427,994 | 66.994 / 2414.195 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 7 | 2 | `a=1,b=1,c=1,d=2,distinct=true` | 47 | 141 / 1,640 | 2.145 / 62.200 | 48 | 144 / 1,710 | 16,231 | 605,870 | 115.237 / 3273.251 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 8 | 3 | `a=1,b=1,c=1,d=3,distinct=true` | 60 | 180 / 2,592 | 3.949 / 97.172 | 61 | 183 / 2,680 | 18,197 | 713,015 | 138.021 / 3710.431 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 9 | 4 | `a=1,b=1,c=1,d=4,distinct=true` | 73 | 219 / 3,760 | 9.323 / 142.883 | 74 | 222 / 3,866 | 21,124 | 873,710 | 179.858 / 4700.754 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 10 | 5 | `a=1,b=1,c=1,d=5,distinct=true` | 86 | 258 / 5,144 | 5.189 / 199.460 | 87 | 261 / 5,268 | 23,020 | 1,008,279 | 239.414 / 5105.668 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 11 | 6 | `a=1,b=1,c=1,d=6,distinct=true` | 99 | 297 / 6,744 | 13.052 / 263.653 | 100 | 300 / 6,886 | 19,653 | 870,591 | 193.689 / 4332.112 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 12 | 7 | `a=1,b=1,c=1,d=7,distinct=true` | 112 | 336 / 8,560 | 9.742 / 295.994 | 113 | 339 / 8,720 | 23,982 | 1,123,569 | 207.619 / 5655.993 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 13 | 8 | `a=1,b=1,c=1,d=8,distinct=true` | 125 | 375 / 10,592 | 11.982 / 359.593 | 126 | 378 / 10,770 | 21,185 | 989,151 | 199.843 / 4844.390 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 14 | 9 | `a=1,b=1,c=1,d=9,distinct=true` | 138 | 414 / 12,840 | 21.882 / 440.519 | 139 | 417 / 13,036 | 17,104 | 816,560 | 157.278 / 3969.846 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |
| 15 | 10 | `a=1,b=1,c=1,d=10,distinct=true` | 151 | 453 / 15,304 | 20.272 / 567.469 | 152 | 456 / 15,518 | 19,756 | 926,195 | 193.377 / 4723.224 | `raw` | `newly-certified-grid-entry` | Noether v3.0 WR_3(x+y+c=z); empirical 13c+22 for c=1..10 (cf. Schaal 1995) |

### 4.2 Track B — Complete Verbatim Entry Manifest (30 entries, all fields & paths)

| `id` | `family` | `params` | `n` | `verdict` | `status` | `vars` | `clauses` | `rup_clauses` | `drat_bytes` | `solve_ms` | `verify_ms` | `proof_mode` | `literature_status` | `verified_by_noether_verify` | `cert_digest` | `cnf_path` | `model_path` / `drat_path` | `cert_path` |
| --- | --- | --- | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- | --- | --- | --- | --- |
| `wr3_shift_m4_n21` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-4,distinct=true` | 21 | `SAT` | `PROVED` | 63 | 432 | 0 | 0 | 2.128 | 29.301 | `raw` | `newly-certified-grid-entry` | `true` | `d1fb95424eff04b4608f8961677712b809b75c2f352e44939f179309e6a35fca` | `discoveries/proofs/track_b/wr3_shift_m4_n21.cnf` | `discoveries/proofs/track_b/wr3_shift_m4_n21.model.json` | `discoveries/proofs/track_b/wr3_shift_m4_n21.cert.json` |
| `wr3_shift_m4_n22` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-4,distinct=true` | 22 | `UNSAT` | `REFUTED` | 66 | 469 | 3563 | 109424 | 25.295 | 559.586 | `raw` | `newly-certified-grid-entry` | `true` | `54654e79f7c434b750972a65df4041dc6975f86d40ad1a0582ada6bd84d43953` | `discoveries/proofs/track_b/wr3_shift_m4_n22.cnf` | `discoveries/proofs/track_b/wr3_shift_m4_n22.drat` | `discoveries/proofs/track_b/wr3_shift_m4_n22.cert.json` |
| `wr3_shift_m3_n20` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-3,distinct=true` | 20 | `SAT` | `PROVED` | 60 | 374 | 0 | 0 | 0.847 | 17.551 | `raw` | `newly-certified-grid-entry` | `true` | `aa89f006f7a0d78f053bd7b53fe0599734d75f668d5df5889e7298d42ab793e1` | `discoveries/proofs/track_b/wr3_shift_m3_n20.cnf` | `discoveries/proofs/track_b/wr3_shift_m3_n20.model.json` | `discoveries/proofs/track_b/wr3_shift_m3_n20.cert.json` |
| `wr3_shift_m3_n21` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-3,distinct=true` | 21 | `UNSAT` | `REFUTED` | 63 | 408 | 3460 | 104268 | 18.271 | 490.464 | `raw` | `newly-certified-grid-entry` | `true` | `d25f6a47501bcda0b9b58387cea5ecc4a8d17518a835578b0b2054681e2f1a7c` | `discoveries/proofs/track_b/wr3_shift_m3_n21.cnf` | `discoveries/proofs/track_b/wr3_shift_m3_n21.drat` | `discoveries/proofs/track_b/wr3_shift_m3_n21.cert.json` |
| `wr3_shift_m2_n23` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-2,distinct=true` | 23 | `SAT` | `PROVED` | 69 | 455 | 0 | 0 | 2.604 | 28.424 | `raw` | `newly-certified-grid-entry` | `true` | `ea86729029ff87805f892e186ac90c984534b01d7b1948a88dabbb8ba12cca6c` | `discoveries/proofs/track_b/wr3_shift_m2_n23.cnf` | `discoveries/proofs/track_b/wr3_shift_m2_n23.model.json` | `discoveries/proofs/track_b/wr3_shift_m2_n23.cert.json` |
| `wr3_shift_m2_n24` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-2,distinct=true` | 24 | `UNSAT` | `REFUTED` | 72 | 492 | 5296 | 157384 | 35.479 | 798.062 | `raw` | `newly-certified-grid-entry` | `true` | `6b33b1ab201c493c3be558ad93a615597989d5771fb96ef5c92688bae95fd36c` | `discoveries/proofs/track_b/wr3_shift_m2_n24.cnf` | `discoveries/proofs/track_b/wr3_shift_m2_n24.drat` | `discoveries/proofs/track_b/wr3_shift_m2_n24.cert.json` |
| `wr3_shift_m1_n24` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-1,distinct=true` | 24 | `SAT` | `PROVED` | 72 | 459 | 0 | 0 | 17.489 | 21.417 | `raw` | `newly-certified-grid-entry` | `true` | `6d1ac822316c30fe2db0484e39a0f9ea7785a0718dd97e6373b9523e75e2d6b7` | `discoveries/proofs/track_b/wr3_shift_m1_n24.cnf` | `discoveries/proofs/track_b/wr3_shift_m1_n24.model.json` | `discoveries/proofs/track_b/wr3_shift_m1_n24.cert.json` |
| `wr3_shift_m1_n25` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=-1,distinct=true` | 25 | `UNSAT` | `REFUTED` | 75 | 496 | 5532 | 171821 | 28.257 | 849.423 | `raw` | `newly-certified-grid-entry` | `true` | `f33b5bd45511c9f94a2c88d0255943470714c8ac687741c92901c107df8a876c` | `discoveries/proofs/track_b/wr3_shift_m1_n25.cnf` | `discoveries/proofs/track_b/wr3_shift_m1_n25.drat` | `discoveries/proofs/track_b/wr3_shift_m1_n25.cert.json` |
| `wr3_shift_0_n23` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=0,distinct=true` | 23 | `SAT` | `PROVED` | 69 | 455 | 0 | 0 | 11.191 | 23.706 | `raw` | `literature-validated` | `true` | `04412156d9dc625233d1b9b0c585505ecc2d8e7e0a0bdd3364a93e230ebf13b8` | `discoveries/proofs/track_b/wr3_shift_0_n23.cnf` | `discoveries/proofs/track_b/wr3_shift_0_n23.model.json` | `discoveries/proofs/track_b/wr3_shift_0_n23.cert.json` |
| `wr3_shift_0_n24` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=0,distinct=true` | 24 | `UNSAT` | `REFUTED` | 72 | 492 | 6069 | 180802 | 32.01 | 955.11 | `raw` | `literature-validated` | `true` | `e2f6440c66f0d106dadfd36af4c8b2e29628f9d767c839ee3b6bd913d1debb10` | `discoveries/proofs/track_b/wr3_shift_0_n24.cnf` | `discoveries/proofs/track_b/wr3_shift_0_n24.drat` | `discoveries/proofs/track_b/wr3_shift_0_n24.cert.json` |
| `wr3_shift_1_n34` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=1,distinct=true` | 34 | `SAT` | `PROVED` | 102 | 904 | 0 | 0 | 1.436 | 35.774 | `raw` | `newly-certified-grid-entry` | `true` | `9f0025ce9624d61e9e22fad2350482779efbd61bea5453685363f8ebedb3ad85` | `discoveries/proofs/track_b/wr3_shift_1_n34.cnf` | `discoveries/proofs/track_b/wr3_shift_1_n34.model.json` | `discoveries/proofs/track_b/wr3_shift_1_n34.cert.json` |
| `wr3_shift_1_n35` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=1,distinct=true` | 35 | `UNSAT` | `REFUTED` | 105 | 956 | 12756 | 427994 | 66.994 | 2414.195 | `raw` | `newly-certified-grid-entry` | `true` | `26dab488d6155f09aa065dccd7bcee8a5f0dd39a6a8996c69217a13084c63d19` | `discoveries/proofs/track_b/wr3_shift_1_n35.cnf` | `discoveries/proofs/track_b/wr3_shift_1_n35.drat` | `discoveries/proofs/track_b/wr3_shift_1_n35.cert.json` |
| `wr3_shift_2_n47` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=2,distinct=true` | 47 | `SAT` | `PROVED` | 141 | 1640 | 0 | 0 | 2.145 | 62.2 | `raw` | `newly-certified-grid-entry` | `true` | `6061a438fc63326dcb4a3b702fba315cd5977a3ed14af104a19bd788970b5f56` | `discoveries/proofs/track_b/wr3_shift_2_n47.cnf` | `discoveries/proofs/track_b/wr3_shift_2_n47.model.json` | `discoveries/proofs/track_b/wr3_shift_2_n47.cert.json` |
| `wr3_shift_2_n48` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=2,distinct=true` | 48 | `UNSAT` | `REFUTED` | 144 | 1710 | 16231 | 605870 | 115.237 | 3273.251 | `raw` | `newly-certified-grid-entry` | `true` | `13406d5c58807a3464814137d2dcd61c68f0ec1b49469d0a329f3fd21dd00205` | `discoveries/proofs/track_b/wr3_shift_2_n48.cnf` | `discoveries/proofs/track_b/wr3_shift_2_n48.drat` | `discoveries/proofs/track_b/wr3_shift_2_n48.cert.json` |
| `wr3_shift_3_n60` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=3,distinct=true` | 60 | `SAT` | `PROVED` | 180 | 2592 | 0 | 0 | 3.949 | 97.172 | `raw` | `newly-certified-grid-entry` | `true` | `fd1e21503e691a4d03cda7b467faf4a48fd3d70a4f3bfe8c681fae4efe4d5546` | `discoveries/proofs/track_b/wr3_shift_3_n60.cnf` | `discoveries/proofs/track_b/wr3_shift_3_n60.model.json` | `discoveries/proofs/track_b/wr3_shift_3_n60.cert.json` |
| `wr3_shift_3_n61` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=3,distinct=true` | 61 | `UNSAT` | `REFUTED` | 183 | 2680 | 18197 | 713015 | 138.021 | 3710.431 | `raw` | `newly-certified-grid-entry` | `true` | `242d891e5997290b7b823eef3239b130b5473b6c9eaca64b47057b818d0c1c6c` | `discoveries/proofs/track_b/wr3_shift_3_n61.cnf` | `discoveries/proofs/track_b/wr3_shift_3_n61.drat` | `discoveries/proofs/track_b/wr3_shift_3_n61.cert.json` |
| `wr3_shift_4_n73` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=4,distinct=true` | 73 | `SAT` | `PROVED` | 219 | 3760 | 0 | 0 | 9.323 | 142.883 | `raw` | `newly-certified-grid-entry` | `true` | `3c4f99eebb9e4f1ff74b2ca61a5ba8f239d66bd8d09f85eeb6051cab1a6b650d` | `discoveries/proofs/track_b/wr3_shift_4_n73.cnf` | `discoveries/proofs/track_b/wr3_shift_4_n73.model.json` | `discoveries/proofs/track_b/wr3_shift_4_n73.cert.json` |
| `wr3_shift_4_n74` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=4,distinct=true` | 74 | `UNSAT` | `REFUTED` | 222 | 3866 | 21124 | 873710 | 179.858 | 4700.754 | `raw` | `newly-certified-grid-entry` | `true` | `dc36a003bf914aefbe58c7051f520f71991dbf1d538014bcaab89e198d4cd804` | `discoveries/proofs/track_b/wr3_shift_4_n74.cnf` | `discoveries/proofs/track_b/wr3_shift_4_n74.drat` | `discoveries/proofs/track_b/wr3_shift_4_n74.cert.json` |
| `wr3_shift_5_n86` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=5,distinct=true` | 86 | `SAT` | `PROVED` | 258 | 5144 | 0 | 0 | 5.189 | 199.46 | `raw` | `newly-certified-grid-entry` | `true` | `8cd06fffc638533b560972896c6591f45949018e737468e80efe42ae6e098d4a` | `discoveries/proofs/track_b/wr3_shift_5_n86.cnf` | `discoveries/proofs/track_b/wr3_shift_5_n86.model.json` | `discoveries/proofs/track_b/wr3_shift_5_n86.cert.json` |
| `wr3_shift_5_n87` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=5,distinct=true` | 87 | `UNSAT` | `REFUTED` | 261 | 5268 | 23020 | 1008279 | 239.414 | 5105.668 | `raw` | `newly-certified-grid-entry` | `true` | `9323db9dd8e0aa495d5ed76cfcfd46e668164f26b44cbf6d2b8ad2852cc9a54d` | `discoveries/proofs/track_b/wr3_shift_5_n87.cnf` | `discoveries/proofs/track_b/wr3_shift_5_n87.drat` | `discoveries/proofs/track_b/wr3_shift_5_n87.cert.json` |
| `wr3_shift_6_n99` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=6,distinct=true` | 99 | `SAT` | `PROVED` | 297 | 6744 | 0 | 0 | 13.052 | 263.653 | `raw` | `newly-certified-grid-entry` | `true` | `e4680404c4015285c20b29993333c945b46ab09b76a8c1d94e2ebe501d69bf39` | `discoveries/proofs/track_b/wr3_shift_6_n99.cnf` | `discoveries/proofs/track_b/wr3_shift_6_n99.model.json` | `discoveries/proofs/track_b/wr3_shift_6_n99.cert.json` |
| `wr3_shift_6_n100` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=6,distinct=true` | 100 | `UNSAT` | `REFUTED` | 300 | 6886 | 19653 | 870591 | 193.689 | 4332.112 | `raw` | `newly-certified-grid-entry` | `true` | `2ef2e229d778d9797a0980fcd48ed9822cd4eb2e4b0f5662576e583910779d3a` | `discoveries/proofs/track_b/wr3_shift_6_n100.cnf` | `discoveries/proofs/track_b/wr3_shift_6_n100.drat` | `discoveries/proofs/track_b/wr3_shift_6_n100.cert.json` |
| `wr3_shift_7_n112` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=7,distinct=true` | 112 | `SAT` | `PROVED` | 336 | 8560 | 0 | 0 | 9.742 | 295.994 | `raw` | `newly-certified-grid-entry` | `true` | `b33ba2177dc9f961133514c9787064462cf7abbfef239cad9ab24a1d50ff4758` | `discoveries/proofs/track_b/wr3_shift_7_n112.cnf` | `discoveries/proofs/track_b/wr3_shift_7_n112.model.json` | `discoveries/proofs/track_b/wr3_shift_7_n112.cert.json` |
| `wr3_shift_7_n113` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=7,distinct=true` | 113 | `UNSAT` | `REFUTED` | 339 | 8720 | 23982 | 1123569 | 207.619 | 5655.993 | `raw` | `newly-certified-grid-entry` | `true` | `2bf7df45bb643ecfce6c80a3b0907f901669a2ef7251b9b256b0a23d7338f358` | `discoveries/proofs/track_b/wr3_shift_7_n113.cnf` | `discoveries/proofs/track_b/wr3_shift_7_n113.drat` | `discoveries/proofs/track_b/wr3_shift_7_n113.cert.json` |
| `wr3_shift_8_n125` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=8,distinct=true` | 125 | `SAT` | `PROVED` | 375 | 10592 | 0 | 0 | 11.982 | 359.593 | `raw` | `newly-certified-grid-entry` | `true` | `f72ed7bc9b92034fff39d822aea39fc6ca1da0da332f7a2583bf3a1c0ca05d03` | `discoveries/proofs/track_b/wr3_shift_8_n125.cnf` | `discoveries/proofs/track_b/wr3_shift_8_n125.model.json` | `discoveries/proofs/track_b/wr3_shift_8_n125.cert.json` |
| `wr3_shift_8_n126` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=8,distinct=true` | 126 | `UNSAT` | `REFUTED` | 378 | 10770 | 21185 | 989151 | 199.843 | 4844.39 | `raw` | `newly-certified-grid-entry` | `true` | `97b79bd3dfe01b1e51d35b7572f205eabf4c5689115200f43b0e8127a277b637` | `discoveries/proofs/track_b/wr3_shift_8_n126.cnf` | `discoveries/proofs/track_b/wr3_shift_8_n126.drat` | `discoveries/proofs/track_b/wr3_shift_8_n126.cert.json` |
| `wr3_shift_9_n138` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=9,distinct=true` | 138 | `SAT` | `PROVED` | 414 | 12840 | 0 | 0 | 21.882 | 440.519 | `raw` | `newly-certified-grid-entry` | `true` | `842de215ac03d792f8f2e473d3efbb636a6877da3dbd22291139ea10b0103f6f` | `discoveries/proofs/track_b/wr3_shift_9_n138.cnf` | `discoveries/proofs/track_b/wr3_shift_9_n138.model.json` | `discoveries/proofs/track_b/wr3_shift_9_n138.cert.json` |
| `wr3_shift_9_n139` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=9,distinct=true` | 139 | `UNSAT` | `REFUTED` | 417 | 13036 | 17104 | 816560 | 157.278 | 3969.846 | `raw` | `newly-certified-grid-entry` | `true` | `5b047b9dd546e2a72cefc82df11af5a40a5a990a6d199796cc7f0a2b90a3551d` | `discoveries/proofs/track_b/wr3_shift_9_n139.cnf` | `discoveries/proofs/track_b/wr3_shift_9_n139.drat` | `discoveries/proofs/track_b/wr3_shift_9_n139.cert.json` |
| `wr3_shift_10_n151` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=10,distinct=true` | 151 | `SAT` | `PROVED` | 453 | 15304 | 0 | 0 | 20.272 | 567.469 | `raw` | `newly-certified-grid-entry` | `true` | `40ca1f7a32be64d23158f8308d2edd950b5b3eed282febb1a44c6ca4288d79b5` | `discoveries/proofs/track_b/wr3_shift_10_n151.cnf` | `discoveries/proofs/track_b/wr3_shift_10_n151.model.json` | `discoveries/proofs/track_b/wr3_shift_10_n151.cert.json` |
| `wr3_shift_10_n152` | `WR_3(x+y+c=z)` | `a=1,b=1,c=1,d=10,distinct=true` | 152 | `UNSAT` | `REFUTED` | 456 | 15518 | 19756 | 926195 | 193.377 | 4723.224 | `raw` | `newly-certified-grid-entry` | `true` | `c5b4216d5b09c48e2e28e60eecdfa576e3ede570576d0d0cd6e3c3b24782d7a3` | `discoveries/proofs/track_b/wr3_shift_10_n152.cnf` | `discoveries/proofs/track_b/wr3_shift_10_n152.drat` | `discoveries/proofs/track_b/wr3_shift_10_n152.cert.json` |

---

## 5. Track C — Literature Validation Anchors

**Scope:** 12 exactness pairs (24 entries), all `proof_mode: "raw"`, all `literature-validated`, spanning 5 families: `R_3(x+ky=z)` (4 pairs), `R_3(x+y=3z)` (1 pair), `W(2;3,6)` (1 pair), `W(2;4,4)` (1 pair), and `WR_2(x+y+c=z)` (5 pairs).

### 5.1 Track C — Exactness Pair Summary (12 pairs, zero skipped cells)

| # | Family | Params | SAT `n` | SAT Vars / Clauses | SAT `solve_ms` / `verify_ms` | UNSAT `n` | UNSAT Vars / Clauses | `rup_clauses` | `drat_bytes` | UNSAT `solve_ms` / `verify_ms` | `proof_mode` | `literature_status` | `literature_ref` |
| ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| 1 | `R_3(x+ky=z)` | `a=1,b=1,c=1,d=0,distinct=false` | 13 | 39 / 178 | 1.482 / 15.099 | 14 | 42 / 203 | 200 | 3,736 | 4.353 / 30.824 | `raw` | `literature-validated` | Schur S(3)=13 |
| 2 | `R_3(x+ky=z)` | `a=1,b=2,c=1,d=0,distinct=false` | 42 | 126 / 1,428 | 2.968 / 53.678 | 43 | 129 / 1,495 | 743 | 19,020 | 21.675 / 141.757 | `raw` | `literature-validated` | Beeler & O'Neil / literature anchor |
| 3 | `R_3(x+ky=z)` | `a=1,b=3,c=1,d=0,distinct=false` | 93 | 279 / 4,557 | 5.160 / 155.496 | 94 | 282 / 4,654 | 1,732 | 53,454 | 33.543 / 406.068 | `raw` | `literature-validated` | Literature anchor R_3(x+3y=z)=94 |
| 4 | `R_3(x+ky=z)` | `a=1,b=4,c=1,d=0,distinct=false` | 172 | 516 / 11,524 | 17.299 / 408.853 | 173 | 519 / 11,657 | 2,950 | 104,301 | 82.334 / 1063.820 | `raw` | `literature-validated` | Literature anchor R_3(x+4y=z)=173 |
| 5 | `R_3(x+y=3z)` | `a=1,b=1,c=3,d=0,distinct=false` | 53 | 159 / 1,643 | 3.031 / 69.801 | 54 | 162 / 1,701 | 154 | 3,628 | 9.710 / 95.155 | `raw` | `literature-validated` | Literature anchor R_3(x+y=3z)=54 |
| 6 | `W(2;3,6)` | `ks=[3,6]` | 31 | 62 / 368 | 7.171 / 27.605 | 32 | 64 / 391 | 432 | 11,790 | 7.649 / 79.050 | `raw` | `literature-validated` | Landman & Robertson W(2;3,6)=32 |
| 7 | `W(2;4,4)` | `ks=[4,4]` | 34 | 68 / 420 | 2.111 / 32.174 | 35 | 70 / 444 | 538 | 14,851 | 4.921 / 88.892 | `raw` | `literature-validated` | Chvatal W(2;4,4)=35 |
| 8 | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=0,distinct=true` | 8 | 16 / 40 | 1.262 / 9.449 | 9 | 18 / 50 | 13 | 100 | 0.858 / 7.700 | `raw` | `literature-validated` | WS(2)=8 |
| 9 | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=1,distinct=true` | 11 | 22 / 62 | 0.531 / 7.403 | 12 | 24 / 74 | 15 | 119 | 1.961 / 8.684 | `raw` | `literature-validated` | WR_2 shift check |
| 10 | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=2,distinct=true` | 15 | 30 / 102 | 2.495 / 11.196 | 16 | 32 / 116 | 15 | 115 | 1.366 / 11.154 | `raw` | `literature-validated` | WR_2 shift check |
| 11 | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=3,distinct=true` | 19 | 38 / 150 | 0.457 / 14.555 | 20 | 40 / 168 | 15 | 115 | 1.768 / 12.670 | `raw` | `literature-validated` | WR_2 shift check |
| 12 | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=4,distinct=true` | 23 | 46 / 208 | 0.545 / 13.652 | 24 | 48 / 228 | 15 | 115 | 1.541 / 17.478 | `raw` | `literature-validated` | WR_2 shift check |

### 5.2 Track C — Complete Verbatim Entry Manifest (24 entries, all fields & paths)

| `id` | `family` | `params` | `n` | `verdict` | `status` | `vars` | `clauses` | `rup_clauses` | `drat_bytes` | `solve_ms` | `verify_ms` | `proof_mode` | `literature_status` | `verified_by_noether_verify` | `cert_digest` | `cnf_path` | `model_path` / `drat_path` | `cert_path` |
| --- | --- | --- | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | --- | --- | --- | --- | --- |
| `r3_x_1y_z_n13` | `R_3(x+ky=z)` | `a=1,b=1,c=1,d=0,distinct=false` | 13 | `SAT` | `PROVED` | 39 | 178 | 0 | 0 | 1.482 | 15.099 | `raw` | `literature-validated` | `true` | `b30f9dfb96bde4e46db3dbc6a1f1e76f9bbae3806317373be863d44ac66bca88` | `discoveries/proofs/track_c/r3_x_1y_z_n13.cnf` | `discoveries/proofs/track_c/r3_x_1y_z_n13.model.json` | `discoveries/proofs/track_c/r3_x_1y_z_n13.cert.json` |
| `r3_x_1y_z_n14` | `R_3(x+ky=z)` | `a=1,b=1,c=1,d=0,distinct=false` | 14 | `UNSAT` | `REFUTED` | 42 | 203 | 200 | 3736 | 4.353 | 30.824 | `raw` | `literature-validated` | `true` | `07af2cd96ac30e6eff49ea4cf0cdc0d9492e96bc93b4af6275470ff07b3fb64c` | `discoveries/proofs/track_c/r3_x_1y_z_n14.cnf` | `discoveries/proofs/track_c/r3_x_1y_z_n14.drat` | `discoveries/proofs/track_c/r3_x_1y_z_n14.cert.json` |
| `r3_x_2y_z_n42` | `R_3(x+ky=z)` | `a=1,b=2,c=1,d=0,distinct=false` | 42 | `SAT` | `PROVED` | 126 | 1428 | 0 | 0 | 2.968 | 53.678 | `raw` | `literature-validated` | `true` | `6784f23cf084edf1c75d3520ba2a8820e53f5ab90341973d956fa0f001cbef3a` | `discoveries/proofs/track_c/r3_x_2y_z_n42.cnf` | `discoveries/proofs/track_c/r3_x_2y_z_n42.model.json` | `discoveries/proofs/track_c/r3_x_2y_z_n42.cert.json` |
| `r3_x_2y_z_n43` | `R_3(x+ky=z)` | `a=1,b=2,c=1,d=0,distinct=false` | 43 | `UNSAT` | `REFUTED` | 129 | 1495 | 743 | 19020 | 21.675 | 141.757 | `raw` | `literature-validated` | `true` | `92a1e9153717405fe9f0cadccfc0796cd6f0f35d8d89541b299f705c873ad42a` | `discoveries/proofs/track_c/r3_x_2y_z_n43.cnf` | `discoveries/proofs/track_c/r3_x_2y_z_n43.drat` | `discoveries/proofs/track_c/r3_x_2y_z_n43.cert.json` |
| `r3_x_3y_z_n93` | `R_3(x+ky=z)` | `a=1,b=3,c=1,d=0,distinct=false` | 93 | `SAT` | `PROVED` | 279 | 4557 | 0 | 0 | 5.16 | 155.496 | `raw` | `literature-validated` | `true` | `5cb4d151584c756457c3d0356026a3b2a6ceda17a3222189c2bf9282f7888fbc` | `discoveries/proofs/track_c/r3_x_3y_z_n93.cnf` | `discoveries/proofs/track_c/r3_x_3y_z_n93.model.json` | `discoveries/proofs/track_c/r3_x_3y_z_n93.cert.json` |
| `r3_x_3y_z_n94` | `R_3(x+ky=z)` | `a=1,b=3,c=1,d=0,distinct=false` | 94 | `UNSAT` | `REFUTED` | 282 | 4654 | 1732 | 53454 | 33.543 | 406.068 | `raw` | `literature-validated` | `true` | `594c77511d1f8cd1170f7e5b46e822945edbdaf794574082142f9cfa59410a33` | `discoveries/proofs/track_c/r3_x_3y_z_n94.cnf` | `discoveries/proofs/track_c/r3_x_3y_z_n94.drat` | `discoveries/proofs/track_c/r3_x_3y_z_n94.cert.json` |
| `r3_x_4y_z_n172` | `R_3(x+ky=z)` | `a=1,b=4,c=1,d=0,distinct=false` | 172 | `SAT` | `PROVED` | 516 | 11524 | 0 | 0 | 17.299 | 408.853 | `raw` | `literature-validated` | `true` | `100d8e9ff62cb4a6de52730067dda8a0cbad695620b24605942015b89d17445a` | `discoveries/proofs/track_c/r3_x_4y_z_n172.cnf` | `discoveries/proofs/track_c/r3_x_4y_z_n172.model.json` | `discoveries/proofs/track_c/r3_x_4y_z_n172.cert.json` |
| `r3_x_4y_z_n173` | `R_3(x+ky=z)` | `a=1,b=4,c=1,d=0,distinct=false` | 173 | `UNSAT` | `REFUTED` | 519 | 11657 | 2950 | 104301 | 82.334 | 1063.82 | `raw` | `literature-validated` | `true` | `123ce63f4d190aa272b8be0fdae38cd88b466aff978e17e06c0603ba8a8e7b91` | `discoveries/proofs/track_c/r3_x_4y_z_n173.cnf` | `discoveries/proofs/track_c/r3_x_4y_z_n173.drat` | `discoveries/proofs/track_c/r3_x_4y_z_n173.cert.json` |
| `r3_x_y_3z_n53` | `R_3(x+y=3z)` | `a=1,b=1,c=3,d=0,distinct=false` | 53 | `SAT` | `PROVED` | 159 | 1643 | 0 | 0 | 3.031 | 69.801 | `raw` | `literature-validated` | `true` | `6c987637f93e682efa7f46dcfd6e6874580b50fe853628450894a7337f4fc17d` | `discoveries/proofs/track_c/r3_x_y_3z_n53.cnf` | `discoveries/proofs/track_c/r3_x_y_3z_n53.model.json` | `discoveries/proofs/track_c/r3_x_y_3z_n53.cert.json` |
| `r3_x_y_3z_n54` | `R_3(x+y=3z)` | `a=1,b=1,c=3,d=0,distinct=false` | 54 | `UNSAT` | `REFUTED` | 162 | 1701 | 154 | 3628 | 9.71 | 95.155 | `raw` | `literature-validated` | `true` | `e28b2eec2e8c6aedaf3a7216064432bf4328c3d700f0f1fb3083425fa4808204` | `discoveries/proofs/track_c/r3_x_y_3z_n54.cnf` | `discoveries/proofs/track_c/r3_x_y_3z_n54.drat` | `discoveries/proofs/track_c/r3_x_y_3z_n54.cert.json` |
| `vdw_2_3_6_n31` | `W(2;3,6)` | `ks=[3,6]` | 31 | `SAT` | `PROVED` | 62 | 368 | 0 | 0 | 7.171 | 27.605 | `raw` | `literature-validated` | `true` | `44c9c2a8870c44f15422917ff83955fb1eceb8ce434a476bf67ed6fc7fbb0ce0` | `discoveries/proofs/track_c/vdw_2_3_6_n31.cnf` | `discoveries/proofs/track_c/vdw_2_3_6_n31.model.json` | `discoveries/proofs/track_c/vdw_2_3_6_n31.cert.json` |
| `vdw_2_3_6_n32` | `W(2;3,6)` | `ks=[3,6]` | 32 | `UNSAT` | `REFUTED` | 64 | 391 | 432 | 11790 | 7.649 | 79.05 | `raw` | `literature-validated` | `true` | `4ab1c8b940d038f39cdf5c48ab1464fc0628cc828f1079828d7ccced608b397f` | `discoveries/proofs/track_c/vdw_2_3_6_n32.cnf` | `discoveries/proofs/track_c/vdw_2_3_6_n32.drat` | `discoveries/proofs/track_c/vdw_2_3_6_n32.cert.json` |
| `vdw_2_4_4_n34` | `W(2;4,4)` | `ks=[4,4]` | 34 | `SAT` | `PROVED` | 68 | 420 | 0 | 0 | 2.111 | 32.174 | `raw` | `literature-validated` | `true` | `b0eb48d462cacfef4ca70d7a3236689dde01b3beb1f1d52571d2769dbd1e6917` | `discoveries/proofs/track_c/vdw_2_4_4_n34.cnf` | `discoveries/proofs/track_c/vdw_2_4_4_n34.model.json` | `discoveries/proofs/track_c/vdw_2_4_4_n34.cert.json` |
| `vdw_2_4_4_n35` | `W(2;4,4)` | `ks=[4,4]` | 35 | `UNSAT` | `REFUTED` | 70 | 444 | 538 | 14851 | 4.921 | 88.892 | `raw` | `literature-validated` | `true` | `a5a66bd13557bec8d56112dadc99bd801b9f169a7fabc670986bedd8e9384d2c` | `discoveries/proofs/track_c/vdw_2_4_4_n35.cnf` | `discoveries/proofs/track_c/vdw_2_4_4_n35.drat` | `discoveries/proofs/track_c/vdw_2_4_4_n35.cert.json` |
| `wr2_shift_0_n8` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=0,distinct=true` | 8 | `SAT` | `PROVED` | 16 | 40 | 0 | 0 | 1.262 | 9.449 | `raw` | `literature-validated` | `true` | `0fac05494a367a73117b54589588f1413cf0437148b956d13eeb87c6631b4985` | `discoveries/proofs/track_c/wr2_shift_0_n8.cnf` | `discoveries/proofs/track_c/wr2_shift_0_n8.model.json` | `discoveries/proofs/track_c/wr2_shift_0_n8.cert.json` |
| `wr2_shift_0_n9` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=0,distinct=true` | 9 | `UNSAT` | `REFUTED` | 18 | 50 | 13 | 100 | 0.858 | 7.7 | `raw` | `literature-validated` | `true` | `0b7c26090da3ed95bed9b2c7a4d345358ccbddad44dab229d1bde2b058f08429` | `discoveries/proofs/track_c/wr2_shift_0_n9.cnf` | `discoveries/proofs/track_c/wr2_shift_0_n9.drat` | `discoveries/proofs/track_c/wr2_shift_0_n9.cert.json` |
| `wr2_shift_1_n11` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=1,distinct=true` | 11 | `SAT` | `PROVED` | 22 | 62 | 0 | 0 | 0.531 | 7.403 | `raw` | `literature-validated` | `true` | `f1c5c92e90482554490a38c85502de203fa7bc68f8e88794c58485c1824f18c7` | `discoveries/proofs/track_c/wr2_shift_1_n11.cnf` | `discoveries/proofs/track_c/wr2_shift_1_n11.model.json` | `discoveries/proofs/track_c/wr2_shift_1_n11.cert.json` |
| `wr2_shift_1_n12` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=1,distinct=true` | 12 | `UNSAT` | `REFUTED` | 24 | 74 | 15 | 119 | 1.961 | 8.684 | `raw` | `literature-validated` | `true` | `587ed2e3540d212855329f24a772b5e8ad50ea78d5772dd031f6eaa41f88b338` | `discoveries/proofs/track_c/wr2_shift_1_n12.cnf` | `discoveries/proofs/track_c/wr2_shift_1_n12.drat` | `discoveries/proofs/track_c/wr2_shift_1_n12.cert.json` |
| `wr2_shift_2_n15` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=2,distinct=true` | 15 | `SAT` | `PROVED` | 30 | 102 | 0 | 0 | 2.495 | 11.196 | `raw` | `literature-validated` | `true` | `971de19d6adfacb740089708fdd6bef54f34e7b4b9569de3e57fe89cb7c8fa61` | `discoveries/proofs/track_c/wr2_shift_2_n15.cnf` | `discoveries/proofs/track_c/wr2_shift_2_n15.model.json` | `discoveries/proofs/track_c/wr2_shift_2_n15.cert.json` |
| `wr2_shift_2_n16` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=2,distinct=true` | 16 | `UNSAT` | `REFUTED` | 32 | 116 | 15 | 115 | 1.366 | 11.154 | `raw` | `literature-validated` | `true` | `c5fbfcdfb907b9aafcfdd588cb1a1be4b6b6924c9d8822381ffeb115d61e3a17` | `discoveries/proofs/track_c/wr2_shift_2_n16.cnf` | `discoveries/proofs/track_c/wr2_shift_2_n16.drat` | `discoveries/proofs/track_c/wr2_shift_2_n16.cert.json` |
| `wr2_shift_3_n19` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=3,distinct=true` | 19 | `SAT` | `PROVED` | 38 | 150 | 0 | 0 | 0.457 | 14.555 | `raw` | `literature-validated` | `true` | `77df18e7740aa485236c28eaa354c03b8043b6280db44ab147ac37ca2c86e39e` | `discoveries/proofs/track_c/wr2_shift_3_n19.cnf` | `discoveries/proofs/track_c/wr2_shift_3_n19.model.json` | `discoveries/proofs/track_c/wr2_shift_3_n19.cert.json` |
| `wr2_shift_3_n20` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=3,distinct=true` | 20 | `UNSAT` | `REFUTED` | 40 | 168 | 15 | 115 | 1.768 | 12.67 | `raw` | `literature-validated` | `true` | `ea07610d486464bbbc3b73844f161f78892a6acaf5c25bbdae5e834ec59bd345` | `discoveries/proofs/track_c/wr2_shift_3_n20.cnf` | `discoveries/proofs/track_c/wr2_shift_3_n20.drat` | `discoveries/proofs/track_c/wr2_shift_3_n20.cert.json` |
| `wr2_shift_4_n23` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=4,distinct=true` | 23 | `SAT` | `PROVED` | 46 | 208 | 0 | 0 | 0.545 | 13.652 | `raw` | `literature-validated` | `true` | `f07415d945586be2ed0485bdaa7c5836c9f9d4f801b1982f463a0f7a3ebb18bf` | `discoveries/proofs/track_c/wr2_shift_4_n23.cnf` | `discoveries/proofs/track_c/wr2_shift_4_n23.model.json` | `discoveries/proofs/track_c/wr2_shift_4_n23.cert.json` |
| `wr2_shift_4_n24` | `WR_2(x+y+c=z)` | `a=1,b=1,c=1,d=4,distinct=true` | 24 | `UNSAT` | `REFUTED` | 48 | 228 | 15 | 115 | 1.541 | 17.478 | `raw` | `literature-validated` | `true` | `9ad04c63cc4c6288d4852ed96b48ca193cd79b39ebb92e24a8c544c44a458c56` | `discoveries/proofs/track_c/wr2_shift_4_n24.cnf` | `discoveries/proofs/track_c/wr2_shift_4_n24.drat` | `discoveries/proofs/track_c/wr2_shift_4_n24.cert.json` |

---

## 6. Independent Verification Summary

Verbatim record from [`discoveries/verify_report.txt`](verify_report.txt) (SHA-256: `b6f7310f973b82dfb20fb537807618d80105aa1744ab03e450433dcb78803452`):

```text
========================================================================
NOETHER v3.0 — REPRODUCTION & VERIFICATION REPORT
========================================================================
Timestamp (UTC):        2026-12-20T21:02:37Z
Repository:             /home/antigravity/noether
Git Revision:           unavailable
OS / Kernel:            Linux 6.18.65 x86_64
CPU:                    Intel(R) Xeon(R) CPU @ 2.00GHz (4 vCPU)
Memory:                 15.64 GiB
Go Version:             go version go1.24.3 linux/amd64
Build Mode:             CGO_ENABLED=0 (zero external Go dependencies)
bin/noether SHA-256:    d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e
bin/noether-verify SHA: 756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3
Benchmark Mode:         skip-bench (validated existing results.json)
External Tools Present: none
External Tools Absent:  cadical kissat minisat drat-trim cake_lpr z3 cvc5 pdflatex

------------------------------------------------------------------------
STEP RESULTS
------------------------------------------------------------------------
STEP   CHECK                  STATUS TIME     DETAIL
------ ---------------------- ------ -------- ----------------------------------
[1/6]  deps+static-build      PASS   0.90s    zero external deps; noether-verify sha256=756b27caa0d8efe2...
[2/6]  tcb-purity+fuzz        PASS   11.09s   all 6 TCB purity & fuzz tests passed
[3/6]  sat-cnc-benchmarks     PASS   0.55s    existing results.json valid (138 records, skipped rerun)
[4/6]  ai-conjecture-demo     PASS   1.50s    ai_conjecture_demo.sh + Demo 14 run/verify passed
[5/6]  discovery-verify       PASS   111.66s  84/84 entries (168/168 TCB checks, 0 orphans)
[6/6]  write-verify-report    PASS   -        writing discoveries/verify_report.txt

------------------------------------------------------------------------
DISCOVERY CAMPAIGN SUMMARY
------------------------------------------------------------------------
Total Entries Verified: 84 / 84 (failed=0, missing=0)
Exactness Pairs:        42 (SAT=42, UNSAT=42)
Families Covered:       7
Proof Mode Breakdown:
  - raw: 84
Literature Status Breakdown:
  - literature-validated: 28
  - newly-certified-grid-entry: 56
TCB Verification:       single-pass noether-verify (168/168 checks, 252 files, 0 orphans) (total=168, passed=168, failed=0)

------------------------------------------------------------------------
ARTIFACT SIZES
------------------------------------------------------------------------
  bin/noether                      14M
  bin/noether-verify               4.6M
  benchmarks/                      1.5M
  benchmarks/results.json          92K
  discoveries/                     222M
  discoveries/results.json         64K
  discoveries/proofs/              222M
    discoveries/proofs/track_a/    154M
    discoveries/proofs/track_b/    63M
    discoveries/proofs/track_c/    5.0M

========================================================================
OVERALL RESULT: PASS (6 passed, 0 failed, exit 0)
========================================================================
```

**Additional Programmatic Consistency Audit (run during report generation):**
- `discoveries/results.json` records parsed: **84** (42 `SAT`/`PROVED`, 42 `UNSAT`/`REFUTED`).
- All **84 / 84** entries have `proof_mode: "raw"` and `verified_by_noether_verify: true`.
- Referenced proof artifacts verified present on disk: **252 / 252** (`0` missing, `0` orphaned files under `discoveries/proofs/`).
- Every UNSAT entry's `drat_bytes` matches its on-disk `.drat` file size byte-for-byte (**0** mismatches; total **36,803,113** bytes).
- Live SHA-256 of `bin/noether-verify` (`756b27caa0d8efe2984baa007dbf1ebaf70e0986933b067a233e509835b712b3`) and `bin/noether` (`d8b45386e3b40acdb4d0766f089e79837fb2ec34e862b17a298794cd83e11a7e`) match `discoveries/verify_report.txt` identically.
- `bin/noether-verify --tcb-info` confirms `go1.24.3 (linux/amd64)`, `external_deps: 0 (zero_external_deps=true)`, and 6 TCB packages (`noether/cmd/noether-verify`, `noether/internal/diag`, `noether/internal/drat`, `noether/internal/kernel`, `noether/internal/num`, `noether/internal/sat/rup`).

---

## 7. Reproducibility & External Audit Commands

All commands below assume working directory `/home/antigravity/noether` (repository root).

### 7.1 One-Command Full Reproduction & Verification

```bash
# Re-verify existing benchmarks + TCB purity/fuzz + AI demo + all 84 discovery entries
./scripts/reproduce_paper.sh --skip-bench

# Full run including re-executing benchmarks/run_benchmarks.sh
./scripts/reproduce_paper.sh
```

### 7.2 Standalone TCB Verifier (`bin/noether-verify`)

```bash
# Inspect TCB metadata, SHA-256, and zero-external-dependency status
./bin/noether-verify --tcb-info

# Batch-verify every certificate, model, and DRAT proof in discoveries/proofs/
./bin/noether-verify --batch discoveries/proofs

# Verify a single SAT witness (example: Track A WS(3)=23 anchor)
./bin/noether-verify --cert discoveries/proofs/track_a/wr3_1_1_1_n23.cert.json
./bin/noether-verify --dimacs discoveries/proofs/track_a/wr3_1_1_1_n23.cnf --model discoveries/proofs/track_a/wr3_1_1_1_n23.model.json

# Verify a single UNSAT raw RUP/DRAT refutation (example: Track A WS(3)=23 upper bound n=24)
./bin/noether-verify --cert discoveries/proofs/track_a/wr3_1_1_1_n24.cert.json
./bin/noether-verify --dimacs discoveries/proofs/track_a/wr3_1_1_1_n24.cnf --drat discoveries/proofs/track_a/wr3_1_1_1_n24.drat

# Verify a Track B 13c+22 instance (example: c=10 -> SAT n=151, UNSAT n=152)
./bin/noether-verify --dimacs discoveries/proofs/track_b/wr3_shift_10_n151.cnf --model discoveries/proofs/track_b/wr3_shift_10_n151.model.json
./bin/noether-verify --dimacs discoveries/proofs/track_b/wr3_shift_10_n152.cnf --drat discoveries/proofs/track_b/wr3_shift_10_n152.drat

# Verify the results.json SHA-256 digest
sha256sum discoveries/results.json discoveries/verify_report.txt bin/noether bin/noether-verify
```

### 7.3 Optional External DRAT Audit (`drat-trim` / `cake_lpr`)

Note: external tools `cadical`, `kissat`, `minisat`, `drat-trim`, `cake_lpr`, `z3`, `cvc5`, and `pdflatex` were **not installed** in the generation host environment (as recorded in `discoveries/verify_report.txt`). On any machine with `drat-trim` or `cake_lpr` installed, every UNSAT `.cnf`/`.drat` pair can be independently audited directly because all proofs use `proof_mode: "raw"` (no symmetry breaking):

```bash
# Example with drat-trim (standard text DRAT format)
drat-trim discoveries/proofs/track_a/wr3_1_1_1_n24.cnf discoveries/proofs/track_a/wr3_1_1_1_n24.drat

# Example with CakeML-verified cake_lpr (first emit an LRAT hint file via drat-trim -L)
drat-trim discoveries/proofs/track_a/wr3_1_1_1_n24.cnf discoveries/proofs/track_a/wr3_1_1_1_n24.drat -L wr3_1_1_1_n24.lrat
cake_lpr discoveries/proofs/track_a/wr3_1_1_1_n24.cnf wr3_1_1_1_n24.lrat

# Sweep all 42 UNSAT pairs with drat-trim
for drat in discoveries/proofs/*/*.drat; do
  cnf="${drat%.drat}.cnf"
  drat-trim "$cnf" "$drat" || exit 1
done
```
