# Level 3 Submission & Outreach Guide — `D_3(k) = R(x + 2y = kz, 3; distinct)`

This guide contains every remaining human step to move **Noether** from **Level 2 (externally validated tool)** to **Level 3 (independently confirmed original result)** — honestly, with zero overclaiming.

---

## 1. Upload the Artifact to Zenodo (Permanent Citable DOI)

1. Build (or confirm) the verified submission bundle:
   ```bash
   ./scripts/build_submission_bundle.sh v4.0.0
   ```
   Output: `/tmp/noether-rado-d3-v4.0.0.tar.gz` (`SHA256SUMS.txt` verified inside).
2. Create a new **Dataset** upload at https://zenodo.org/uploads/new.
3. Upload `/tmp/noether-rado-d3-v4.0.0.tar.gz`.
4. Copy the metadata fields from [`.zenodo.json`](../.zenodo.json) (title, description, keywords, license `Apache-2.0`, version `4.0.0`, related repository URL `https://github.com/seven0070/noether/tree/v4.0.0`).
5. Publish to mint a permanent DOI (`10.5281/zenodo.XXXXXXX`), and record that DOI in `paper/distinct_rado_x2y.md` and `discoveries/autonomous/RESULTS.md`.

---

## 2. Independent Verification Commands (For Any Reviewer)

A reviewer does **not** have to trust Noether's solver or encoder:

```bash
# 1. Check file checksums
sha256sum -c SHA256SUMS.txt

# 2. Independently re-verify all 7 UNSAT proofs with drat-trim
for f in proofs/*.drat; do drat-trim "${f%.drat}.cnf" "$f"; done

# 3. Independently type-check all exported finite coloring witnesses in Lean 4
for f in lean/*.lean; do lean "$f"; done
```

---

## 3. Humble Researcher Outreach Email Template

Suggested recipients (authors of the directly related literature recorded in [`discoveries/autonomous/LITERATURE.md`](../discoveries/autonomous/LITERATURE.md)):
- **Alexander Towell** (2-color distinct-variable `x + 2y = kz` & 3-color distinct `x + y = kz`, DOIs `10.5281/zenodo.20636179`, `10.5281/zenodo.23497759`)
- **Yuan Chang / Jesús A. De Loera / William J. Wesley** (ordinary 3-color `x + 2y = kz` and Lemma 3.1, arXiv:`2210.03262`)
- **Lou Jean Philippe Sario** (ordinary 3-color `ax + by = cz`, DOI `10.5281/zenodo.24497791`)

> **Subject:** Question on 3-color distinct-variable Rado numbers for `x + 2y = kz` (with DRAT + Lean 4 witnesses)
>
> Dear [Name],
>
> Thank you for your work on [specific paper/DOI from LITERATURE.md].
>
> While testing an open-source proof-carrying computation tool (Noether, https://github.com/seven0070/noether), I ran a raw SAT search (no symmetry breaking) for the **3-color pairwise-distinct** Rado numbers $D_3(k) = R(x + 2y = kz, 3; \text{distinct})$ and obtained the following candidate values for the finite cases:
>
> - $k = 1$: `58` (ordinary comparison: `43`)
> - $k = 2$: `24` (ordinary: `14`)
> - $k = 3$: `29` (ordinary: `1`)
> - $k = 5$: `85` (ordinary: `45`)
> - $k = 6$: `88` (ordinary: `40`)
> - $k = 7$: `183` (ordinary: `171`)
> - $k = 8$: `786` (before the Lemma 3.1 transition at $k \ge 9$)
>
> (With $k = 4$ and $k \ge 9$ infinite directly from Chang, De Loera, and Wesley's published lemmas.)
>
> All 7 lower-bound colorings are exported as standalone Lean 4 files, all 7 upper-bound DRAT proofs verify under `drat-trim` (and `cake_lpr`), and the full reproducible bundle is archived at [Zenodo DOI]. I am **not** making any priority claim yet.
>
> If you have a moment, I would be very grateful to know:
> 1. Are any or all of these 7 finite 3-color distinct-variable values already known in the literature?
> 2. Do you notice any flaw in the encoding or statement?
>
> Thank you for your time and for your work in this area.
>
> Best regards,  
> [Your Name]

---

## 4. Level 3 Completion Checklist

- [x] Standalone minimal TCB verifier (`bin/noether-verify`, 0 external Go deps)
- [x] Independent `drat-trim` verification of all 49/49 stored `.drat` proofs
- [x] Live external solver validation (`kissat 4.0.5`, `cadical 3.1.1`)
- [x] Independent DIMACS reconstruction + self-tests (`scripts/check_distinct_rado.sh`)
- [x] Lean 4 export of all 7 finite witnesses (`lean/d3_k*.lean`)
- [x] Lean 4 type-checking verified in **Lean 4.37.1 — 8/8 PURE KERNEL** (ZERO `native_decide`, ZERO `sorry`, axioms strictly `[propext, Classical.choice, Quot.sound]` for the `omega` proofs): `d3_k1_n57` (`9.2s`), `d3_k2_n23` (`1.5s`), `d3_k3_n28` (`2.1s`), `d3_k5_n84` (`11.6s`), `d3_k6_n87` (`11.9s`), `d3_k7_n182` (`57.9s`), **`d3_k8_n785` 9-interval `omega` (`4.2s`)**, and **`r3_k8_n421` ordinary 6-interval `omega` (`1.6s`)**
- [x] Ordinary $R_3(x + 2y = 8z) = 422$ independently verified (`kissat 4.0.5` + `bin/noether-verify` `396ms` + `drat-trim` `0.64s` + pure-kernel Lean 4 `r3_k8_n421.lean`)
- [ ] Zenodo archive uploaded & DOI minted (human step)
- [ ] Researcher confirmation of novelty received (human step)
