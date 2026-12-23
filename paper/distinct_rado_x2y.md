# Exact Three-Color Distinct-Variable Rado Numbers for \(x+2y=kz\)

Working manuscript. The finite values below are certified computational candidates. Novelty is unconfirmed. No priority claim is made. No independent mathematician has confirmed the finite values.

## 1. Introduction

A Rado number is the least integer \(N\) such that every coloring of \(\{1,\ldots,N\}\) contains a monochromatic solution of a given linear equation. Chang, De Loera, and Wesley computed ordinary three-color Rado numbers for many equations \(ax+by=cz\), where the variables need not be distinct.

This manuscript studies the pairwise-distinct variant of one family. Write
\[
D_3(k)=R(x+2y=kz,\ 3;\ \mathrm{distinct})
\]
for the least \(N\) such that every 3-coloring of \(\{1,\ldots,N\}\) contains a monochromatic solution of \(x+2y=kz\) in which \(x\), \(y\), and \(z\) are pairwise distinct.

A repeated checker-gated search produced explicit avoiding colorings and DRAT unsatisfiability proofs for the finite cases \(k=1,2,3,5,6,7,8\). Published lemmas already imply that the ordinary three-color threshold, and therefore the distinct-variable threshold, is infinite for \(k=4\) and for every integer \(k\geq 9\). If the finite certificates and the literature check both stand, these facts give a classification of \(D_3(k)\) for every positive integer \(k\).

The candidate value \(D_3(8)=786\) is the finite case immediately before that published transition. The stored avoiding coloring of \(\{1,\ldots,785\}\) has 113 monochromatic runs. A separate interval coloring of the same interval also avoids, and it extends to a family of at least \(2^{184}\) labeled avoiding colorings.

The mathematical statements in Sections 3 through 7 can be read without the search system. Section 5 records how the upper bounds were certified.

## 2. Definitions

The positive integers are \(\mathbb{N}=\{1,2,3,\ldots\}\). For \(N\in\mathbb{N}\), write \([N]=\{1,\ldots,N\}\).

An ordinary solution of \(x+2y=kz\) in \([N]\) is a triple \((x,y,z)\in[N]^3\) satisfying the equation. A pairwise-distinct solution also satisfies \(x\neq y\), \(x\neq z\), and \(y\neq z\).

The ordinary three-color Rado number \(R_3(x+2y=kz)\) is the least \(N\) such that every 3-coloring of \([N]\) contains a monochromatic ordinary solution, or \(\infty\) if no such \(N\) exists.

The distinct-variable number \(D_3(k)\) uses the same definition with pairwise-distinct solutions. Every pairwise-distinct solution is an ordinary solution, so
\[
D_3(k)\geq R_3(x+2y=kz)
\]
whenever the ordinary number is finite, and \(D_3(k)=\infty\) whenever the ordinary number is infinite.

Some authors call the distinct-variable condition a weak Rado condition. This manuscript uses pairwise distinct for \(x\), \(y\), and \(z\).

A coloring of \([N]\) avoids the equation when it has no monochromatic pairwise-distinct solution in \([N]\). An explicit avoiding coloring of \([N-1]\) proves \(D_3(k)\geq N\). A proof that no such coloring of \([N]\) exists proves \(D_3(k)\leq N\).

## 3. Candidate classification

The following table records the candidate values. Finite upper bounds rest on the certificates in Section 5. Finite lower bounds rest on the colorings in Section 4. Infinite rows are applications of published lemmas, recorded in Section 6.

| \(k\) | Candidate \(D_3(k)\) | Status |
| ---: | --- | --- |
| 1 | 58 | certified candidate, novelty unconfirmed |
| 2 | 24 | certified candidate, novelty unconfirmed |
| 3 | 29 | certified candidate, novelty unconfirmed |
| 4 | \(\infty\) | published ordinary lemma |
| 5 | 85 | certified candidate, novelty unconfirmed |
| 6 | 88 | certified candidate, novelty unconfirmed |
| 7 | 183 | certified candidate, novelty unconfirmed |
| 8 | 786 | certified candidate, novelty unconfirmed |
| \(\geq 9\) | \(\infty\) | published ordinary lemma |

The finite candidates satisfy the ordinary lower bounds recorded by Chang, De Loera, and Wesley, and by Sario for \(k=7\): \(58\geq 43\), \(24\geq 14\), \(29\geq 1\), \(85\geq 45\), \(88\geq 40\), and \(183\geq 171\). For \(k=3\), the ordinary value 1 comes from the non-distinct solution \(x=y=z=1\). For \(k=8\), the checked tables do not publish an ordinary value. A local certificate gives the ordinary threshold 422, and \(786\geq 422\). That local value is not a published table entry.

A literature search dated 2026-12-21 did not find these seven finite distinct-variable values in the sources listed in Section 8. That search was not exhaustive. Absence from those sources is not a priority claim.

## 4. Lower bounds

Each coloring below uses colors \(0\), \(1\), and \(2\). A block \(c:[a,b]\) means that every integer from \(a\) through \(b\) receives color \(c\). A block \(c:a\) colors the single integer \(a\).

These colorings are the stored search witnesses. An independent enumeration found no monochromatic pairwise-distinct solution in any of them.

**\(k=1\), coloring of \([57]\).**  
\(2:[1,3]\ 0:[4,12]\ 2:[13,14]\ 1:[15,31]\ 2:32\ 1:[33,38]\ 2:39\ 1:[40,45]\ 2:[46,47]\ 0:[48,55]\ 2:[56,57]\)

**\(k=2\), coloring of \([23]\).**  
\(0:1\ 2:2\ 0:3\ 2:4\ 1:5\ 2:6\ 0:7\ 1:8\ 0:9\ 1:10\ 2:11\ 1:12\ 0:[13,15]\ 2:16\ 0:[17,19]\ 1:[20,21]\ 2:22\ 1:23\)

**\(k=3\), coloring of \([28]\).**  
\(1:1\ 0:2\ 1:3\ 0:4\ 1:5\ 2:[6,7]\ 1:8\ 0:9\ 2:10\ 0:11\ 1:12\ 0:13\ 2:14\ 1:[15,16]\ 2:17\ 0:18\ 2:19\ 0:20\ 2:21\ 0:22\ 1:23\ 2:24\ 1:25\ 2:26\ 0:27\ 1:28\)

**\(k=5\), coloring of \([84]\).**  
\(0:1\ 2:2\ 1:3\ 0:[4,6]\ 2:[7,8]\ 0:9\ 1:10\ 0:11\ 2:[12,13]\ 0:[14,16]\ 2:[17,18]\ 0:19\ 1:20\ 0:21\ 2:[22,23]\ 0:24\ 1:25\ 0:26\ 1:[27,28]\ 0:[29,31]\ 1:[32,33]\ 0:34\ 1:35\ 0:36\ 1:[37,38]\ 0:39\ 1:40\ 0:41\ 1:[42,43]\ 0:44\ 2:45\ 0:46\ 1:47\ 2:48\ 0:49\ 2:50\ 0:51\ 1:52\ 2:53\ 0:[54,56]\ 1:[57,58]\ 0:59\ 2:60\ 0:61\ 1:62\ 2:63\ 0:64\ 2:65\ 0:66\ 1:67\ 2:68\ 0:69\ 2:70\ 0:71\ 1:72\ 2:73\ 0:74\ 2:75\ 0:76\ 1:[77,78]\ 0:[79,81]\ 1:[82,83]\ 0:84\)

**\(k=6\), coloring of \([87]\).**  
\(1:1\ 0:2\ 1:3\ 2:[4,8]\ 1:9\ 0:[10,20]\ 1:[21,42]\ 2:[43,60]\ 0:61\ 2:[62,68]\ 0:69\ 2:70\ 0:71\ 2:72\ 0:73\ 2:74\ 0:75\ 2:76\ 0:77\ 2:[78,80]\ 0:81\ 2:[82,86]\ 0:87\)

**\(k=7\), coloring of \([182]\).**  
\(0:1\ 1:2\ 0:3\ 2:4\ 0:5\ 1:[6,13]\ 0:14\ 2:[15,35]\ 0:[36,77]\ 1:78\ 0:[79,84]\ 1:[85,86]\ 0:87\ 1:[88,182]\)

**\(k=8\), stored coloring of \([785]\).** The stored witness has 113 color runs. It is the model file `family-3color-x-2y-8z_n785.model.json`. An independent enumeration of the 76,590 pairwise-distinct solutions in \([785]\) found no monochromatic solution. This witness proves \(D_3(8)\geq 786\).

A shorter coloring proves the same lower bound.

| Color | Integers |
| ---: | --- |
| 0 | \(1\), \([3,5]\), \([41,109]\), \(785\) |
| 1 | \(2\), \([6,14]\), \([110,293]\) |
| 2 | \([15,40]\), \([294,784]\) |

This interval coloring is not the stored witness. After the best renaming of the three colors, the stored witness still differs from the interval coloring on 52 integers.

The interval coloring has exactly four monochromatic ordinary solutions in \([785]\):
\[
(2,7,2),\quad (12,2,2),\quad (40,40,15),\quad (784,784,294).
\]
Each of those triples repeats a variable. An enumeration of all pairwise-distinct solutions found no monochromatic distinct solution. Therefore the interval coloring also proves
\[
D_3(8)\geq 786.
\]

## 5. Upper bounds

For each finite candidate \(N=D_3(k)\), the search exported a Boolean formula whose satisfying assignments are exactly the 3-colorings of \([N]\) with no monochromatic pairwise-distinct solution of \(x+2y=kz\). The formula uses one Boolean variable for each pair consisting of an integer in \([N]\) and a color. Each integer is required to receive exactly one color. Each pairwise-distinct solution contributes three clauses, one for each color, forbidding that solution from being monochromatic.

Two solutions that use the same three integers produce the same three clauses. The stored formulas keep one copy of each clause.

An independent reconstruction rebuilt each stored formula for
\[
N\in\{57,58,23,24,28,29,84,85,87,88,182,183,785,786\}
\]
from the equation alone. In every case the reconstructed clause set matched the stored DIMACS file.

For each finite upper-bound instance, a DRAT proof of unsatisfiability is stored beside the formula. `drat-trim` printed `s VERIFIED` for the seven formulas at \(N=58,24,29,85,88,183,786\). The repository verifier `bin/noether-verify` checks the same proofs. A verified proof shows that the corresponding formula has no satisfying assignment. Combined with the encoding check, this shows that every 3-coloring of that \([N]\) contains a monochromatic pairwise-distinct solution.

The search procedure itself is not part of the proof. The proof is the coloring for the lower bound, and the formula together with the DRAT proof for the upper bound.

The search system used to produce the certificates is Noether. Its encoder and solver are not trusted in the recheck. The recheck uses the stored formula, an independent reconstruction of that formula, a DRAT checker, and a direct enumeration of arithmetic solutions.

## 6. Infinite cases

Chang, De Loera, and Wesley, Lemma 3.1, give algebraic conditions under which \(a_1x_1+\cdots+a_{m-1}x_{m-1}=a_mx_m\) is not \(k\)-regular. For three colors, condition (ii) includes the inequality \(a+b\leq\sqrt{ac}\) for an equation \(ax+by=cz\) with \(a\leq b\). For \(x+2y=kz\), that inequality is \(3\leq\sqrt{k}\), which holds for every integer \(k\geq 9\). The lemma supplies a 3-coloring of the positive integers with no monochromatic ordinary solution. The same coloring has no monochromatic pairwise-distinct solution, so \(D_3(k)=\infty\) for every integer \(k\geq 9\).

The hypothesis fails at \(k=8\), where \(\sqrt{8}<3\).

For \(k=4\), the same paper proves that the ordinary three-color threshold is infinite, by the 2-adic coloring \(\chi(n)=v_2(n)\bmod 3\). Example 3.3 and Lemma 3.4 give that ordinary result. The distinct-variable threshold is infinite for the same reason. The valuation argument also applies whenever \(v_2(k)\equiv 2\pmod{3}\). Those later coefficients are already covered by the \(k\geq 9\) case when they are at least 9, and the remaining case in that congruence class below 9 is \(k=4\).

These infinite conclusions are applications of published lemmas. They are not new theorems.

## 7. Extremal structure for \(k=8\)

Let \(C_0\) be the interval coloring of \([785]\) in Section 4. Let \(F\) be the set of odd integers from 417 through 783. Then \(|F|=184\).

**Proposition.** Every coloring of \([785]\) that agrees with \(C_0\) outside \(F\), and that colors each element of \(F\) with color 0 or color 2, has no monochromatic pairwise-distinct solution of \(x+2y=8z\).

**Proof.** The coloring \(C_0\) itself avoids. Consider a coloring \(C\) as in the statement, and suppose \((x,y,z)\) is a pairwise-distinct solution that is monochromatic under \(C\).

If none of \(x\), \(y\), and \(z\) lies in \(F\), then \(C\) and \(C_0\) agree on the triple, so the triple is monochromatic under \(C_0\), which is impossible.

It remains to rule out a monochromatic solution that meets \(F\).

The integer \(x=8z-2y\) is even, and every element of \(F\) is odd, so \(x\notin F\).

If \(z\in F\), then \(z\geq 417\), so \(8z\geq 3336\). Every solution in \([785]\) satisfies \(x+2y\leq 785+2\cdot 785=2355\). Thus \(8z>x+2y\), and \(z\notin F\).

The only remaining possibility is \(y\in F\), with \(x\notin F\) and \(z\notin F\). Then \(y\geq 417\) and \(y\) is odd, so
\[
8z=x+2y\geq 1+2\cdot 417=835,
\]
and \(z\geq 105\). Also \(y\leq 783\), so
\[
8z=x+2y\leq 785+2\cdot 783=2351,
\]
and \(z\leq 293\). Thus \(z\in[105,293]\). No element of \(F\) lies in that interval, which agrees with \(z\notin F\).

If \(C(y)=2\), then \(C(z)=2\). Outside \(F\), color 2 occupies \([15,40]\) and \([294,784]\). No integer in \([105,293]\) has color 2. This case is impossible.

If \(C(y)=0\), then \(C(z)=0\). Outside \(F\), the only integers of color 0 in \([105,293]\) are \(105,106,107,108,109\). For such a \(z\) and for \(y\geq 417\),
\[
x=8z-2y\leq 8\cdot 109-2\cdot 417=38.
\]
Also \(x\) is positive, so \(x\in[2,38]\). Because \(y\) is odd, \(x=8z-2y=2(4z-y)\) and \(4z-y\) is odd, so \(x\equiv 2\pmod{4}\). The only even integer of color 0 in \([1,38]\) is \(4\), and \(4\equiv 0\pmod{4}\). Thus \(x\) does not have color 0. This case is impossible.

Therefore no monochromatic pairwise-distinct solution meets \(F\), and no monochromatic pairwise-distinct solution avoids \(F\). The coloring \(C\) avoids.

The 184 elements of \(F\) may be colored independently. The construction therefore yields at least \(2^{184}\) labeled avoiding colorings of \([785]\).

The same argument applies to the smaller set of odd integers from 437 through 783, which has 174 elements. That smaller set was the first free set proposed for this coloring. The bound \(2^{174}\) is included in the bound \(2^{184}\).

The lower endpoint 417 is sharp for this interval coloring: recoloring 415 with color 0 produces the monochromatic pairwise-distinct solution \((42,415,109)\).

An independent enumeration checked the same facts. No pairwise-distinct solution uses two elements of \(F\). Every solution with \(y\in F\) has \(z\in[105,293]\). Recoloring every element of \(F\) with color 0 still avoids. Recoloring any one element of \(F\) with color 0 still avoids.

This proposition describes one family of avoiding colorings. It does not classify all extremal colorings, and it does not give a short mathematical proof of the upper bound 786.

## 8. Reproducibility

The stored certificates are pinned at commit `6d81be9b744e8c7479e30e3786e4afe9b68086d9`. That commit contains the models, formulas, and DRAT proofs used above. The independent encoding check was added in commit `2aaa84d5c9af0269e917798a860db51109389093`. A reviewer should cite the commit hash of the manuscript revision under review.

From the repository root:

```bash
./scripts/outsider_recheck.sh
./scripts/check_distinct_rado.sh
```

The first command rechecks the stored models and DRAT proofs. The second command rebuilds each formula from the equation, enumerates the stored witnesses, and checks the interval coloring and the free set \(F\).

If `drat-trim` is installed, the certificate recheck also requires that external checker to accept each UNSAT proof. On 2026-12-21, `drat-trim` printed `s VERIFIED` for the seven finite upper-bound proofs.

The literature dossier is `discoveries/autonomous/LITERATURE.md`. Sources checked there include:

- Yuan Chang, Jesús A. De Loera, and William J. Wesley, *Rado Numbers and SAT Computations*, ISSAC 2022, arXiv:2210.03262.
- Lou Jean Philippe Sario, *Three-colour Rado numbers for \(ax+by=cz\) with three distinct coefficients*, Version 3.1, November 2026, DOI 10.5281/zenodo.24497791.
- Alexander Towell, *Distinct-Variable Rado Numbers Across Multiple Equation Families*, Version 2, June 2026, DOI 10.5281/zenodo.20636179.
- Alexander Richard Towell, *Verified partial results and reproducible certificates for distinct Rado numbers of \(x+2y=kz\)*, 21 October 2026, DOI 10.5281/zenodo.23497759.

Those sources give ordinary bounds, 2-color distinct-variable results for this family, and 3-color distinct-variable results for the different family \(x+y=kz\). They do not, in the checked portions, give the seven finite values in Section 3.

A Lean formalization of the encoding and the certificate check has not been written. That remains a separate verification task.

## 9. Open problems

1. Confirm or refute the seven finite candidate values by an independent encoding and an independent mathematical review.
2. Determine whether the interval coloring of \([785]\) extends to other coefficients.
3. Classify the 3-colorings of \([785]\) that avoid pairwise-distinct solutions of \(x+2y=8z\).
4. Find a short argument for the upper bound \(D_3(8)\leq 786\), or show that the stored DRAT proof is the available certificate.
5. The 2-color distinct-variable conjecture of Towell, \(R(x+2y=kz,\ 2;\ \mathrm{distinct})=\lfloor k(k+1)/3\rfloor+1\) for odd \(k\geq 11\), remains open in the October 2026 artifact: the public description states that the uniform upper bound is unproved. An earlier note stated the same closed form for odd \(k\geq 13\).
6. Settle \(D_3(k)\) for other linear families \(ax+by=cz\).

## Acknowledgement of computational origin

The finite certificates were produced by a checker-gated search in the Noether repository. The interval coloring and the first free-set observation were proposed during an external reading of the stored \(k=8\) witness. The extension of the free set from 437 to 417, and the checks in this manuscript, were carried out against the stored certificates. None of those steps is an independent confirmation of novelty.
