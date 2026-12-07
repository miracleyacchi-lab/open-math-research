# Primary-source applicability and prior-result audit

Checked 2026-12-08 JST. The purpose is to identify the exact target, the external theorems actually used, existing overlap, and the limits of current evidence. This is a targeted continuation of the pinned review in `sources/PREVIOUS_PRIMARY_LITERATURE_REVIEW.md`, not a claim that every paper on tensor rank has been examined.

## 1. Sources reopened in this continuation

| Primary source | Passage checked | Consequence and limit |
|---|---|---|
| Shmuel Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5; LAA 436 (2012), 478–497 | Section 3; Conjecture 5.1 and the surrounding Section 5 list | Fixes the complex generic-rank ceiling and its critical range, including the excluded (3,odd,odd) formats. The listed known families must be retained as prior overlap. |
| Hirotachi Abo, Giorgio Ottaviani, Chris Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3; Trans. AMS 361 (2009), 767–792 | Definition 3.2; Theorems 3.4–3.5; failed reductions near Examples 3.19–3.20 | Establishes the partial-tangent language and conditional induction framework. A parameter count is not an unconditional maximal-rank theorem. Our actual overlapping detector and common-factor minors require their own proof. |
| J. S. Milne, *Algebraic Groups*, corrected 2022 text | Corollary 17.3, in the chapter on connected group varieties | Supplies the Borel fixed-point theorem for the smooth connected solvable group acting on the complete bad-plane locus. The shear confinement, lower ideals and actual detector minors are separately proved project lemmas. |
| Alexander Taveira Blomenhofer, Alex Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335v2 | Theorem 1.1 and Theorem 4.8 | Gives invariant-variety nondefectivity below dim(L)/dim(V)−dim(V), and a generic-rank upper bound with an additive dim(V) error. It does not directly give the critical ceiling used here. The current proof uses the pinned exact pair-core criterion instead. |
| Wojciech Bruzda, Shmuel Friedland, Karol Życzkowski, *Rank of a tensor and quantum entanglement*, arXiv:1912.06854v4 | Conjecture 4.12 and Section 4.5 | Records the conjecture and numerical generic-rank checks through ordered dimensions at most20 in the critical range. Those checks are finite evidence, not an arbitrary-dimensional proof. |
| Jakub Jagiełła, Joachim Jelisiejew, *Unrestrictions and concise secant varieties*, arXiv:2604.24879v1 | Section 1.5.2 | Describes general Segre nondefectivity as still open and proposes a concise-secant fiber approach. Its discussion does not settle the exact original square parent. |
| Google DeepMind, FormalConjectures, TensorRank module | `isGenericRank_of_le_critical` | The current primary formal-conjecture source still labels the full conjecture research open and contains `sorry`. It is a statement inventory, not a machine-checked proof of the new result. |

Primary URLs:

- https://arxiv.org/pdf/0805.3777
- https://arxiv.org/pdf/math/0607191
- https://www.jmilne.org/math/Books/iAG2022.pdf
- https://arxiv.org/html/2312.12335v2
- https://arxiv.org/pdf/1912.06854
- https://arxiv.org/html/2604.24879v1
- https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/

The recent-source search was checked against these primary texts. The absence of an exact overlapping theorem in the inspected passages is not a proof of its absence from the entire literature. The pinned earlier review also covers Lickteig, Gesmundo, Draisma, and Abo–Brambilla–Galuppi–Oneto, with their different hypotheses explicitly recorded; those claims are inherited from that review and are not relabeled as newly verified literature.

## 2. Exact internal dependency boundary

The immutable previous continuation is commit `b3e16e2267d4205db27158a543ea76903ed18e50`, under
`Friedland/Research/2026-12-08/compressed-surplus-and-intermediate-triples/`.
It supplied the actual radial reconstruction, old scalar three-slice and five-slice certificates, arbitrary-surplus Borel argument, exact pair-core criterion, and the previous leading threshold (3/2)*a^2. Copies of the used dependencies are recorded by source path and hashes in the source manifest.

The current new steps are the five-slice/two-mark three-row determinant; its all-cell repetition analysis; hierarchical independent scales; the transverse-reserve incidence argument and full-surplus nu3 lift; and the resulting coefficient-one exact integer thresholds. The all-h equal-reserve obstruction and the separate overflow/coordinate-mark notes are also new internal continuation results. No claim of external literature priority is made for any of them.

At turn start the research branch head was `74cb66dccec67b01e666f8660562bac6dd19871e` and the Friedland ledger blob was `87a1823d64f6c74314663184a099580430c96f1a`. The next read at head `5f11913baf8b313257d29cd663e124689ff8f4a1` found that Friedland ledger unchanged. The intervening branch work belonged to another research problem. Publication must retain any later concurrent changes and append to the latest ledger, without forcing the branch.

## 3. What verification means here

The all-dimension proof rests on exact algebra, nonzero-polynomial arguments, projective incidence bounds, the fixed-point theorem, exact core ranks and integer ceiling inequalities. Rational fixed matrices are replayed exactly. The independent literal-equation engine rebuilds all radial and mixed equations with their two core-tail correction terms; it receives actual factors and does not receive the predicted Schur matrix.

Finite-field checks confirm selected concrete configurations and detect implementation or sign errors. They do not establish all lower ideals, all first dimensions, or all widths by extrapolation. The manuscript explicitly proves those quantifiers. No Lean executable is present in this environment, so no Lean kernel verification or formal parent acceptance is reported.

## 4. Concurrent result found in the final ledger read

Before updating the branch, a further read found the new Friedland entry at commit `64aad3766b9d516407044e3d924dc425c542e3f6`, for `density-parametric-rectangular-tiles`. Its proof blob `53b5a97163a1f77618ade46c03796e984fc855a2` and audit blob `2ba8c77b0bdaf77489b655ba0aabf6e0628a23bd` were read and copied unchanged as two additional sources. This concurrent entry is retained in full.

The recorded local theorem is an exact partial triple corank formula for all b>=8,c>=b,b<t<=floor(10b/7),E>=0. The proof gives a density-parameter finite-template reduction, and its execution report records129 certificates for the particular parameter n=3. This is not certification of every density parameter n. The root checked the reduction's stated range and the near-balanced ceiling/allocation inequalities; it did not rerun the129-template computation. The separate review states this limit explicitly.

For odd a>=9 the global reduction covers a near-balanced strip, with square specialization m<=10(a−2), but it leaves k actual common long-arm maps to be checked. It proves full span when k=0 or a sufficient no-mixed allocation holds; it does not prove the entire strip nondefective. This complements the coefficient-one tail on selected smaller-width formats. It does not remove the intervening gap or contradict the equal-reserve obstruction, which restricts a different family of marked configurations. Our main proof does not use the concurrent tile theorem as a dependency.

The reported successful old arithmetic CI and the newer arithmetic module are distinct from geometric Lean verification. No newly observed CI success is claimed here. The independent comparison is in `interpolation/CONCURRENT_DENSITY_TILE_REVIEW.md`.
