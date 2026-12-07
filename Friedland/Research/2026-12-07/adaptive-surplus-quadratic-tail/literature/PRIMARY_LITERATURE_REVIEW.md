# Primary literature review for the higher-surplus continuation

Refreshed 2026-12-07 JST. This is a targeted primary-source audit of the proposed square-format result and its proof tools. It is not an exhaustive bibliography or a literature-priority certificate. External published results, numerical evidence, and the project's own proof dependencies are distinguished below.

## 1. Exact target and already published overlap

**Friedland, *On the generic and typical ranks of 3-tensors*, arXiv:0805.3777v5; published LAA 436 (2012), 478–497.**

https://arxiv.org/pdf/0805.3777

Section 3 supplies the polynomial-Jacobian framework. Conjecture 5.1 asserts the dimension-count ceiling for `3<=a<=b<=c<=(a-1)(b-1)`, excluding `(3,2p+1,2p+1)`. Section 5 explicitly records the square-axis `a=3` parity distinction, all `(4,m,m)` formats, cubes except `(3,3,3)`, and perfect-format families under stated divisibility conditions. Corollary 6.4 settles the critical boundary and the unbalanced range. These are genuine prior cases; a new square tail must not relabel them as new. The cited passages do not justify silently upgrading square small-axis statements to every rectangular format with first dimension at most four.

**Lickteig, *Typical Tensorial Rank*, LAA 69 (1985), 95–120.**

https://people.tamu.edu/~jml/lickteig.pdf

The paper proves the exact generic rank and all expected secant dimensions for cubic formats `(n,n,n)` with `n!=3`, using actual tangential maps and specialization. It also develops general bounds and intermediate partial-tangent lemmas. This is direct overlap for cubes, not a checked theorem covering every large unequal square `(a,m,m)` at the ceiling. Its terminology “typical” is used over an algebraically closed field in this paper; it should not be confused with all real typical ranks.

**Abo–Ottaviani–Peterson, *Induction for secant varieties of Segre varieties*, arXiv:math/0607191v3; Trans. AMS 361 (2009), 767–792.**

https://arxiv.org/pdf/math/0607191

https://www.ams.org/tran/2009-361-02/S0002-9947-08-04725-9/S0002-9947-08-04725-9.pdf

The partial-tangent assertions `T(n;s;a)` and the subabundance/superabundance induction theorems require their specified counts and abundance inequalities. The paper proves several complete special families and classifies defective secants of order at most six. It explicitly presents failed candidate reductions before successful ones, illustrating why a count alone is insufficient. Its induction framework is relevant background, but this continuation must establish its own actual Schur determinants, common-factor intersections and critical ceiling gates. No theorem in the reviewed passages substitutes for those steps.

## 2. General bounds and related methods do not automatically supply the critical ceiling

**Gesmundo, *An asymptotic bound for secant varieties of Segre varieties*, arXiv:1209.1732.**

https://arxiv.org/pdf/1209.1732

Theorem 1.1 provides a coefficient `Theta_k` strictly between zero and one, depending on the number of factors, such that the secants are nondefective up to `Theta_k` times the dimension-count ratio. This is a uniform subcritical result. It does not by itself establish that the first expected filling secant actually fills, even when one specializes the format to `(a,m,m)`.

**Blomenhofer–Casarotti, *Nondefectivity of invariant secant varieties*, arXiv:2312.12335v2.**

https://arxiv.org/html/2312.12335v2

Theorem 1.1, for an invariant affine cone of dimension `D` in an irreducible module of dimension `N`, gives nondefectivity for ranks at most `N/D-D`, and generic rank between `N/D` and `N/D+D`. Ordinary Segre cones satisfy its representation-theoretic setup. The additive error remains; the theorem cannot be quoted as the exact ceiling formula. Its invariant-subspace technique is related in spirit, but it is not the source of the specific adaptive Ferrers detectors proved in this continuation.

**Draisma, *A tropical approach to secant dimensions*, arXiv:math/0605345v3; JPAA 212 (2008), 349–363.**

https://arxiv.org/pdf/math/0605345

Theorem 2.1 and Corollaries 2.3 and 3.2 give lower bounds through polyhedral winning-direction partitions; in the monomial setting the bound reduces to a combinatorial partition-rank problem. It is a genuine alternative certificate mechanism. Applying it to the present critical square formats would still require a full winning partition with the necessary ranks. The reviewed paper does not supply that missing partition for this arbitrary-a tail. The current elementary Vandermonde determinants are therefore proved directly, rather than being attributed to the tropical theorem.

## 3. Current status and nearby results with different hypotheses

**Bruzda–Friedland–Życzkowski, *Rank of a tensor and quantum entanglement*, arXiv:1912.06854v4.**

https://arxiv.org/pdf/1912.06854

Sections 4.4–4.5 retain the generic-rank conjecture as Conjecture 4.12 and report numerical verification through ordered dimensions at most 20, with the known `(3,odd,odd)` exception. This supports the conjecture but is not a proof for unbounded first dimension. Our numerical controls must likewise be separated from the symbolic arbitrary-dimensional proof.

**Jagiełła–Jelisiejew, *Unrestrictions and concise secant varieties*, arXiv:2604.24879v1 (2026).**

https://arxiv.org/html/2604.24879v1

Section 1.5.2 explicitly describes general Segre nondefectivity as still open; Section 4.5 relates concise secants and identifiability. These tools may offer a future fiber-dimension route, but the reviewed source does not supply the particular expected-ceiling fiber bound needed here. It is recent primary evidence for the continuing open status, not a proof that no other overlapping special-case theorem exists.

**Abo–Brambilla–Galuppi–Oneto, *Non-defectivity of Segre-Veronese varieties*, arXiv:2406.20057.**

https://arxiv.org/abs/2406.20057

Its principal nondefectivity theorem assumes every multidegree is at least three; the related one-degree-one result still requires the other degrees to be at least three. Ordinary Segre has multidegree `(1,1,1)`, so this theorem cannot be used to close the present target.

## 4. The precise external theorem actually added to the proof

**Milne, *Algebraic Groups*, corrected 2022 file, Corollary 17.3, printed p.353.**

https://www.jmilne.org/math/Books/iAG2022.pdf

The Borel fixed-point theorem applies to a smooth connected solvable algebraic group acting on a nonempty complete variety. In our application, the group is an explicit product of additive-shear/triangular semidirect products over C, and the universal bad-d-plane locus is closed in a Grassmannian. The theorem gives an invariant d-plane; the subsequent shear confinement, lower-ideal classification, adaptive power assignment, and actual detector determinants are separately proved in this project. The exact source hypotheses have been checked, including smoothness.

## 5. How to state the contribution without overstating priority

The reliable comparison is against the project's pinned previous results: the higher-surplus argument extends the proved actual shared-factor rank mechanism beyond surplus three, and the adaptive-per-ideal Ferrers assignment eliminates the fixed-weight degree barrier. Together with the separately audited scalar gadgets and point-count arithmetic, this can improve the project's uniform width onset.

The reviewed literature already covers cubes, small square axes, selected perfect formats and many subcritical ranges. Some individual examples in any new table may therefore be known for independent reasons. We have not established a global priority comparison for every format in the proposed tail, and no global novelty claim is warranted from this search alone.

The new internal results should be labeled as mathematical proofs with exact computational inputs where used. They are not published external theorems, official acceptance of the assigned parent, or Lean kernel proofs. The full conjecture and any earlier square anchors not covered by the new theorem must remain explicitly open in the project status.
