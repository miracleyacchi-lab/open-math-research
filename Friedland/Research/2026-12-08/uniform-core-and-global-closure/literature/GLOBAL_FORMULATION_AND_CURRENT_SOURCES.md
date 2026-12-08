# Global formulation audit and focused current-source check

2026-12-08 JST. This is a limited primary-source check, not a claim
that every publication has been examined.

## 1. Mathematical audit of the canonical formulation

Reviewed ../global/PROOF.md, SHA256
a8c9350689871c5e208d04a28ea86055b50bdcba363247100ec5b97c6c86e3c5,
and its stated pair/triple input ranges.

The integer allocation, its local-range proof, and its budget calculation
are correct. With \(D=a+b+c-2\), \(L=a+b-2\), \(H=ab-r\),
\(\sigma=rD-abc\), and \(r=cq+R\), the stated choices give
\[
k=R-p\varepsilon,\qquad
\delta=p[2H-L(2q+\varepsilon)]_+
       +\eta[3H-3Lq]_+\le kL.
\]
In particular, \(q\ge1\), \(2\le2q+\varepsilon\le a\), and
\(a\ge2q+1\) justify the retained local inputs. The passage to
simultaneous baseline ranks uses the same actual long-factor pairs
and is valid.

The remaining map \(\Phi\) is the conormal restriction of the actual
mixed long arms. The inequality \(\delta\le kL\) is only a dimension
condition. Nothing in the allocation proves the injectivity of
\(\Phi\), whose domain spaces depend on the same long factors as its
evaluations.

The warning about the basis regime is also correct: if \(q=1\) and
\(R<c/2\), exactly \(c\) labels are pure. Their first factors can be
a basis, grouped into pairs and one possible triple. Thus this
restricted configuration contains a coordinate normalization of the
unrestricted generic problem. Proving its mixed-map target uniformly
would already solve that part of the original conjecture.

The perfect-budget obstruction to independent closed clusters is
valid. Equality in the total budget forces
\[
t_j=d_jr/c,\qquad c/\gcd(c,r)\mid d_j.
\]
For the displayed family with
\(p=u^2+u-1,\ \ell=u^2-1,\ w=p^2-2u-2\), the exact reduced
denominators are \((p,p,\ell)\). Hence a fixed upper bound on
independent cluster dimensions cannot cover all three possible axes.
This is an obstruction to that construction mechanism, not to
Friedland's conjecture.

The final stronger small-axis obstruction also passes independent
review. For any actual cluster data with \(t\le\min(dB,C)\),
\[
P^\perp\otimes\operatorname{ann}(Z),\qquad
P=\langle x_i\otimes y_i:i\text{ own}\rangle,\quad
Z=\langle z_i:i\text{ own}\rangle,
\]
kills all three own tangent arms. Its dimension is at least
\((dB-t)(C-t)\), and the external first arms impose at most
\(d(r-t)\) conditions. At an exact cluster budget, its resulting
conormal lower bound is
\[
\left[t\{t-((d-1)(B-1)+1)\}\right]_+.
\]
For either small axis of the displayed family, a proper cluster
has \(d=jp,\ t=juw,\ 1\le j\le u-1\). The assumptions hold because
\(dB-t=2ju(u+1)>0\) and \(C-t=(\ell-ju)w>0\). The bracket equals
\[
up-2-j(u^2+u+1)\ge u^2-u-1>0.
\]
Thus no nontrivial independent cluster decomposition on either
small axis works, even if cluster sizes are unbounded. On the
largest axis the earlier divisor obstruction still forces cluster
dimension at least \(\ell\). This stronger conclusion concerns
closed supports; it does not prohibit mixed factors crossing
between clusters.

## 2. Distinguish the two open-status questions

Friedland's **Conjecture 5.1** asks only for the critical generic rank
\[
\left\lceil\frac{abc}{a+b+c-2}\right\rceil
\]
in its stated ordered critical range, excluding
\((3,2p+1,2p+1)\). A complete classification of the dimensions of
**all** Segre secants is a stronger question. A 2026 source saying
the stronger classification is open does not logically prove that
Conjecture 5.1 is open.

Direct sources for the exact conjecture:

* S. Friedland, *On the generic and typical ranks of 3-tensors*,
  [arXiv:0805.3777v5](https://arxiv.org/pdf/0805.3777v5),
  Conjecture 5.1 and equation (5.11). The latter proves the critical
  boundary \(c=(a-1)(b-1)\).
* W. Bruzda, S. Friedland, K. Życzkowski, *Rank of a tensor and quantum
  entanglement*, [arXiv:1912.06854v4](https://arxiv.org/pdf/1912.06854v4),
  Conjecture 4.12, with numerical computations in Section 4.5.
  The arXiv version is dated 14 March 2022; the journal publication
  is in Linear and Multilinear Algebra 72 (2024), DOI
  [10.1080/03081087.2023.2211717](https://doi.org/10.1080/03081087.2023.2211717).
* The project's current
  [FormalConjectures statement page](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/)
  still labels the exact theorem
  isGenericRank_of_le_critical as research open. This is a current
  catalogue designation, not a theorem proving that no solution
  exists and not a completed Lean proof.

Focused searches for a later critical-rank resolution, coupled with
the primary papers below, located no all-format theorem proving the
remaining \(\Phi\) target. This is the justified negative search
conclusion; it is not an exhaustive-literature claim.

## 3. Exact scope of relevant general results

### Abo--Ottaviani--Peterson: induction with hypotheses

[Induction for secant varieties of Segre varieties,
arXiv:math/0607191v3](https://arxiv.org/pdf/math/0607191v3),
Definition 3.2 and Theorems 3.4--3.5.

Their factor-space induction requires both induced partial-tangent
statements to be true and to have the stated common abundance type.
It does not assert maximal rank for every numerically feasible
partial system. The positive residual spaces in the canonical
allocation therefore cannot be discarded by invoking this induction.

### Jagiełła--Jelisiejew: a new framework, not a critical-rank proof

[Unrestrictions and concise secant varieties,
arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3),
19 September 2026; this remains the latest version listed on the
arXiv abstract page at the date of this audit.

Section 1.5.2 describes general Segre nondefectivity as an open
application. More precisely, Lemma 4.22 assumes
\[
m<s(\mathrm{Seg}),\qquad
s(\mathrm{Seg})=\left\lfloor N/D\right\rfloor.
\]
It identifies nondefectivity with generic finiteness of the concise
secant map in that range. It supplies neither a finite-fibre witness
nor an application of that lemma at \(r=\lceil N/D\rceil\).
For nonperfect critical counts, the expected fibre dimension is
\(rD-N>0\), so a zero-dimensional-fibre argument would in any case
use the wrong dimension.

### Blomenhofer--Casarotti: a quantitative gap remains

[Nondefectivity of invariant secant varieties,
arXiv:2312.12335v2](https://arxiv.org/pdf/2312.12335v2),
Theorems 1.1 and 4.8.

For an invariant irreducible affine cone of dimension \(D\) in an
irreducible representation of dimension \(N\), the theorem gives
nondefectivity for \(m\le N/D-D\), and bounds generic rank between
\(N/D\) and \(N/D+D\). The Segre representation meets these
hypotheses, but the resulting estimate does not reach the exact
ceiling \(r=\lceil N/D\rceil\).

### Matroid union does not supply automatic independent evaluations

F. Mohammadi, J. Sidman, L. Theran,
[Terracini matroids: algebraic matroids of secants and embedded joins,
arXiv:2511.03389v2](https://arxiv.org/html/2511.03389v2),
14 May 2026, Theorem 3.3 and Example 3.6.

The union theorem requires nondefectivity of the relevant projected
joins; it is not an unconditional rank formula for generic-looking
shared-factor maps. The example shows that coordinate projections
can have larger defect than the original variety. Thus abstract
dimension or matroid-union counting alone does not verify \(\Phi\).

### A second 2026 primary status statement

J. Cruickshank, F. Mohammadi, A. Nixon, S.-i. Tanigawa,
*Identifiability of points and rigidity of hypergraphs under algebraic
constraints*, Journal of the London Mathematical Society 114 (2026),
e70633; first published 23 July 2026.

Readable sources:
[journal full text](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70633)
and [arXiv:2305.18990](https://arxiv.org/abs/2305.18990).
The arXiv preprint remains v2 dated 23 January 2024; the 2026
publication date refers to the journal version.
Section 6 of the journal text translates Segre nondefectivity into
a rigidity question and explicitly describes the general classification
as unresolved. This supports the broader status statement only; it
is not used as a logical proof of the weaker Friedland conjecture's
unresolved status.

## 4. What is and is not established

The canonical pair/triple formulation completes the integer allocation
and exact local-rank bookkeeping for every format under discussion.
The uniform core proof establishes a separate infinite structured
family. Neither the canonical formulation nor any primary theorem
located in this check proves the all-format actual mixed-map
injectivity. The formulation correctly retains that obligation.
