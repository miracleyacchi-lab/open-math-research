# The actual gradient map and the scope of available general theorems

2026-12-09 JST. Continuation from published commit
65d8e206cc64f5fa809d0f060287e6bd86c5b738.
This note proves a geometric interpretation of the remaining residual-line
rank condition, records forced base conditions, and checks the hypotheses
of primary sources that might otherwise be misapplied. Its map
interpretation alone does not prove the joint image bound. The companion
[uniform completion proof](../gradient/PROOF.md), Theorems 3--4, now
settles the canonical largest-even-axis residual-line branch with t>=5
for every positive mixed count k, using actual all-own-direction kernel
spanning. Combined with the separately published q=1,k=1 certificates
discussed below, this also settles every canonical even-axis k=1,d=1
case with a>=5. The full Friedland conjecture is not proved.

## 1. A joint rational map whose image dimension is exactly rho

Use the residual-line case of the retained
[one-mixed-label proof](../../../2026-12-08/shared-factor-first-order-completion/global/PROOF.md).
The split axis has dimension c=2p, each plane block P_i has t own labels,
there is one shared mixed label, and r=pt+1. The two unsplit spaces U,V
have dimensions a,b. Write L=a+b-2 and assume

\[
2ab-t(a+b+c-2)-2=1.
\tag{1}
\]

Fix all pt pure labels, including their common long-factor pairs and
their own first components, on a simultaneous generic open. The shared
mixed long pair will vary on

\[
X=\mathbb P(U)\times\mathbb P(V).
\]

For block i, let G_i be the actual conormal before imposing the first
arm of that mixed point. It includes the t own full tangents and the
first arms of all other pure labels. The retained exact pair formula
gives

\[
\dim G_i
=2ab-t(a+b)-2(pt-t)=3.
\tag{2}
\]

These ranks can hold simultaneously on the same pure-factor open.
Choose a basis F_i1,F_i2,F_i3 of G_i and a basis e_i0,e_i1 of P_i.
For x=([y],[z]) in X, define the actual evaluation

\[
E_i(x):G_i\longrightarrow P_i^*\otimes
             \mathcal O_X(1,1)|_x,\qquad
F\longmapsto F(-,y,z).
\tag{3}
\]

In local trivializations it is the 2-by-3 matrix

\[
(E_i)_{s\alpha}=F_{i\alpha}(e_{is},y,z).
\]

The retained one-mixed-label baseline has conormal dimension one,
so E_i has rank two on a nonempty open. On that open its kernel defines
a rational map

\[
\Psi_i:X\dashrightarrow\mathbb P(G_i)\simeq\mathbb P^2,
\qquad x\longmapsto[\ker E_i(x)].
\tag{4}
\]

Its homogeneous coordinates are the signed 2-by-2 minors of E_i.
They are sections of O_X(2,2), with possible common factors. The map
is independent of the basis choices.

Let

\[
\Psi=(\Psi_1,\ldots,\Psi_p):
X\dashrightarrow\prod_{i=1}^p\mathbb P(G_i).
\tag{5}
\]

**Proposition.** For these same fixed pure factors, at every point
where all E_i have rank two, the row space of dPsi_i equals the
actual space

\[
S_i=\{(F_i(u,-,z),F_i(u,y,-)):u\in P_i\}\subset T_x^*X
\tag{6}
\]

after choosing nonzero generators F_i of ker E_i and the indicated
local trivializations. Consequently the generic aggregate gradient rank
for those factors is

\[
\rho=\dim\overline{\Psi(X)}.
\tag{7}
\]

Here (6) uses the usual identification with y-perp direct-sum z-perp
after fixing representatives y,z; its dimension and row space do not
depend on their scaling.

**Proof.** Choose a local nonzero section k_i(x) of the kernel line.
Differentiation of E_i k_i=0 in a tangent direction v gives

\[
E_i(x)\,d k_i(v)=-(dE_i(v))\,k_i(x).
\tag{8}
\]

The induced map G_i/ker E_i -> P_i^* is an isomorphism. Under the
standard tangent identification
T_[k_i] P(G_i)=Hom(ker E_i,G_i/ker E_i), equation (8) identifies
dPsi_i, up to sign and invertible target changes, with

\[
v=(\dot y,\dot z)\longmapsto
\bigl[u\mapsto
 F_i(u,\dot y,z)+F_i(u,y,\dot z)\bigr].
\tag{9}
\]

The transpose image of (9) is exactly (6). Stacking all differentials
therefore gives the transpose of the retained L-by-2p aggregate
gradient matrix. In characteristic zero, the generic differential rank
of a rational map is the dimension of its image: on affine charts this
is the equality between the rank of differentials of the coordinate
functions and their transcendence degree. This proves (7).

The previous exchange-symmetry argument is on the full pure-factor
parameter space. Combining it with (7), generic completion of the
residual-line system is equivalent to

\[
\boxed{\dim\overline{\Psi(X)}\ge p.}
\tag{10}
\]

It does not require dominance onto the entire product (P^2)^p.
Dominance would demand image dimension 2p and can be dimensionally
impossible when 2p>L. No such stronger claim is made.

Conversely, (10) has not been proved merely by defining Psi. In
function-field terms it requires at least p algebraically independent
ratios among these specific minor sections, after generic pure factors
are fixed. Independent maximal ranks of the separate maps do not give
that algebraic independence.

## 2. Forced common base points and higher own-point vanishing

Let x_j=([y_j],[z_j]) be any of the pt pure long-factor pairs.
Every F in every G_i annihilates that label's first arm, so

\[
E_i(x_j)=0.
\tag{11}
\]

In local coordinates at x_j, every entry of E_i belongs to the maximal
ideal m_j. Thus all its 2-by-2 minors belong to m_j^2. The displayed
minor system therefore has all the old long pairs as common zeroes,
with at least second-order vanishing of those coordinate sections.

If j is an own label of block i, choose the first row of E_i to
evaluate at its own first vector x_ij. The full own tangent conditions
say that each entry in this row has zero value and zero first
derivatives at x_j. That row lies in m_j^2, while the other row lies
in m_j. Hence

\[
\boxed{\text{all minor sections defining }\Psi_i
       \text{ lie in }m_j^3\text{ at an own point}.}
\tag{12}
\]

These are lower bounds on the orders; exact local multiplicities are
not asserted. They concern the displayed O(2,2) sections, before any
common divisor is cancelled. Whether a given common zero remains an
intrinsic indeterminacy point of the rational map requires examining
that cancellation; this is not asserted. In particular, one cannot
identify these displayed minor systems with independently generic
triples of O(2,2) sections.

The earlier
[full-mark common-pencil proof](../../../2026-12-06/full-mark-common-pencil/PROOF.md)
has a different actual map to a product of projective lines.
Its sufficient base-locus codimension criterion is not automatically
available here. One could compose each Psi_i with a generic rational
projection to P^1. The resulting displayed pencils, before any fixed
divisors are removed, retain these forced common zeroes. At p=L, a
condition requiring that displayed common base locus of all p pencils
to have codimension at least p+1 cannot hold in X. To apply the
criterion to their moving parts instead, one must first analyze any
common-divisor cancellation. For p<L, the required subset codimensions
are also separate geometric assertions. Failure of the criterion for
the displayed system is not a proof that (10) fails.

## 3. Existing local rank results do not supply the missing joint rank

The retained
[individual first-order Gale-block theorem](../../../2026-12-04/first-order-block-rank/PROOF.md)
computes each actual source-to-receiver rank in its range and gives
a global lower bound from matchings with distinct receivers. Its proof
keeps the common rank-one pairs. Several sources in one receiver
require a new joint-image calculation, so that theorem does not supply
(10).

Likewise, the low-own half-arm theorem computes each block's conormal
and each long-arm rank. Its graph description leaves the relative
positions of different graphs undetermined. Equations (4)--(10) are
an exact interpretation of that same issue.

## 4. Primary-source applicability checks

The following are hypotheses checks, not an exhaustive bibliography.
The conclusions about applicability are deductions from the cited
statements and the actual construction above.

### Abo--Ottaviani--Peterson

[Induction for secant varieties of Segre varieties,
arXiv:math/0607191v3](https://arxiv.org/html/math/0607191v3),
Lemmas 2.2, 2.4 and Theorems 3.4--3.5.

Their induction requires the specified smaller partial tangent
statements to be true and to satisfy the appropriate abundance
conditions. The actual three-arm tangent formula and factor-subspace
restriction are applicable here. Counting source and receiver
dimensions, or proving every individual local minor nonzero, does not
verify the joint smaller statement. The remaining determinant must
still be constructed with the prescribed common factors.

### Mohammadi--Sidman--Theran

[Terracini matroids: algebraic matroids of secants and embedded joins,
arXiv:2511.03389v2](https://arxiv.org/html/2511.03389v2),
Theorems 3.1 and 3.3.

The sub-union theorem supplies an upper comparison with matroid union.
Equality requires nondefectivity of the projected joins occurring in
the Union Theorem. It is not a theorem that numerical union rank always
equals actual geometric rank. Applying it to replace the correlated
S_i by freely generic representatives would leave precisely a
nondefectivity assumption unverified. The nondefectivity theorem for
projective curves in Section 4.1 concerns secants of a nondegenerate
curve; it is not a transversality result for these jointly constrained
maps from the common X.

### Blomenhofer--Casarotti

[Nondefectivity of invariant secant varieties,
arXiv:2312.12335v2](https://arxiv.org/html/2312.12335v2),
Theorem 1.1 and Theorem 4.8.

For the ordinary three-factor Segre cone, put D=a+b+c-2 and N=abc.
The general theorem yields nondefectivity for ranks at most N/D-D
and an upper bound N/D+D for the generic rank. These are useful
uniform bounds, but do not reach the target ceil(N/D). The loss of
D cannot be discarded at the critical rank. After fixing the common
pure factors, the family of maps (4) also has no established
irreducible-module symmetry of the type required by that theorem.

### Abo--Brambilla--Galuppi--Oneto

[Non-defectivity of Segre-Veronese varieties,
arXiv:2406.20057](https://arxiv.org/pdf/2406.20057),
Theorems 1.1 and 1.2.

The all-ranks result assumes each multidegree is at least three.
The extension with one degree one retains the at-least-three
assumption for all other degrees. Neither statement applies to
the original multidegree (1,1,1). The minor maps above have displayed
degree (2,2), so this theorem does not apply to them either; moreover
they are special linear subsystems with forced multiple base points,
not complete Segre-Veronese linear systems.

### Cruickshank--Mohammadi--Nixon--Tanigawa

[Identifiability of points and rigidity of hypergraphs under algebraic
constraints](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70633),
2026, Theorem 3.14 and the discussion of Segre tensor completion.

The explicit full-rank classification in Theorem 3.14 uses the
Alexander--Hirschowitz theorem for the symmetric, Veronese case.
The multipartite tensor case is related to Segre nondefectivity and is
not thereby classified. The general rigidity formulation retains the
same polynomial Jacobian problem; it does not make its entries
independent parameters.

### Jagiella--Jelisiejew

[Unrestrictions and concise secant varieties,
arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3),
Section 1.5.2 and Theorem 4.21.

The concise-secant framework permits a different degeneration strategy
using finite fibers. Section 1.5.2 explicitly presents finding a suitable
finite fiber as a remaining problem. The framework supplies no such
fiber for the arbitrary formats here. Its discussion concerns the
broader all-secant Segre nondefectivity conjecture; that status alone
must not be used as a proof about the narrower critical-rank assertion.

The precise critical-rank target is separately recorded as research
open in the checked
[Formal Conjectures declaration](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/).
This is a status record, not a mathematical proof of impossibility or
an exhaustive search of every current result.

## 5. What this audit establishes, with the subsequent branch closure

The new result in Sections 1--2 is the exact actual-map identity (7),
the joint criterion (10), and the forced second/third-order base
vanishing (11)--(12). The reviewed general theorems do not themselves
discharge (10) under their currently verified hypotheses.

The subsequent companion proof supplies a different actual construction
for the canonical even-axis residual-line case with t>=5. Its
one-direction chains span their carriers; summing all own-direction
carriers spans the full allowed scalar-bilinear system tensored with
the plane dual. Ordinary scalar point interpolation then computes the
actual mixed gradient images. Common-open specialization and a finite
multilinear determinant expansion give simultaneous actual columns.
The branch is therefore proved for every positive k, including k=1.
For k=1, the exact rank identity also gives (10) in that branch; for
general k the corresponding joint image dimension is k rho, as proved
in the [exchange audit](EXCHANGE_INDEPENDENT_AUDIT.md).

The [independent gradient audit](GRADIENT_INDEPENDENT_AUDIT.md)
verifies the construction and its precise hypotheses. The integration
with the separately published q=1,k=1 proof, detailed in Section 6,
also closes all canonical even-axis k=1,d=1 cases with a>=5. Other
t=3 cases, higher residual dimensions, and odd-axis triple branches
still require other arguments. No unrestricted all-format image bound
or full-conjecture completion is claimed. Independently general
pencils, arbitrary quotient matrices, and complete O(2,2) interpolation
remain unavailable substitutes for the actual evaluation map (3).

No numerical experiment is claimed in this source note. The local and
global proof dependencies are referenced in place, without copying
their source payloads.

## 6. A diagnostic family in the remaining t=3 branch

The source check did not identify a theorem whose verified hypotheses
cover every canonical t=3 residual-line case. This is a statement
about the checked applicability, not a claim that each such tensor
format is unknown in the literature.

There is, however, a newly integrated partial closure. Commit d2ccaf8
published the [q=1,k=1 completion proof](../../k1-q1-completion/PROOF.md):
an exhaustive arithmetic reduction and nine actual common-factor
certificates close that branch for a>=5. The exact published verifier
was independently replayed by the integration task: all 22 checks
passed, including the two supplementary finite controls. Its output
hash agrees with the prior report. The published code hash differs
from the earlier local-code hash printed in that proof, so those code
identities must remain distinguished in the integration manifest.

For even-axis k=1,d=1, parity gives odd t>=3. The t=3 case has q=1
and is therefore covered for a>=5 by those certificates; every t>=5
case is covered by the new uniform theorem. Consequently the combined
results prove **all canonical even-axis k=1,d=1 cases with a>=5**.
This does not close arbitrary-k t=3 cases or the remaining a=4
one-mixed family.

There is an unbounded family not settled by this package's t>=5
theorem or its sufficient condition 2k>=p. For each integer k>=1 set

\[
(a,b,c)=(4k+2,12k+1,32k^2+2k),\qquad
L=16k+1,\quad p=kL,\quad r=3p+k=48k^2+4k.
\]

Direct expansion gives

\[
2ab-3L-2r=1,\qquad r(a+b+c-2)-abc=kL-p=0.
\]

Also a<=b<=c and

\[
(a-1)(b-1)-c=16k^2+10k>0.
\]

Thus the format is ordered, strictly inside the critical range,
perfect, and has critical rank r. Since 0<k<p, its canonical own
count is exactly t=3 and its local residual is one. The condition
2k>=p fails. For example k=3 gives (14,37,294) with r=444.
The finite k=1 bounds on the smallest dimension therefore do not
extend to arbitrary mixed count k. The k=1 member (6,13,34;r52)
is one of the newly integrated nine certificates and is now closed.
For the remaining applicability diagnostic below, k>=3 avoids both
that completed member and the special divisibility behavior at k=2.

The explicit AOP applications checked above do not settle this
family: the unbalanced theorem is outside its dimension range,
the classification through secant order six is below r, and the
equal-dimension families have different formats. Applying their
general induction would require a verified sequence of smaller
partial-tangent assertions, which has not been supplied here.

For completeness, the divisibility criterion in
[Friedland, equation (5.9)](https://arxiv.org/pdf/0805.3777v5),
must also be read with its stated ordering assumption (2.2).
The present ordered family has an odd middle dimension and does
not directly have that displayed ordered pattern. Even if one
tentatively allowed arbitrary ordering of its two even factors,
the relevant numerical tests would be

\[
\frac r c=\frac32+\frac{1}{2(16k+1)},\qquad
\frac r a=12k-5+\frac{5}{2k+1}.
\]

Neither is integral for k>=3. At k=2 the latter is 20, so that
case must not be declared outside every divisibility-based theorem
merely from the first ratio. A version of (5.9) with its ordering
assumption removed was not verified here; no literature-status
conclusion about that individual format is drawn.

The point of the family is only to specify the remaining obligation:
this research package needs additional simultaneous-rank arguments
or applicable proved families for t=3. It does not establish that
the displayed formats are globally unresolved, and it is not a
counterexample to Friedland's conjecture.
