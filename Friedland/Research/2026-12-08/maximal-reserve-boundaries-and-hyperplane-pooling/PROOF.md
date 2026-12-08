# Friedland square-parent continuation: maximal-reserve boundaries

2026-12-08 JST. Mathematical proofs, exact finite certificates, independent
reviews and source comparison. **The complete assigned parent remains OPEN.**
There is no new geometric Lean verification, official submission or acceptance.

## Exact target and evidence

The assigned context is
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
Its unchanged Lean definition is in
[sources/ASSIGNED_PARENT_CONTEXT.lean](sources/ASSIGNED_PARENT_CONTEXT.lean).
In its stated critical square range, put

\[
N=am^2,\qquad R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

We seek fixed actual factors, ultimately with coordinates in
\(\{0,\ldots,2N\}\), such that the original linear tangent map

\[
(u,v,w)\longmapsto\sum_{i=1}^{R_a(m)}
(u_i\otimes y_i\otimes z_i+x_i\otimes v_i\otimes z_i+
x_i\otimes y_i\otimes w_i)
\]

is onto. Factors are chosen before the arbitrary target tensor. This implies
the conjectured complex generic rank by dominance and the parameter lower
bound. It does not assert rank at most R_a(m) for every tensor, nor injectivity
of this tangent map in its parameter coordinates. All duality is algebraic,
without complex conjugation.

## Main square result

For every odd \(a\ge9\), put

\[
s=(a-1)/2,\quad j=s\bmod4,\quad\rho=s-1,\quad
k=(3s+j)/4,\quad\gamma=4k-a=\rho+j.
\]

The new actual detector theorem guarantees rho independent residual conditions
per width-two head, including the two overflow patterns. Its safe Borel stacking
consequence and the actual star-core computation give the critical span at

\[
\boxed{m_0=a^2+1-j.}
\]

Part A gives exact same-parity bands, and consecutive intervals when j is 0 or 1.
Part B proves the geometry for all a>=33 by projective incidence and handles
the twelve smaller odd dimensions with 398 exact finite minor certificates.
Part C proves the required stacking statement for codomain gamma>=rho. Only
rho independent rows are claimed when gamma>rho. The original full tangent
minor then gives the bounded-factor quantifier in the assigned statement.

Existing project results for all m>=a at even a>=4 and at a=7,9,11,13 are
preserved. The a=9 tail corollary here is a weaker alternate proof, not added
coverage. Prior coefficient-one tails and all other valid recorded
constructions remain available; this theorem does not cover all m>=a for
arbitrary odd a>=15. No historical or literature priority is asserted.

## Corrected status of the auxiliary endpoint

**Part D must be read with Part G.** The prior 2026-12-03 normal-restriction
Theorem 3 already proves the hyperplane endpoint for every c>=t and every E,
without the free-plane gates used by Part D. Both the endpoint coverage and
the actual hyperplane-image identification already occur in that source.
Part D is an independently reconstructed restricted proof and implementation
check, not additional solved formats. Its perfect rectangular corollary is
also not added coverage. Part G records the exact variable translation and
the concurrent dense-normal chart audit. The frozen Part D and its review
remain unchanged so their original review hashes are auditable.

Part E proves a one-common-evaluation normal-batch statement, while explicitly
showing why its subset ranks do not imply the analogous multiple-probe claim.
Part F is an obstruction to a proposed full-Grassmann-dominance method with
long pairs fixed; it does not prove nontransversality or a tensor defect.

## Reading and dependency paths

The seven components below are embedded verbatim. Their headings and equation
numbers are local to each component. Legacy paths inside a frozen component
retain their original layout and should be resolved through
[boundary/PATH_RESOLUTION.md](boundary/PATH_RESOLUTION.md) and
[SOURCE_INDEX.md](SOURCE_INDEX.md). In particular, the old interpolation/core
sources are now unchanged copies under `boundary/sources/`, and the global
arithmetic's `sources/PREVIOUS_PROOF.md` is `sources/PREVIOUS_PROOF.md` from
the bundle root. The full one-width proof is also preserved as
`sources/PRIOR_WIDTH_ONE_AND_SCHUR.md`.

Source commits, original paths, Git blobs, SHA256 values and exact source-copy
identities are in `SOURCE_MANIFEST.json`. Independent reviews are linked by
`REVIEW_LOCKS.json`. The source audit is
[audit/PRIMARY_SOURCE_AND_CURRENT_PROOF_AUDIT.md](audit/PRIMARY_SOURCE_AND_CURRENT_PROOF_AUDIT.md).
The execution record and its limits are in [ROOT_VERIFICATION.md](ROOT_VERIFICATION.md)
and [REPRODUCE.md](REPRODUCE.md). Indexing the complete starting ledger does not
mean that every archived proof or every paper in the literature was independently
verified. The current proof's dependencies and comparisons are specifically named.

## Components

- **Part A:** [Global boundary and exact width intervals](root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md)
- **Part B:** [Actual all-odd maximal-reserve detectors](boundary/ALL_ODD_BOUNDARY_DETECTORS.md)
- **Part C:** [Borel stacking with extra residual rows](boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md)
- **Part D:** [Alternative proof of an already established hyperplane endpoint](joint/HYPERPLANE_NORMAL_POOLING.md)
- **Part E:** [Saturation of a single actual normal batch](audit/NORMAL_BATCH_SATURATION.md)
- **Part F:** [Obstruction to one fixed-pair dominance method](joint/FIXED_PAIR_DOMINANCE_OBSTRUCTION.md)
- **Part G:** [Concurrent source comparison and stronger prior endpoint theorem](joint/DENSE_NORMAL_UPDATE.md)


---

## Part A: Global boundary and exact width intervals

Original component: `root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md`. SHA256: `c8aaceddf50d2cb3bb0e60ab92f6a4bed9c6cf138f18cffff6bdbac0a134a092`.

<!-- BEGIN VERBATIM root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md -->
# Near-quadratic square boundaries in every odd first dimension

2026-12-08 JST. This is a mathematical consequence of the actual rho-plane
detector theorem in `../boundary/ALL_ODD_BOUNDARY_DETECTORS.md`, together
with the pinned Borel stacking and original cross-head reconstruction.
It proves the stated ranges of the original square parent, not the entire
parent or a geometric Lean theorem.

## 1. Definitions and the uniform boundary

Work over C. Write `Spans(a,m,r)` for surjectivity of the ORIGINAL linear
tangent map at some r actual triples of factors. Put

\[
R_a(m)=\left\lceil\frac{am^2}{a+2m-2}\right\rceil.
\]

Let a>=9 be odd and set

\[
s=(a-1)/2,\quad \rho=s-1,\quad j=s\bmod4\in\{0,1,2,3\},
\quad k=(3s+j)/4,\quad \gamma=4k-a=\rho+j.
\tag{1}
\]

Here k is an integer because 3s+j is divisible by four. Define

\[
\boxed{m_0=a^2+1-j,\qquad q_0=(m_0-s)/2,\qquad r_0=aq_0+k.}
\tag{2}
\]

Then m_0 and s have the same parity, so q_0 is an integer. The new boundary
theorem is

\[
\boxed{\operatorname{Spans}(a,m_0,R_a(m_0))
\quad\hbox{for EVERY odd }a\ge9.}
\tag{3}
\]

Equivalently the four residues are:

| a mod 8 | j | m_0 | gamma-rho |
|---:|---:|---:|---:|
|1|0|a^2+1|0|
|3|1|a^2|1|
|5|2|a^2-1|2|
|7|3|a^2-2|3|

This is a statement for arbitrary first dimension. It is not an inference
from a list of tested square formats. The incidence proof handles all
a>=33, and exact algebraic minor certificates handle the twelve smaller
odd first dimensions.

## 2. Exact core dimension with a smaller reserve

Use the nu1 model with core width h=s and q width-two head blocks. Reserve
rho directions in every factor. The two long mixed supports are star
lines; the first support has dimension a-rho=s+2. Since

\[
1\le k=(3s+j)/4\le s+2,
\]

the k mixed first vectors are independent on a nonempty open. Their
original full core tangent sum has dimension

\[
a+2\rho k.
\tag{4}
\]

Indeed its first arms fill A tensor star tensor star, and the two other
arms contribute rho*k in distinct tensor sectors. Thus its conormal K has
the exact dimension

\[
\begin{aligned}
K&=as^2-a-2\rho k\\
 &=\rho\{a(s+1)-2k\}.
\end{aligned}
\tag{5}
\]

Direct substitution into (2) gives

\[
\boxed{q_0=a(s+1)-2k,\qquad K=\rho q_0.}
\tag{6}
\]

The boundary detector theorem supplies, on the SAME fixed-support mixed
parameter space, a nonzero actual augmented minor for every rho-cell
lower ideal. The first-mark independence open for (4) intersects these
finitely many opens. The pinned projective Borel argument therefore
ensures that every residual subspace admits a head block of rank
min(rho,dim S). Successive q blocks leave conormal at most

\[
[K-\rho q]_+.
\tag{7}
\]

The original cross-head nonvanishing opens coexist with these block
minors. At q=q_0, (6) makes (7) zero, proving an actual original tangent
span at r_0. The same argument proves Spans(a,s+2q,aq+k) for every q>=q_0.

When j>0, the available homogeneous row surplus gamma is strictly larger
than rho. We guarantee only rho independent residual conditions per
block. We do NOT replace (7) by a claimed exact formula with gamma.
The gain comes from reducing the reserve to rho and computing the actual
defective core, with its available critical slack kept in the count.

## 3. The point count is exactly critical

Put D_0=a+2m_0-2=2a^2+a-2j. The count r_0 satisfies

\[
\sigma_0:=r_0D_0-am_0^2
 =a(k-1)+j q_0
 =\frac{(3+4j)a^2-11a+6j-4j^2}{8}.
\tag{8}
\]

It is nonnegative for a>=9 and j in the stated four values. Its distance
from the next integer rank is

\[
\Delta_0:=D_0-\sigma_0
 =\frac{(13-4j)a^2+19a+4j^2-22j}{8}>0.
\tag{9}
\]

For the last inequality, the coefficient 13-4j is at least one and the
constant term is at least -30. Hence the numerator is at least
a^2+19a-30>0. Also k>=3, q_0>0, so the first expression in (8) proves
nonnegativity without separate residue estimates.

Thus 0<=sigma_0<D_0 and r_0=R_a(m_0), proving (3). Formula (8) records
exactly how the actual core defect a(k-1) and the loss of j detector rows
per block are paid for: sigma_0=a(k-1)+j q_0. No dimension deficit has
been discarded.

## 4. Exact same-parity intervals

For ell>=0 put

\[
m=m_0+2\ell,\qquad r=r_0+a\ell.
\]

Section 2 gives an actual full span at this r for every ell. Exact
expansion gives

\[
\sigma(\ell)=\sigma_0+\gamma\ell,
\qquad D(\ell)=D_0+4\ell.
\tag{10}
\]

Consequently this count equals R_a(m) if and only if

\[
\boxed{(\gamma-4)\ell<\Delta_0.}
\tag{11}
\]

For every odd a>=11 one has gamma>4. Define

\[
L_0=\left\lfloor\frac{\Delta_0-1}{\gamma-4}\right\rfloor.
\tag{12}
\]

Then (3) extends to EVERY m=m_0+2ell with 0<=ell<=L_0. At ell=L_0+1 the
same candidate point count is no longer critical; it must not be used to
claim the expected generic rank there. The formula describes the endpoint
of this construction, not the first defective format or a necessary
condition for the conjecture.

For a=9, gamma=3, so (11) holds for every ell>=0. This proves every even
width m>=82 in that dimension.

For large a in a fixed residue class, the same-parity last width is

\[
m_0+2L_0=a^2+\frac{13-4j}{2}a+O(1).
\tag{13}
\]

## 5. Consecutive widths from the inherited one-width border

The pinned predecessor `sources/PREVIOUS_PROOF.md`, equation (18), states

\[
r\ge s(m-\lfloor s/2\rfloor),\quad\operatorname{Spans}(a,m,r)
\quad\Longrightarrow\quad\operatorname{Spans}(a,m+1,r+s+1).
\tag{14}
\]

For our source m=s+2q, r=aq+k, its budget gap is

\[
q+k-s\lceil s/2\rceil>0.
\]

Indeed q>=q_0=2s^2+(3s+2-j)/2> s^2. Thus (14) is applicable, not merely
an assumed monotonicity of generic rank.

The target m=m_0+2ell+1 has slack

\[
\sigma'_0+(\gamma+2)\ell,
\qquad \sigma'_0=\sigma_0+m_0+2k.
\]

Its positive distance from the next rank is initially

\[
\Delta'_0=D_0+2-\sigma'_0
 =\frac{(5-4j)a^2+13a+4j^2-18j+14}{8}.
\tag{15}
\]

For a>=9 this is positive precisely when j=0 or j=1. In these two
classes define

\[
L_1=\left\lfloor\frac{\Delta'_0-1}{\gamma-2}\right\rfloor.
\tag{16}
\]

Every candidate target with 0<=ell<=L_1 is exactly critical. Its source
is also critical: if gamma>4, then Delta'_0<Delta_0 and gamma-2>gamma-4;
the a=9 sources are all critical. Therefore

\[
\boxed{\operatorname{Spans}(a,m,R_a(m))\quad
\text{for EVERY integer }m_0\le m\le m_0+2L_1+1,
\quad j\in\{0,1\}.}
\tag{17}
\]

For j=2 or 3 the one-width candidate is already one point too large at
the first target. We claim no intervening opposite-parity widths from
this border. This is why the same-parity band in Section 4 and the
consecutive interval in (17) are stated separately.

## 6. A consistency corollary for a=9, already covered by a prior stronger result

For a=9, the initial values are s=4,rho=gamma=3,k=3,m_0=82,q_0=39.
Equations (15)--(16) give L_1=66; the bridge covers the odd widths through
215. For all odd m>=217 use the preceding coefficient-one construction
with nu3, h=5, gamma=1,k=7,p=8,b=4. Its degree bound is gamma<=s-3=1;
the exact pair-core gate is T=2<=b and b^2-k=9>=T(b-1)=6. Its core
conormal is Z=106, so q=(m-5)/2>=106 suffices. The critical surplus is
one for these odd widths, since a(a-2)^2=441<=a+2m-2. Thus

\[
\boxed{\operatorname{Spans}(9,m,R_9(m))
\quad\hbox{for EVERY integer }m\ge82.}
\tag{18}
\]

This corollary combines the new boundary detector with a pinned previously
proved small-surplus parity. It is an alternate proof, NOT new coverage:
the existing project proof already covers EVERY m>=9 at a=9. Its exact
source, read in this continuation, is `../sources/PRIOR_ALL_WIDTHS_A9.md`,
Git blob `d88afc9b9bd874afc99f518b2fe2c6d2718a5962`.
Similarly a=11 and a=13 already have all-width project proofs, blobs
`354a68f3a765028a3a778e8095db0d75b9b85018` and
`b3e7dae1f6ecf0d66eb04d8ba2634d346ce26745`, copied as
`PRIOR_ALL_WIDTHS_A11.md` and `PRIOR_ALL_WIDTHS_A13.md`. Our theorem
uniformly includes these dimensions but does not count their boundary
instances as additional solved formats. Those predecessor proof bodies
were checked for the comparison; their historical certificate suites
were not rerun here.

## 7. Original bounded factors and exact generic rank

At each claimed square format put N=am^2. A full original tangent span
gives a nonzero N-square minor of the original tangent matrix, whose
entries have degree two in the actual factors. Its total degree is at
most 2N. The product-grid lemma therefore gives factor coordinates in
{0,...,2N} on which that ORIGINAL minor is nonzero. These fixed factors
are chosen before an arbitrary complex target tensor; only its linear
preimage may depend on the target. This is the original parent's
Fin(2N+1) existential-before-universal assertion on the stated ranges.

The corresponding nonlinear rank-r sum map has a surjective derivative
and hence is dominant. The closure of sums of r-1 rank-one tensors has
dimension at most (r-1)(a+2m-2)<am^2. Consequently the complex generic
rank equals R_a(m). Neither statement bounds the rank of every tensor
by R_a(m).

## 8. Relationship to the previous obstruction and verification

The pinned obstruction excluded equal reserves of dimension gamma in
all three factors at every a<=m<=a^2. At j=0 the present first width is
a^2+1; at j>0 the present reserve is strictly SMALLER than gamma.
Thus the new theorem neither contradicts nor silently removes that
obstruction's hypotheses. It resolves the smaller-reserve detector
question at its explicit critical boundary.

`check_boundary_arithmetic.py` checks all displayed integer identities,
the critical equality, and both sides of the endpoint switches at 505
selected first dimensions, including dimensions above one million.
The infinite claims are supported by the exact algebra above and by
the separate all-dimensional detector proof, not by these arithmetic
controls. The complete square parent, arbitrary lower widths, and its
geometric Lean formalization remain OPEN.

<!-- END VERBATIM root/NEAR_QUADRATIC_BOUNDARY_AND_BANDS.md -->


---

## Part B: Actual all-odd maximal-reserve detectors

Original component: `boundary/ALL_ODD_BOUNDARY_DETECTORS.md`. SHA256: `bd3e5bc61cb1ec9699fc7f07a565bc5a79661fe4d4f2ba4e64c676f6bc499d2c`.

<!-- BEGIN VERBATIM boundary/ALL_ODD_BOUNDARY_DETECTORS.md -->
# All-odd maximal-reserve detectors from exact overflow and projective incidence

2026-12-08. Mathematical continuation of the fixed coefficient-one bundle,
commit `cb275af8a8bc692a29bf5c27ad74dc0edabb6903`.

This note proves actual width-two-head detectors for every odd first
dimension `a>=9` with reserve `rho=(a-3)/2`.  It does not treat the original
parent as solved.  The final global width consequences require the separate
common-core arithmetic and the already established Borel and cross-head
reconstruction arguments.

## 1. Precise statement and dependencies

Put

\[
a=2s+1\ge9,\quad \rho=s-1,\quad j=s\bmod4\in\{0,1,2,3\},
\quad k=(3s+j)/4,\quad \gamma=4k-a=\rho+j.
\tag{1}
\]

Use the old `nu=1` head model with common core width `h=s`, one star
coordinate and `s-1` reserved coordinates in both long factors.  All mixed
long factors equal the star.  The k mixed first factors lie in the common
annihilator of a rho-dimensional first reserve.

**Theorem.** For every product-chain lower ideal I of rho cells in the
three reserve factors, there are actual mixed first factors and actual pure
head factors for which the homogeneous strip map is injective and the
induced map on the entire coordinate plane indexed by I has rank rho.
Each determinant is nonzero on the same fixed-support parameter family.
Consequently finitely many such detector opens can share one mixed tuple.

Dependencies from the pinned bundle:

* `sources/EXTENDED_CORE_BORDER_AND_SCHUR.md`, Sections 2 and 5: the literal
  radial and mixed equations, including both core-tail correction terms.
* `interpolation/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md`, Sections 1–3:
  the homogeneous strip solution and exact first-two-overflow formula.
* `core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md`, Sections 2–3 and 6:
  efficient ordinary groups, hierarchical scaling below the actual degree
  cutoff, and transport to a common fixed-support parameter family.

No independent Schur coefficients are prescribed here.  The new matrices
are obtained from the same actual radial elimination as those sources.

## 2. The literal reduced equations

At distinct nonzero nodes t_i with distinct squares, set D=diag(t_i), use
head slopes t_i and t_i^2 and old monomial tails

\[
Y=(t^{s+1},\ldots,t^{2s-1};t^3),\qquad
Z=(t^3,\ldots,t^{s+1};t).
\]

After writing `p_i(star)=t_i^3 v_i`, the homogeneous mixed matrix is

\[
H_X=\begin{bmatrix}XD^3\\XD^4\\X\\XD^2\end{bmatrix}.
\tag{2}
\]

If a reserved tensor has first covector alpha and its actual radial
response is f=(f_i), its extra column is

\[
Q_f(\alpha)=
\begin{bmatrix}0\\0\\X\operatorname{diag}(f)\alpha\\
XD^2\operatorname{diag}(f)\alpha\end{bmatrix}.
\tag{3}
\]

Both core-tail corrections vanish in this specialization because both
reserved long covectors annihilate every star mark.  This is a checked
vanishing for these tensors; no correction has been removed from the
general equations.

For a lower ideal I, its last-two-index projection J is Ferrers.  If its
row lengths are lambda_b and e_b is the sum of prior row lengths, assign
Y power `s+1+e_b` and Z power `4+l`.  On J, `d=e_b+l` runs once through
`0,...,|J|-1`.  Below overflow the column is a positive nonzero scalar
multiple of `Q_(t^(s+d))(alpha_i)`.

At rho=s-1, only the following cases exceed the old cutoff:

1. `|J|=rho`: every cell has first index zero, and the last two projected
   columns overflow.
2. `|J|=rho-1`: exactly one extra cell has first index one, necessarily
   over the origin; only the last projected column overflows.

If `|J|<=rho-2=s-3`, the prior scaling proof applies without change:
its actual degree condition is `s>=|J|+3`.  The former convenient
sufficient bound `s>=rho+3` is not needed when J is smaller.  Select
rho detector rows from the available gamma rows, with at most each
group's capacity one or three.  The ordinary group existence condition
`5gamma<=3a` holds for (1): it is `5j<=s+8`, including s=7,j=3 at equality.
The reserve dimension can be imposed because `a-k>=rho`.

There is just one tail-list exception: the pure C-axis of rho cells.
For it assign its one Y slot power s+2 and all C slots powers
`3,...,s+1`.  Its degrees still run through `s+3,...,2s+1`, and all the
response coefficients are positive.  No additional overflow is introduced.

## 3. Nodes that simplify both overflow columns in every parity

Let t_1,...,t_a be all complex roots of

\[
q_a(T)=T^a+T-1.
\tag{4}
\]

They are nonzero.  They are distinct: a common root of q_a and its
derivative would satisfy `T=a/(a-1)>0`, where the derivative is positive.
Their squares are distinct, since `q_a(T)+q_a(-T)=-2` for odd a.

Let E_r be the elementary symmetric functions of all a nodes.  Here

\[
E_{a-1}=E_a=1,\qquad E_r=0\quad(1\le r<a-1).
\tag{5}
\]

The pinned actual-overflow formula has

\[
A(T)=E_{a-1}+(-1)^{s-1}
  \sum_{\substack{0\le r\le s-1\\r\equiv s-1\ (2)}}E_rT^{a-1-r},
\]

\[
B(T)=-E_a+(-1)^s
  \sum_{\substack{0\le r\le s\\r\equiv s\ (2)}}E_rT^{a-r}.
\]

Thus A=1 when s is even and A=1+T^(a-1) when s is odd; B=T^a-1
when s is even and B=-1 when s is odd.  At a root of (4), `T^a=1-T`.
Writing c,c'>0 for the actual positive coefficients of the final two
projected columns, their response vectors, after the common `T^-3`
factor from the starred relation, are exactly

\[
f_-=(c-\mathbf1_{s\text{ odd}})T^{a-4}-T^{-3},
\qquad f_+=c'T^{a-3}.
\tag{6}
\]

These are evaluated at all the t_i.  Equation (6) includes the quotient
correction in polynomial division by the other-node interpolation
polynomial.  It is not a substitution into the formal low-degree functional.

Define the rho-dimensional candidate response space F as the span of

\[
T^s,T^{s+1},\ldots,T^{a-5},\quad
dT^{a-4}-T^{-3},\quad T^{a-3},
\qquad d=c-\mathbf1_{s\text{ odd}}.
\tag{7}
\]

All vectors mean their evaluations at the nodes.  Multiplication by T^3
and reduction modulo q_a replace this list by polynomials of degree less
than a:

\[
T^{s+3},\ldots,T^{a-2},\quad dT^{a-1}-1,\quad 1-T.
\tag{8}
\]

The list is independent even when d=0: the final two polynomials have
independent constant/linear coefficients, or one also has its unique
degree a-1 coefficient.  More precisely, any relation first has zero
coefficient on 1-T by its T coefficient; then the coefficient on
dT^(a-1)-1 vanishes by its constant coefficient.  The monomials are
then independent.  Evaluation is injective for degree less than a.

Put

\[
U_1=\langle\mathbf1\rangle,\qquad
U_2=\langle\mathbf1,T^{s-2}\rangle.
\tag{9}
\]

We also have `F intersect U_2=0`, hence `F intersect U_1=0`: after the
same multiplication, the two additional polynomials are T^3 and T^(s+1),
distinct from each other and from every degree in (8), and the preceding
constant/linear argument still applies.

Finally `U_2 intersect D U_2=0`.  The four functions
`1,T^(s-2),T,T^(s-1)` have distinct exponents less than a because s>=4.
The same assertion for U_1 is immediate.  Consequently
`D^(-3)U_j intersect D^(-4)U_j=0` for j=1,2.

## 4. A fixed-node projective incidence lemma

This is the new simultaneous-independence argument.

Let U be either U_1 or U_2 and let ell=dim U<=2.  Let X consist of k
generic rows in U^perp.  For unknowns `(v,P) in C^a direct-sum F`, the
augmented equations (2)–(3) are

\[
XD^3v=XD^4v=X(v+P)=XD^2(v+P)=0.
\tag{10}
\]

For a nonzero projective unknown `[v,P]`, let r be the rank modulo U of
the four vectors

\[
D^3v,\quad D^4v,\quad w=v+P,\quad D^2w.
\tag{11}
\]

For fixed `[v,P]`, (10) imposes exactly kr independent linear conditions
on the ordered k rows of X.  Thus a rank-r stratum of projective unknowns
of dimension strictly below kr cannot obstruct a generic X.

* **r=4.** Its dimension is at most `a+rho-1`, which is strictly below
  `4k=a+gamma` because gamma>=rho.
* **r=2 or 3.** A dependence in (11) supplies
  `[A:B:C:E] in P^3` and lambda in U such that

  \[
  (AD^3+BD^4+C+ED^2)v=\lambda-(C+ED^2)P.
  \tag{12}
  \]

  The nonzero polynomial `AT^3+BT^4+C+ET^2` has at most four zeros
  among the distinct nodes.  For fixed projective relation, P and lambda,
  the solution fiber in v has dimension at most four.  The corresponding
  affine incidence has dimension at most `3+rho+ell+4`.  Projection
  and then projectivization bound the rank-at-most-three locus by
  `rho+ell+6 <= rho+8`.  The homogeneous zero-unknown fiber does not
  affect this bound on nonzero projective unknowns.
* **r=1.** In particular D^3v,D^4v are dependent modulo U.  A relation
  in P^1 has coefficient polynomial `T^3(A+BT)`.  Nonzero nodes imply
  at most one zero; its solution family for v has affine dimension at
  most `1+ell+1=ell+2`.  Likewise w,D^2w are dependent modulo U;
  `C+ET^2` has at most one zero among nodes with distinct squares, so
  the affine dimension of possible w is at most ell+2.  Ignoring the
  additional restriction `w-v in F` only enlarges the set.  Projectivizing
  the pair (v,w) gives dimension at most `2ell+3<=7`.
* **r=0.** Both D^3v and D^4v belong to U, forcing v=0 by Section 3.
  Then P=w belongs to F intersect U, so P=0.  There is no nonzero
  projective unknown in this stratum.

Therefore the augmented matrix is injective provided

\[
\rho+8<2k,\qquad 7<k.
\tag{13}
\]

For all odd a>=33, write s=4u+j with u>=4 and 0<=j<=3.  Then
`rho=4u+j-1`, `k=3u+j`, and (13) follows from
`2u+j>7` and `3u+j>7`.  This is a symbolic proof for all these
dimensions, with no computation or positivity requirement on the nodes.

An injective augmented matrix contains a nonzero minor of size a+rho;
its first a columns give injectivity of H_X, and its remaining rho
columns give rank rho modulo the homogeneous image.  It also forces
rank X=k: otherwise the full augmented matrix has rank at most
`4(k-1)<a+rho`, since gamma-rho=j<=3.

## 5. Both exceptional ideal types, using one actual X per ideal

If `|J|=rho`, choose alpha_0=1 and X with rows in U_1^perp.
After individual nonzero column rescalings, the whole ideal's response
space is precisely (7), with its actual value of c.  The coefficient
c' is a harmless nonzero rescaling of the last column by (6).
The incidence lemma proves the full rho-column determinant.

If `|J|=rho-1`, its rho-1 columns with first index zero use the normal
powers and f_- from (7).  Choose

\[
\alpha_0=1,\qquad \alpha_1=T^{s-2},\qquad XU_2=0.
\tag{14}
\]

The extra origin cell has response `T^s alpha_1=T^(a-3)`, exactly the
missing final vector in (7).  Thus the **same** X annihilates both first
covectors and the incidence lemma gives the entire rho-column minor at
once.  It is not a deduction from individual surjectivity of separate
maps.  The two first covectors are independent.

In either case, complete the one or two first covectors to a rho-dimensional
reserve in ker X.  This is possible because `a-k>=rho`; only the displayed
one or two covectors occur in the ideal.  A change of pure first basis
transports that reserve to the fixed abstract reserve without changing
the actual tangent-rank assertion.

## 6. Finite base dimensions 9<=a<=31

The incidence proof deliberately uses conservative dimension bounds.
The twelve smaller odd sizes are covered by exact characteristic-zero
certificates from the script `verify_all_odd_small_bases.py`.

The nodes for these finite certificates are the integer nodes `1,...,a`,
not approximate complex roots.  The script evaluates the exact pinned
general overflow formulas A,B, preserving both symmetric-coefficient
corrections.  For one-index ideals it tests every pair
`1<=c,c'<=ceil(s/2)`; for two-index ideals every
`1<=c<=ceil(s/2)`.  This is a superset of the possible positive
coefficients for all Ferrers diagrams, including the pure C-axis exception.
All normal columns are individually scaled to monomials.  In the
two-index case the last column is the actual origin response of
alpha_1=T^(s-2), and each row of X annihilates both covectors.

For each case, random integer entries of X are selected and the last one
or two coordinates are solved **rationally** to enforce these annihilator
conditions.  The same formulas are evaluated modulo the prime 1000003;
all displayed denominators are invertible.  The exact nonzero
`(a+rho)`-square minor therefore proves a nonzero rational minor in
characteristic zero.  Each certificate records its deterministic seed,
attempt, pivot row list, determinant and factor/matrix SHA256.  The script
recomputes the selected minor independently after row selection.

Results are in `ALL_ODD_SMALL_BASE_CERTIFICATES.json`.  These are finite
base cases only; the infinite range is proved in Section 4.

The executed run produced 398 nonzero minor certificates, with no failed
specialization.  In addition, `verify_literal_boundary.py` independently
solves the original radial equations at a=9,11,13,15,33,35 and forms the
four actual mixed-head equations, including both core-tail terms at the
star factors.  Its twelve one-/two-index systems all have homogeneous
rank a and augmented rank a+rho.  The closed overflow formulas are used
only to compare the solved qstar values, not to form these rank matrices.
The original-equation results are in `LITERAL_BOUNDARY_CHECKS.json`.

## 7. Common parameter space and scope

The old no-overflow detector and the new exceptional detectors all have
rho independent first reserve covectors and long star marks.  Transporting
their reserve bases puts them in the same family: the k first factors in
a fixed codimension-rho support, and both long factors in fixed star
lines.  The mixed-factor parameter space is irreducible.  The nonvanishing
of an augmented original-radial/mixed minor is open; its projection to
mixed tuples contains a nonempty open.  There are finitely many lower
ideals, so their mixed-tuple opens intersect, also with the generic
rank-k first-mark condition.

This proves the theorem of Section 1 for every odd a>=9.  The construction
has gamma=rho+j residual rows but only claims rank rho on every rho-plane.
For j>0 it does **not** assert full-gamma detectors or a generic exact
corank formula `[K-gamma*q]_+`.  The resulting Borel stack may safely use
rho independent constraints per head block, giving the sufficient bound
`[K-rho*q]_+`.  This distinction is necessary for the subsequent saturated
core arithmetic.

The root-unity-only route and its six finite witnesses are retained in
the separate exploratory script `verify_cyclic_boundary.py`; they are
superseded by the all-parity argument above and are not a dependency.

<!-- END VERBATIM boundary/ALL_ODD_BOUNDARY_DETECTORS.md -->


---

## Part C: Borel stacking with extra residual rows

Original component: `boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md`. SHA256: `d4810b194cabb25eb16fa13d60f696717e95df7093740a79cfb571fdb4902018`.

<!-- BEGIN VERBATIM boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md -->
# Borel stacking when the residual codomain is larger than the reserve

2026-12-08. This is the precise extension needed for the new maximal-reserve
detector theorem. It adapts the pinned unchanged source
`sources/PREVIOUS_BOREL_AND_FERRERS_PROOF.md`, Section 1, from codomain
dimension rho to codomain dimension gamma>=rho.

## Statement

Fix subspaces A0,B0,C0 of codimension rho>=1 in the three core factors,
and fixed actual mixed points in A0 times B0 times C0. Let K be the
conormal of their full core tangents, with dim K>=rho. Let

\[
W=\operatorname{Ann}(A_0)\otimes
  \operatorname{Ann}(B_0)\otimes\operatorname{Ann}(C_0)\subseteq K.
\]

Every admissible actual head block p has its intrinsic map
`S_p:K -> Q_p`, where `dim Q_p=gamma>=rho`. The admissibility condition
is injection of the original homogeneous strip map; no common rational
elimination chart is fixed.

Assume that the actual block family and its admissibility open are
preserved by the product of the three connected solvable groups used
below. Assume that every rho-cell product-chain lower ideal in the
fixed coordinate bases of the three annihilators admits an actual
block whose restriction to that coordinate rho-plane has rank rho.

Then every subspace S of K admits a block with rank at least
`min(rho,dim S)` on S. Consequently q independently selected actual
blocks sharing those same mixed points can leave conormal dimension
at most

\[
[\dim K-\rho q]_+.
\tag{1}
\]

No equality with `[dim K-gamma*q]_+` is asserted.

## Proof

In the projective Grassmannian `Gr(rho,K)`, define the universally bad
locus by `rank(S_p|V)<=rho-1` for every admissible block p. Each such
condition is closed: it is the vanishing of the rho-th exterior power
of the tautological bundle map, or equivalently the corresponding
original augmented minors. An arbitrary intersection of closed subsets
is closed, so the bad locus is projective.

In each factor use the group fixing the support A0 (respectively B0,C0)
pointwise, generated by shears from an unused complement into that
support and a triangular group on the complement. Their product is
smooth, connected and solvable. It preserves the mixed points, K,
the actual block family, and admissibility. Thus it preserves the
universally bad locus. If that locus were nonempty, the Borel fixed
point theorem would give an invariant rho-plane V.

If F in V has a nonzero contraction on some x in A0, the shear
`g=I+x lambda`, for lambda in Ann(A0), yields

\[
(g^*-I)F=\lambda\otimes F(x,-,-)\in V.
\]

These give rho independent tensors annihilating A0. The original F
does not annihilate A0 and is independent of their span, contradicting
dim V=rho. Apply the same argument in each factor. Therefore V lies
in W. The diagonal torus makes it a coordinate plane, because its
weights on product-basis tensors are distinct. Triangular invariance
makes the rho coordinates a lower ideal. This contradicts its assumed
actual detector. Hence the bad locus is empty.

If dim S>=rho, restrict to any rho-plane in S. If dim S<rho, extend S
to a rho-plane in K, possible by dim K>=rho. A block injective on the
chosen plane gives the claimed rank on S. Applying this result to
the successive residual kernels proves (1). Finitely many choices
give a nonzero actual stack minor, and that open can be intersected
with the original cross-head reconstruction opens on the same
irreducible actual-factor parameter space.

The only use of the codomain dimension is that rank rho is possible.
Every closed-locus, shear, torus and triangular step depends on the
reserve/plane dimension rho. Thus gamma may be strictly greater than
rho. This identifies precisely why the new theorem can use a smaller
reserve without claiming all gamma residual rows independent.

The external fixed-point theorem is Milne, *Algebraic Groups*, corrected
2022 text, Corollary 17.3, also cited in the pinned proof:
https://www.jmilne.org/math/Books/iAG2022.pdf

In the present application, h=s, rho=s-1 and k=(3s+(s mod4))/4; the
exact core dimension is rho times `a(s+1)-2k`, hence exceeds rho.
The maximal-reserve detector theorem and its common-mixed-tuple open
establish all hypotheses before this corollary is applied.

<!-- END VERBATIM boundary/BOREL_WITH_EXTRA_RESIDUAL_ROWS.md -->


---

## Part D: Alternative proof of an already established hyperplane endpoint

Original component: `joint/HYPERPLANE_NORMAL_POOLING.md`. SHA256: `09e6790694583dfaec97c95b914a1a5c9c0410d0a53631c275419abde8b575c0`.

<!-- BEGIN VERBATIM joint/HYPERPLANE_NORMAL_POOLING.md -->
# Hyperplane normal pooling without the divisibility hypothesis

2026-12-08 JST. Paper proof; original assigned square parent remains **OPEN**.
No geometric Lean verification is claimed. The marked-only part below is proved
directly, without using the full F062 batching theorem. The free-column part uses
the actual evaluation-plane dominance lemma from the pinned
`joint-column-rounding/PROOF.md` (blob
`40df6524c244f0edc7a0cbf98016dcb421a5e04a`).

## 1. Statement and exact meaning

Work over the complex numbers. Let

\[
 d\ge2,\quad b\ge3,\quad
 t=(d-1)(b-2)+1,\quad c=t+u\quad(u\ge0).
\]

In particular, \(t\ge d\). Put

\[
 n=db-t=2d+b-3,\qquad k=\lfloor n/d\rfloor,
 \qquad q=n-dk,\qquad w=b-k.
\]

Let \(f_d(b,c,t,E)\) denote the generic conormal dimension of the span of
\(t\) actual full affine Segre tangent spaces in
\(A\otimes B\otimes C\), with dimensions \((d,b,c)\), and \(E\)
additional actual first-only arms \(A\otimes y\otimes z\).

**Theorem.** For every integer \(E\ge0\),

\[
 \boxed{f_d(b,c,t,E)
   =[t(d-1)+nu-dE]_+
   =[dbc-t(d+b+c-2)-dE]_+}
 \tag{1}
\]

holds if any of the following conditions is satisfied:

1. \(u=0\), with no further restriction;
2. \(q=0\), with no further restriction;
3. \(0<q<d\), \(k\ge d-q\), and \(w\ge\max(2,q)\).

For this endpoint, write \(b-3=\ell d+q\). Then
\(k=\ell+2\) and \(w=\ell(d-1)+q+1\), so in the third case the
second gate on \(w\) is automatic and it is enough that
\(\ell+q\ge d-2\).

This is the endpoint \(h=d-1\) of the preceding normal-column setup. It
removes that theorem's requirement \(h\mid d\) at this endpoint. For
\(d\ge3\), \(d-1\nmid d\). The theorem does not remove the hypothesis
\(t\le c\): it does not establish the original square mixed-arm map when
its marked third factors are dependent.

## 2. Initial conormal and a direct single-normal proof

Take generic actual pairs \((x_i,y_i)\in A\times B\), \(1\le i\le t\),
and choose the independent third factors to be the first \(t\) coordinate
vectors of \(C\). Set

\[
 P=\operatorname{span}\{x_i\otimes y_i:1\le i\le t\},
 \qquad L=P^\perp\subset A^*\otimes B^*.
\]

Since \(t<db\), a coordinate-pair witness proves
\(\dim P=t\), hence \(\dim L=n\), on a nonempty open set. A dual
tensor is a list of \(c\) bilinear forms. The full C-arm of every mark
places every form in \(L\). At marked column \(i\), the A- and B-arms
also require

\[
 N_i=L\cap(x_i\otimes B+A\otimes y_i)^\perp.
\]

After these tangent equations, the remaining \(t-1\) radial pairs are
generic rank-one evaluations on a vector space of dimension
\((d-1)(b-1)\). Their generic independence follows by choosing their
projections to be distinct coordinate pairs. Therefore

\[
 \dim N_i=(d-1)(b-1)-(t-1)=d-1.
 \tag{2}
\]

These nonempty opens for all labels coexist on the same irreducible actual
pair parameter space. Thus the initial conormal is exactly

\[
 \bigoplus_{i=1}^t N_i\ \oplus\ L^{\oplus u},
 \qquad D_0=t(d-1)+nu.
 \tag{3}
\]

Fix an additional generic \(y_*\in B\). The evaluation
\(\operatorname{ev}_{y_*}:N_i\to A^*\) is injective. Indeed, a form in
its kernel annihilates both \(y_i\) and \(y_*\) in B and \(x_i\) in A,
so it is a form on dimensions \((d-1,b-2)\). The other

\[
 t-1=(d-1)(b-2)
\]

generic projected radial pairs span that entire tensor product, again by
the coordinate-pair witness. This proves the kernel is zero on a
nonempty open, simultaneously for all \(i\). Every evaluated form
annihilates \(x_i\). By (2), its image is **exactly**

\[
 \operatorname{ev}_{y_*}N_i=x_i^\perp\subset A^*.
 \tag{4}
\]

This equality is the decisive point: the marked images are actual
independently varying hyperplanes, not arbitrary subspaces inferred from
a dimension count or from subset ranks.

## 3. A coordinate incidence lemma for actual common-vector probes

Let \(S_1,\ldots,S_v\subset A^*\) be independently general subspaces
of prescribed dimensions \(s_i\), with \(0\le s_i\le d\). For a
coefficient matrix \(Z=(z_{ji})\), consider

\[
 \Psi_J:\bigoplus_iS_i\longrightarrow(A^*)^{J},
 \quad (v_i)_i\longmapsto\left(\sum_i z_{ji}v_i\right)_{j=1}^J.
\]

For generic subspaces and generic \(Z\), simultaneously for every
prefix \(J\),

\[
 \operatorname{rank}\Psi_J=\min\left(dJ,\sum_i s_i\right).
 \tag{5}
\]

For a witness, allocate to each successive \(S_i\) its \(s_i\)
successive coordinate axes cyclically modulo \(d\), continuing the
cyclic counter from the preceding subspace. No subspace repeats an axis
because \(s_i\le d\). The number of appearances of each coordinate
is either \(\lfloor\sum s_i/d\rfloor\) or its ceiling. Choose distinct
positive \(\lambda_i\) and let \(z_{ji}=\lambda_i^{j-1}\). On each
coordinate the restricted coefficient matrix is Vandermonde, so its
rank is the smaller of \(J\) and the incidence count. Summing these
balanced ranks gives (5). All required rank conditions are nonempty
Zariski-open conditions on the product of Grassmannians and coefficient
space. There are only finitely many prefixes before saturation.

In the marked-only case, (4) means the target product consists of
\(t\) hyperplanes. Since the \(x_i\)'s are independently general,
the actual map to this product is dominant. The nonempty normal-rank
opens and the inverse image of (5) intersect in the actual factor
parameter space. The coordinate hyperplanes need not themselves
satisfy the generic normal equations: they witness a nonempty target
open, which is then pulled back by dominance.

Each row of \(Z\) is precisely one actual first-only probe with B-factor
\(y_*\) and C-factor \(\sum_i z_{ji}e_i\). Thus (3)--(5) prove (1)
for \(u=0\), for every \(E\), including nonsaturated prefixes.

## 4. Pooling the free columns

For each free column \(j\), choose a \(k\)-plane \(Y_j\subset B\)
and first apply \(k\) actual probes with C-factor that coordinate
vector and B-factors a basis of \(Y_j\). The surviving free space is

\[
 H_j=(P+A\otimes Y_j)^\perp,
 \qquad \dim H_j=q.
\]

The generic dimension is obtained from independent projected radial
pairs in \(A\otimes(B/Y_j)\); it imposes exactly \(dk=n-q\)
conditions. Consequently each earlier prefix of these \(k\) probes
also has full possible rank \(d\) per probe. The probes supported in
different free columns do not interact, so the first \(ku\) probes
have rank \(dku\). If \(q=0\), they kill all free columns.

If \(q>0\), invoke the pinned actual evaluation-plane lemma: under
\(k\ge d-q\) and \(w\ge\max(2,q)\), for generic common actual pairs
and \(y_*\), the rational map

\[
 Y_j\longmapsto\operatorname{ev}_{y_*}(H_j)
 \quad\hbox{from }\operatorname{Gr}(k,B)
 \hbox{ to }\operatorname{Gr}(q,A^*)
\]

is dominant, with evaluation injective. Independent variables \(Y_j\)
give product dominance for the SAME fixed generic common pairs and
the SAME \(y_*\). Combining this with the dominant projection to the
independent actual \(x_i\)'s proves that the complete map to the
product of the marked hyperplanes and the free \(q\)-planes is
dominant. More explicitly, a nonempty open of actual pair parameters
projects dominantly to the \(x_i\)-space, and above every generic such
pair tuple the free-plane maps are dominant; hence a nonempty target
open has nonempty inverse image. The finite normal-rank and projection
conditions are all retained.

Apply (5) to the \(t\) hyperplanes and the \(u\) free \(q\)-planes.
The subsequent probes have common B-factor \(y_*\), with their
Vandermonde C-coefficients on all \(t+u\) columns. Every subsequent
prefix has rank

\[
 \min(dJ,t(d-1)+uq).
\]

Together with the initial \(ku\) free probes this is
\(\min(dE,D_0)\) for every total prefix \(E\). The dimension lower
bound for full tangent spaces and first-only arms is exactly the
positive part in (1), so the generic upper bound is equality. Extra
probes after saturation are unrestricted.

## 5. A perfect rectangular corollary with all dimensions unbounded

For every odd integer \(d\ge5\), put

\[
 b=d+1,\quad t=d^2-2d+2,\quad
 g=\frac{3d-1}{2},\quad
 a=gd,\quad
 u=\frac{d-1}{2}t,\quad c=t+u=\frac{d+1}{2}t,\quad r=gt.
\]

The local quantities are \(n=3d-2\), \(k=2\), \(q=d-2\),
\(w=d-1\), so the free-plane gate holds. Moreover,

\[
 t(d-1)+nu=d(g-1)t.
 \tag{6}
\]

Split the a-dimensional factor into \(g\) groups of dimension \(d\)
and assign \(t\) full marks to each. Every group sees
\(E=(g-1)t\) actual external first-only arms from the other groups.
The local projection from the common actual parameter space is
surjective onto the own factors and external pairs of each group.
Thus the nonzero local maximal minors coexist on the same irreducible
parameter space. By (1) and (6), every group has zero conormal, so
the original tangent map is onto. The identity

\[
 abc=r(a+b+c-2)
\]

proves exact generic rank \(r\) by the usual parameter lower bound
and dominance of the sum map. The factors are sorted as \(b\le a\le c\)
and \(c\le(a-1)(b-1)\). For example:

| d | sorted format (b,a,c) | r |
|---:|---:|---:|
| 5 | (6,35,51) | 119 |
| 7 | (8,70,148) | 370 |
| 9 | (10,117,325) | 845 |

These are consequences of the present auxiliary theorem. No claim
is made that they are new relative to the full literature or every
prior construction. The marked-only \(b=3,t=d\) subcase already follows
from the pinned proportional-scaling theorem.

If \(N=abc\), surjectivity supplies a nonzero \(N\)-square minor of
the ORIGINAL tangent matrix, of degree at most \(2N\). The elementary
Cartesian grid lemma gives factor coordinates in \(\{0,\ldots,2N\}\),
fixed before any target tensor is specified. This bound is applied to
the original Jacobian minor, not to a rational normal-space numerator.
It proves a uniform fixed tangent decomposition, not rank at most r
for every tensor.

## 6. What remains missing for the square parent

The square reduction's overmarked triple groups generally have
\(t>c=m\). Their third factors cannot be normalized to independent
coordinate columns, so (3) no longer holds. This theorem proves no
new joint injectivity assertion for those dependent-column groups.
Likewise, knowing only that each \(M_{j,G}\) is injective, or that
every subset of image spaces has the expected sum dimension, does
not justify treating those images as independent generic planes.
The exact equality (4) and the actual conditional dominance in
Section 4 are the reasons the present proof avoids that gap.

The original assigned parent and its geometric Lean formalization
remain OPEN. Finite checks accompanying this proof test literal
actual systems and do not establish its infinite quantifiers.

<!-- END VERBATIM joint/HYPERPLANE_NORMAL_POOLING.md -->


---

## Part E: Saturation of a single actual normal batch

Original component: `audit/NORMAL_BATCH_SATURATION.md`. SHA256: `29b1bf32745e44e0d284ba3859af49977680bc2237dc10343dbca614ee93ef3c`.

<!-- BEGIN VERBATIM audit/NORMAL_BATCH_SATURATION.md -->
# Saturation of a single actual marked-normal batch

2026-12-08. Paper auxiliary lemma, not closure of the assigned square parent.

## Statement and provenance

Let `A,Z` be complex vector spaces of dimensions `a>=3,d>=2`. Let

\[
1\le h<d,\qquad p=(a-1)(d-1)+1-h.
\]

For generic actual pairs `(x_i,z_i) in A x Z`, `1<=i<=p`, define

\[
N_i=\{F\in A^*\otimes Z^*:F(x_i,-)=F(-,z_i)=0,
\ F(x_j,z_j)=0\ (1\le j\le p)\}.
\]

These are `h`-dimensional. Fix a generic common `x_0 in A`. For every subset `I` of labels,

\[
\operatorname{rank}\left(\bigoplus_{i\in I}N_i\longrightarrow Z^*,
 (F_i)\longmapsto\sum_{i\in I}F_i(x_0,-)\right)
=\min(h|I|,d),                                                    \tag{1}
\]

except `(a,d,h)=(3,3,1)`. In that exception the rank is `min(|I|,2)`.
The common tuple of actual pairs and `x_0` can satisfy (1) for all subsets simultaneously.

The case `h|I|<=d`, including its parity repairs, and the exceptional exact statement are dependencies from `Friedland/F062_NORMAL_BATCH.md`, blob
`6416ad8ebc75914b93b8e3a8400b2e0bbf138bc2`, read at commit
`b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`. Its unchanged source is included as
`F062_NORMAL_BATCH_SOURCE.md`. The addition here is saturation when `h|I|>d`,
especially when `h` does not divide `d`. No assertion of literature priority is made.

## Cauchy family of actual normals

Use `d` distinguished labels with `z_j` a basis. In the first factor use three
coordinates `e_0,e_{a-2},e_{a-1}`, and let

\[
x_j=w_je_0+v_je_{a-2}+e_{a-1},\qquad
\beta(z_j)=1,\quad\alpha_k(z_j)=u_{jk}.
\]

The `v_j` are distinct and nonzero. Add `(a-3)(d-1)` marks whose first factors
are the other coordinate rows and whose second factors span `ker beta` in each
row. Add `d-h-1` marks on `e_0`, with second factors a basis of
`ker(beta,alpha_1,...,alpha_h)`. This makes exactly `p-d` background labels.

For distinguished label `i`, each normal basis element indexed by `k` has
`e_0` row `alpha_k-u_ik beta`. Its last two rows are uniquely determined by
the radial equations. Evaluation at `x_0=e_{a-1}` is the row vector

\[
D_{(i,k),j}=K_{ij}(u_{jk}-u_{ik}),\qquad
K_{ij}=\frac{v_iw_j-v_jw_i}{v_j-v_i}=K_{ji},\quad D_{(i,k),i}=0.       \tag{2}
\]

This is an actual normal-space family, not a freely specified coefficient matrix.
Independence of `beta,alpha_1,...,alpha_h` is an additional nonempty open condition.
For a nonzero minor in the parameters `u,w,v`, it may be imposed afterward:
a minor nonzero at a special choice stays nonzero on an open subset, which
intersects the independence open. Thus zero layers at an intermediate degeneration
cause no obstruction to the resulting actual witness.

## Reduction to the first saturated batch

It suffices to prove (1) for `s=ceil(d/h)` labels. Every larger set contains such
a subset. If `hs=d`, F062 already applies. Hence assume

\[
(s-1)h<d<sh.
\]

In particular `h>=2` and `2<=s<=d`. Relabel the desired batch as the first
`s` distinguished labels `I`. Distinct subset witnesses yield nonzero maximal
minors in the same irreducible actual-pair parameter space; a finite product
then gives the simultaneous statement.

## Even batch size

Suppose `s` is even. Split `I` into equal sets `G_0,G_1`, setting
`w=u_1=0` on `G_0`, `w=u_1=1` on `G_1`, and `u_k=0` there for `k>=2`.
The first-layer `s x s` matrix on `I` has zero diagonal blocks and invertible
off-diagonal scaled Cauchy blocks, hence is invertible.

Partition the other `d-s` distinguished columns into sets `J_2,...,J_h` of
sizes at most `s`; this is possible because `d<=hs`. On `J_k` set `u_k=1`,
all other `u_l=0`, and `w_j=2v_j`. Layer `k>=2` vanishes on `I` and on
`J_l` for `l!=k`. Its entries on `J_k` are

\[
\frac{v_j(2v_i-w_i)}{v_j-v_i}.
\]

Select `|J_k|` distinct rows among the `s` label rows in that layer. Each selected
square block is a scaled Cauchy matrix and is invertible when also `2v_i-w_i!=0`.
There are `s+sum |J_k|=d` selected rows. Block elimination proves their `d x d`
minor is nonzero.

## Odd batch size: a truncated corank-one repair

Suppose `s>=3` is odd. Put `|G_0|=(s-1)/2`, `|G_1|=(s+1)/2` and use the same
first-layer data on `I`. The first-layer square matrix has rank `s-1`, with a
one-dimensional right kernel `n` supported on `G_1`; all entries there are
nonzero by maximal Cauchy minors. Choose one additional distinguished column
`j_0` of `G_0` type. The `s` first-layer rows on `I union {j_0}` have rank `s`.

Partition the remaining `d-s-1` distinguished columns into `J_2,...,J_h`, with

\[
|J_2|\le s-1,\qquad |J_k|\le s\quad(k>=3).
\]

Such a partition exists since `d<=hs`. Give these columns the same data as in
the even construction. Select all `s` first-layer rows, `|J_2|+1` second-layer
rows whose label set `R_2` contains at least one `i_* in G_0`, and `|J_k|` rows
in every layer `k>=3`. These are exactly `d` selected rows.

At this specialization the square selected matrix has rank `d-1`. Its right
kernel is `n` on `I`, extended by zero. Its left kernel `lambda` is supported
on the selected second-layer rows, and is the unique dependence of their
`(|J_2|+1) x |J_2|` Cauchy block. When `J_2` is empty, this simply means
`lambda=e_{i_*}^*`.

Choose `s_0 in G_1` and perturb `u_{s_0,2}` by `epsilon`. Only second-layer
rows change. For `i in G_0`,

\[
(D'n)_i=K_{i,s_0}n_{s_0}\ne0.                                      \tag{3}
\]

To make `lambda D'n` nonzero, place the distinct nodes indexed by `J_2`
arbitrarily close to the nodes indexed by `R_2\setminus\{i_*\}`. Scaling those
columns by their nonzero node differences makes them tend to the corresponding
coordinate columns. Consequently the projective limit of `lambda` is the
`i_*` coordinate covector. By (3), the limiting product is nonzero. Distinct
nearby choices therefore give `lambda D'n!=0`.

For a square matrix of rank `d-1`, a nonzero product of left kernel, derivative,
and right kernel is equivalent to a nonzero first coefficient of its determinant:
choose invertible bases taking the base matrix to `diag(I_{d-1},0)` and expand.
Hence the selected determinant is a nonzero rational function of `epsilon`.
Some nonzero parameter yields full rank `d`. Intersect with the independence
open for `beta,alpha_1,...,alpha_h` and the distinct-node opens to obtain the
actual normal-space witness. This proves saturation in all the remaining cases.

## What this does not prove

Equation (1) concerns **one** common-point evaluation of any chosen batch.
It does not remove the `h|d` assumption from the entire multiple-probe theorem,
nor prove the mixed-arm square parent. A single overfull batch retains
`hs-d` coupled degrees of freedom; they cannot be treated as new independent
normal columns without another argument.

A sharp elementary warning: in `W=C^3`, let

\[
S_1=\langle e_1,e_2\rangle,\quad
S_2=\langle e_1,e_3\rangle,\quad
S_3=\langle e_1,e_2+e_3\rangle.
\]

Every subcollection has sum dimension `min(2|I|,3)`. Nevertheless, for three
general vectors `v_i in C^2`, the map

\[
\bigoplus_{i=1}^3 S_i\longrightarrow W\otimes C^2,
 (s_i)\longmapsto\sum_i s_i\otimes v_i
\]

has rank `5`, not `6`. Any relation `sum c_i v_i=0` gives the nonzero kernel
tuple `(c_i e_1)`. Modulo the common line, the three remaining directions are
independent, so the rank is exactly `5`. Thus even maximal rank of every
one-probe subset does not provide all the intersection information needed for
joint probes. This is a linear-algebra counterexample to an inference, not
a tensor-variety counterexample.

## Executed exact controls

`verify_normal_batch.py` independently forms the literal constraints
`F(x_i,-)=0`, `F(-,z_i)=0`, `F(x_j,z_j)=0` over GF1009 and GF1013.
All `a in {3,4}`, `2<=d<=11`, `1<=h<d` were checked: 220 actual systems,
758 selected-batch ranks, including the exceptional case. Twenty odd truncated
Cauchy fixtures additionally verify base rank `d-1`, nonzero kernel-derivative
product, and a full-rank perturbation. No retries occurred. These finite checks
do not replace the preceding symbolic proof. Full deterministic seeds and
results are in `NORMAL_BATCH_CHECKS.json`.

<!-- END VERBATIM audit/NORMAL_BATCH_SATURATION.md -->


---

## Part F: Obstruction to one fixed-pair dominance method

Original component: `joint/FIXED_PAIR_DOMINANCE_OBSTRUCTION.md`. SHA256: `85b98d17408c80160f5d0e685b8157e16e1f77b64a9824a833029ef935a89021`.

<!-- BEGIN VERBATIM joint/FIXED_PAIR_DOMINANCE_OBSTRUCTION.md -->
# Why full Grassmann dominance does not directly transfer to square mixed arms

2026-12-08 JST. This is an obstruction to one proof strategy, not an obstruction
to the required tangent span or a claimed counterexample to Friedland.

## General dimension bound

Fix all actual long-factor pairs \((y_i,z_i)\) in an original group
decomposition. Let one first-factor group have dimension \(d\) and \(t\)
own full marks. Its conormal \(W\), after all first-only arms and its
own long arms, depends only on its \(t\) projective first factors.
Assume its generic dimension is \(\delta\), and that promotion of one
chosen mixed mark gives an injective actual long-arm evaluation

\[
 M_x:W\hookrightarrow
 (B/\langle y_*\rangle)^*\oplus(C/\langle z_*\rangle)^*=H,
 \qquad\dim H=L=b+c-2.
\]

The image-plane map is a rational map from an open subset of

\[
 (\mathbf P^{d-1})^{t+1}
 \quad\hbox{to}\quad\operatorname{Gr}(\delta,H).
\]

The additional projective factor is the actual first-factor component of
the mixed mark. No other first factors enter this group's conormal: the
outside arms are whole A-group arms and depend only on their fixed long
pairs. Scaling any own or mixed first vector leaves the relevant subspace
unchanged. Consequently

\[
 \dim\overline{\operatorname{im}}\le(t+1)(d-1).
\]

In particular, a necessary condition for this rational map to be dominant
onto the full Grassmannian is

\[
 \boxed{\delta(L-\delta)\le(t+1)(d-1).}
 \tag{1}
\]

This bound applies to each fixed generic common-pair tuple; allowing all
long pairs to vary would be a different map, with a larger parameter
space, and (1) is not asserted for that map.

## An infinite original square family where dominance is impossible

Take \(a=9\) and any even \(m\ge70\). Put
\(r=\lceil9m^2/(2m+7)\rceil\) and \(L=2m-2\). Exact polynomial
division gives

\[
 \frac{9m^2}{2m+7}
 =\frac{9m}{2}-\frac{63}{4}+
   \frac{441}{4(2m+7)}.
\]

The last summand lies in \((0,3/4]\), so

\[
 r=\frac{9m}{2}-15.
\]

Use the prior valid first-factor partition \(9=4+3+2\) and floor
allocations \(t_d=\lfloor dr/9\rfloor\). They are

\[
 t_4=2m-7,\qquad t_3=\frac{3m}{2}-5,\qquad t_2=m-4,
 \qquad r-(t_4+t_3+t_2)=1.
\]

The pinned exact local pair, triple and quadruple theorems give residual
dimensions

\[
 \delta_4=46,\qquad
 \delta_3=[35-m/2]_+=0,\qquad
 \delta_2=m+22.
\]

The sum is \(m+68\le2m-2=L\), so the single mixed mark has sufficient
dimension to kill the whole residual conormal. Each individual group
evaluation is injective by the pinned promotion argument. Nevertheless,
for the pair group the difference between target Grassmann dimension and
parameter dimension is

\[
 (m+22)(m-24)-(m-3)=m^2-3m-525>0
 \qquad(m\ge70),
\]

and for the quadruple group it is

\[
 46(2m-48)-(6m-18)=86m-2190>0.
\]

Neither nonzero image-plane map can be dominant for any of these widths
when the common long pairs are fixed. Therefore the free-column proof's
full-Grassmann dominance mechanism cannot simply be transplanted to
these square group images by varying first factors alone.

The desired condition is only that the two actual images intersect
trivially. A low-dimensional image family may still meet that open
transversality condition. Nothing here proves the intersection is
nonzero, and no conclusion about an actual tensor defect follows.
A successful continuation must exploit the relative position of the
actual images or vary the common long pairs jointly; it need not prove
dominance onto the product of entire Grassmannians.

## Dependencies and verification

The exact local formulas and valid promotion ranges are the pinned
`quadruple-satellite-merging/PROOF.md`, blob
`25a939eca6d6d8f61020276bed7ea2bb128b4ba1`, and
`uniform-satellite-overmark/MIXED_NEXT.md`, blob
`f5c4918d870163de000d5b57ccc5bfca8cc4dec8`, both read at main
`b595734ad19fa1f9a2a4811d6fc5111cd3d101fe`.
The algebraic inequalities are proved above. An independent integer
control script checks 1000 even widths, including the equality endpoint
\(m=70\), and does not substitute finite testing for that proof.

<!-- END VERBATIM joint/FIXED_PAIR_DOMINANCE_OBSTRUCTION.md -->


---

## Part G: Concurrent source comparison and stronger prior endpoint theorem

Original component: `joint/DENSE_NORMAL_UPDATE.md`. SHA256: `b39d83d1b7113239760b93ab446d9c47c908126c67569a7cbd34b6aebf052b24`.

<!-- BEGIN VERBATIM joint/DENSE_NORMAL_UPDATE.md -->
# Concurrent dense-normal update and correction of the historical comparison

2026-12-08 JST. Read at main
`004b32a37e1d3d1fd5bd98fedc8a6775518f9289`, following the new ledger entry
reported at blob `abc02f3fccb7596a2e961816614f105711194afe`.

## Main conclusion: the endpoint is already covered by a stronger old theorem

The fixed `HYPERPLANE_NORMAL_POOLING.md` is a valid alternative proof of a
restricted endpoint theorem, but **none of its parameter coverage is new
relative to the full preceding repository history**. In particular its free
column restrictions are unnecessary for the endpoint's already established
status. The original comparison against F062's `h|d` condition was only a
comparison with that particular theorem and did not establish a gap in all
earlier work.

The decisive earlier source is **2026-12-03 normal-restriction, Theorem 3**,
Git blob `23e1d2b01cc3d0f77e35ac6c940292ed0c7a555d`, copied unchanged as
`sources/NORMAL_RESTRICTION_PROOF.md`. Its title is "one hyperplane layer,
no rounding for any b>=p". It already establishes exact corank for all
numbers of external columns and every number of additional arms. The
earlier complementary-batches theorem also covers the marked-only endpoint,
since its complementary normal codimension is one, which divides every
first-factor dimension. Complementary-batches explicitly points back to
the full hyperplane theorem for the stronger free-column statement.

The corrected position of this continuation's hyperplane manuscript is
therefore: **an independently reconstructed restricted proof, explicit
actual-factor implementation, and verification record for an already
proved endpoint**. The independently reconstructed equality between the
normal evaluation image and the actual hyperplane is also present in
the earlier proof. It must not be presented as a new geometric insight or
as newly solved tensor formats. Its perfect rectangular corollary likewise
adds no coverage beyond this stronger prior theorem and the usual group
gluing. The boundary-detector theorem developed elsewhere in this
continuation is a separate result and is not affected by this comparison.

The fixed main manuscript and its already issued review have not been
edited. Main manuscript SHA256 remains
`09e6790694583dfaec97c95b914a1a5c9c0410d0a53631c275419abde8b575c0`.
This update records the broader source comparison explicitly.

## Exact translation of every hypothesis and formula

Denote the earlier normal-restriction variables by
\((a_0,b_0,t_0;p_0,q_0)\). Its dummy arms vary the entire factor of
dimension \(t_0\). This continuation uses
\((d,b,c;t,E)\), with first-only arms varying the factor of dimension d.
Permuting the three tensor factors gives the following exact dictionary:

| Earlier normal-restriction notation | This continuation |
|---|---|
| \(a_0\) | \(b\) |
| \(b_0\) | \(c\) |
| \(t_0\) | \(d\) |
| marked count \(p_0\) | \(t\) |
| dummy count \(q_0\) | \(E\) |
| normal dimension \(h_0=t_0-1\) | \(d-1\) |
| free normal dimension \(d_0=a_0t_0-p_0\) | \(n=db-t\) |
| unmarked width \(u_0=b_0-p_0\) | \(u=c-t\) |

Theorem 3's assumptions translate to

\[
 b\ge3,\qquad d\ge2,\qquad
 t=(b-2)(d-1)+1,\qquad c\ge t.
\]

Its setup condition \(t_0\le p_0\) holds because
\(t-d=(b-3)(d-1)\ge0\). Its upper condition
\(p_0\le(a_0-1)(t_0-1)\) holds because the difference is \(d-2\ge0\).
Thus all assumptions, including d=2 and b=3 endpoints, match.

The earlier total conormal count translates to

\[
 D=p_0h_0+d_0u_0=t(d-1)+(db-t)(c-t).
\]

Consequently that theorem already gives

\[
 \boxed{
 f_d(b,c,t,E)
 =[t(d-1)+(2d+b-3)(c-t)-dE]_+
 }
\]

for **every** \(d\ge2,b\ge3,c\ge t,E\ge0\), with no divisibility
condition and no free-plane dominance gate.

The earlier proof's carry argument was checked directly. First kill full
batches of external dimensions. A prospective external probe embeds its
remaining r_E-dimensional kernel in the common target. Marked normal
evaluations are the actual hyperplanes annihilating the marked vectors.
Choose an incomplete equality group whose marked vectors have maximal
restriction rank on that external image, using their spanning property;
fill all other equality groups to size d. This makes the two remainder
images have their maximal possible sum dimension. One actual mixed probe,
and when necessary one last pure normal probe, remove the remainder with
the exact budget and optimal prefixes. This directly handles the shared
remainder without full Grassmann dominance. It is mathematically stronger
at this endpoint than the fixed continuation proof.

## What the new dense chart does prove

The new concurrent source `dense-normal-plane/PROOF.md`, blob
`25bf7a18662723ce68217d404f7cb1deaf2a7561`, supplies a valid sufficient
condition for a different, general auxiliary assertion. For

\[
 b=k+w,\qquad0<q<d,\qquad w-1\ge q,
 \qquad k(w-1)\ge q(d-q),\qquad t=dw-q,
\]

the actual free-column evaluation-plane map from \(\operatorname{Gr}(k,B)\)
to \(\operatorname{Gr}(q,A^*)\) is dominant. This can replace the earlier
chart's condition \(k\ge d-q\) in appropriate general marked-normal
problems. The source also composes either chart with **any** exact
marked-only floor/ceiling threshold theorem. Its broader assertion is not
limited to the hyperplane endpoint.

I checked the complete differential construction. The selected cells
\(j(\alpha,p)=1+(((p-q)q+\alpha)\bmod(w-1))\) are distinct as alpha
varies for a fixed p. Each slot has at most k different p's by the capacity
condition. The displayed rank-one replacements annihilate every stated
normal: their +1 and -1 contributions cancel, and each replacement has
its unique selected-cell pivot. Together with the retained coordinate
pairs they give exactly dw-q independent actual rank-one pairs. Only
the retained cells \(e_p\otimes f_0\) are lifted into Y0.

Differentiating their actual equations gives the target-coordinate entries
\(S_{j(\alpha,p),:}a_p\). For each slot j these are at most k
Vandermonde evaluations at distinct p's, hence independent. Different
slots use disjoint rows of S. The differential therefore has exactly the
required full rank q(d-q), and the stated generic and common-pair product
dominance follows from nonzero pivots and minors over C. No abstract
independence of normal entries is being assumed.

For reference only, in the fixed endpoint manuscript write
\(b-3=\ell d+q\). Then \(k=\ell+2\) and
\(w-1=\ell(d-1)+q\), so the new chart would replace its sufficient gate
by

\[
 (\ell+2)(\ell(d-1)+q)\ge q(d-q).
\]

This is an immediate extension **relative to that restricted proof only**.
It is not additional endpoint coverage, because the older Theorem 3
already covers every u without either gate. The new concurrent source
also retains the independent marked-column condition t<=c and does not
resolve the original square group's dependent-column mixed-arm problem.

## The q>1 derivative reshape correction and the present checks

The corrected concurrent `verify.py`, blob
`660abb5b024fc057225c43e36915afda2efb1d1c`, was read in full. Its RHS
matrices are concatenated in the order

\[
 (\text{S variable }(j,l),\ \text{normal index }\alpha).
\]

After solving the normalized derivative equations, the correct array
interpretation is `(d,w,w*k,q)`, followed by selecting f_0 and outside
first rows, transposing to `(outside-row,alpha,S-variable)`, and flattening
the first two axes. This is the corrected implementation. It also checks
entrywise equality with the separately constructed slot/Vandermonde
derivative before testing rank, so the q-index ordering is not inferred
from rank alone.

**That derivative RHS reshape is not used anywhere in this continuation's
hyperplane pooling verifier.** The latter reconstructs actual normal
nullspaces and evaluates them by
`forms.reshape(d,b,-1)` followed by
`einsum('abh,b->ah',...,y)`. Here the only last index is the basis-column
index of actual forms; there is no S-variable index to interchange with
it. The independent literal tensor-derivative checker does not use that
reshape at all. The boundary finite-base and literal controls likewise do
not construct or reshape any free-plane differential RHS. Their provenance
and equations are independent of the corrected concurrent derivative code.

Accordingly the discovered reshape correction does not invalidate the
reported 46 hyperplane systems/650 reduced prefixes, 10 literal systems/
100 literal prefixes, or the complementary boundary literal controls.
No old suite was rerun merely because an unrelated verifier had an index
bug. This is a code-path audit; I did not replay the concurrent source's
48 differential charts or its 406 prefix checks and do not claim to have
done so.

The four newly read source copies are unchanged and pinned separately in
`DENSE_NORMAL_SOURCE_MANIFEST.json`. Earlier proof/review hashes and
verification evidence remain unchanged. The original assigned parent
remains OPEN.

<!-- END VERBATIM joint/DENSE_NORMAL_UPDATE.md -->
