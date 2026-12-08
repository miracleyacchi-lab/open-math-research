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
