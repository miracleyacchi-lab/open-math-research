# Independent audit: rank strata and exceptional paired receivers

2026-12-08 JST. This file reviews existing project lemmas, supplies separate
structural lemmas for the paired-nu3 incidence argument, and records the
completed independent paper audit of the uniform-cap theorem and its exact
both-parity tail in Sections 9--10. Those manuscripts pass the paper review
under their explicitly cited inherited geometric inputs. This is not a
Lean-kernel verification of the geometry, and the assigned parent remains
open below the resulting tail.

## 1. Audited baseline and precise verdict

Reviewed file:
`../linear-surplus-and-attainable-kernel-jets/ferrers/LINEAR_SURPLUS_UNIVERSAL_DETECTORS.md`.
SHA-256:
`8b800b1d2e90d8be0b6f632a740c5cc59a79c48e545e0ac0066f434bb079c9ef`.
The accompanying actual paired model is
`../linear-surplus-and-attainable-kernel-jets/nu3/NONZERO_TAIL_PAIRED_REDUCTION.md`.

### Lemma 2.1: uniform fibers and matrix-rank strata

The stated proof is valid in its given setting over C. The following
points were checked independently.

* For nonzero output z, fixing the projective input and requiring its
  output to equal z fixes its affine tensor scale. Nonzero decomposable
  tensor factorizations still have exactly one C-star scalar freedom.
* A positive-dimensional projective component in the projective preimage
  of the output line meets the kernel hyperplane. If that component is
  not in the hyperplane, its intersection has dimension one less and
  lies in the Segre base. This gives the uniform fiber bound b+2,
  including the convention b=-1 for an empty base.
* A rank-r matrix is represented by two full-column-rank ordered factor
  matrices. Its entire factorization fiber is GL_r, of constant dimension
  r^2. The equation that the matrix lies in the linear kernel is invariant
  on that entire fiber. Thus subtracting r^2 after the last-pair fiber
  bound is justified; a varying or artificially chosen factorization
  is not being treated as unique.

The resulting codimension lower bound holds on every nonempty fixed-rank
matrix orbit. It is not inferred from only the codimension of the full
linear kernel, which would be insufficient for the later group action.

### Lemma 2.2: quotients and independent long-coordinate changes

The quotient-base estimate is valid. Away from the old base, points of
the new base map to P(D); its dimension is at most E-1, and the old
projective fiber dimension is at most b+1. The remaining part is contained
in the old base. This proves the bound b+E, with E=0 treated separately.

For each projective rank-r point of P(S), transitivity of
GL(V) times GL(W) on the rank-r orbit identifies the codimension of the
bad parameter set with the corresponding orbit codimension. The incidence
dimension is at most dim G+(d-1)-(c-E), strictly below dim G when
d<=c-E. There are finitely many ranks, and injectivity is an open minor
condition. Thus there is a nonempty open set of good base changes.
Finite simultaneous coordinate deletions are allowed because G is
irreducible. No claim about an infinite arbitrary family of deletions
is needed or made.

### Lemma 3.1: all decomposable zeros of the actual response

The leading-term argument is valid for the displayed response formula.
Let d=deg B, f=deg C and q=d+f. When q>=rho, the top low-sector degree is
q-rho+1. Its coefficient is a nonzero product of leading coefficients
and the positive integer floor(s/2)-floor(d/2); the latter is at least
one because d<=s-2. No lower total input degree contributes this same
low-sector degree. Below-overflow outputs start at rho+3, while all
overflow outputs have degree at most rho-1. The exceptional output has
only a constant and the separate degree a-1.

When q=rho-1, the exceptional constant is the negative product of the
two leading coefficients and cannot cancel. For q<=rho-2, f>=1 forces
a nonzero leading coefficient. If f=0, exactly the even powers of B
in the stated truncated range vanish. This proves the entire Segre base,
not merely its coordinate points.

### Covariance and actual realizability

Changing the two reserved tail bases is an invertible change within each
reserved long-coordinate space, fixing both head coordinates and the
star mark. The homogeneous strip variables undergo inverse coordinate
changes, preserving rank. For fixed reserved-reserved core covectors,
the forcing changes bilinearly to the displayed response of the chosen
tail polynomials. The mixed correction terms vanish because those
covectors annihilate the star mark, not because they were dropped.
Thus the group action used in Lemma 2.2 is realized by actual factors.

**Scope:** these checks validate the specified baseline lemmas and their
covariance interface. They do not independently reprove every frozen
incidence estimate or certify all archived geometric conclusions.

## 2. Structural setup for the new paired-nu3 incidence calculation

Let K=C(t), let L>=8, and set

\[
\mathcal V=P_1\oplus P_1\oplus\langle1,t^2\rangle
\oplus\langle1,t^2\rangle\subset K^4,
\qquad w=(1,t^L,-t^3,-t^2).
\]

Here P_1=span_C(1,t), and dim_C V=8. For a C-linear subspace
S of V, put k=dim_C S and let R=span_K S have dimension q.
These are exactly the polynomial relation rows for the paired receiver:
the p columns have powers 0,1 and the q columns powers 0,2.

The evaluation map at two scalar values with distinct values and distinct
squares is an isomorphism V->C^4 direct_sum C^4. Restricting to S,
and taking two generic values where its evaluation rank is q, gives
k<=2q. Hence q>=ceil(k/2).

## 3. High-degree separation when w lies in the rational row span

If q<=3 and w lies in R, every augmented (q+1)-minor vanishes identically.
For minors involving the second column, expand along w. Each has the form

\[
t^L A(t)+B(t)=0.
\]

For q=3, deg A<=5 and deg B<=7: the three terms in B use w entries of
degrees 0,3,2 and the remaining column-degree bounds (1,1,2,2).
For q<=2, the corresponding upper bound on deg B is at most 6.
Since L>=8, the low and high degree sectors cannot cancel. Thus A=B=0.
Minors omitting the second column already give the same conclusion
for the low part. Therefore both

\[
e_2=(0,1,0,0),\qquad w_0=(1,0,-t^3,-t^2)
\]

belong to R. The index on e_2 is one-based in this display.

If q=1 this is impossible because e_2 and w_0 are independent. If q=2,
R must equal their K-span. For every f in S its first, third and fourth
coordinates then equal lambda(t)(1,-t^3,-t^2). But lambda=f_1 is a
polynomial of degree at most one, and the third coordinate has degree
at most two. Therefore lambda=0. All rows would be supported only in
the second coordinate, contradicting q=2. We have proved:

**Lemma A.** For q<=2, w does not lie in R.

## 4. The six-dimensional, rank-three exception is impossible

Suppose q=3 and k>=6. Choose a nonzero rational normal vector
z=(z_1,z_2,z_3,z_4) spanning R-perp. The map

\[
\phi_z:\mathcal V\to K,\quad f\mapsto f\cdot z
\]

has S in its kernel, so its C-linear image

\[
F=\langle z_1,tz_1,z_2,tz_2,z_3,t^2z_3,z_4,t^2z_4\rangle_C
\]

has dimension at most two.

If either of the first two z coordinates is nonzero, call it x. Then
F=x span(1,t). A last-block coordinate y would have to satisfy both
y/x in span(1,t) and t^2 y/x in that same span, forcing y=0. The other
first-block coordinate is a constant multiple of x, since both its
ratio and t times that ratio lie in span(1,t). Thus
z=x(c_1,c_2,0,0) with constants c_1,c_2 not both zero. Its dot product
with w is x(c_1+c_2 t^L), which is nonzero for L>=1.

If both first-block coordinates vanish, choose nonzero last-block
coordinate x. Then F=x span(1,t^2), and the other last-block coordinate
is a constant multiple of x by the same degree argument. Therefore
z=x(0,0,c_3,c_4), and z dot w=-x t^2(c_3 t+c_4) is again nonzero.

**Lemma B.** For q=3 and k>=6, w does not lie in R. This lemma needs
only L>=1 and does not rely on high-degree separation.

## 5. The five-dimensional, rank-three exception is unique

Suppose q=3, k=5, and w lies in R. Section 3 yields

\[
z_2=0,\qquad z_1=t^3z_3+t^2z_4.
\]

The C-span F now has dimension at most three. If z_3 is nonzero, divide
all coordinates by z_3 and put u=z_4/z_3. The normalized span contains

\[
1,t^2,u,t^2u,t^3+t^2u,t^4+t^3u.
\]

It therefore contains the independent polynomials 1,t^2,t^3. As its
dimension is at most three, u and t^2u lie in their span. Writing
u=A+B t^2+C t^3 and comparing degrees in t^2u forces B=C=0. But then
t^4+t^3u is outside that three-dimensional span, a contradiction.

Consequently z_3=0, z_4 is nonzero, and z is proportional over K to
(t^2,0,0,1). Its kernel in V is the five-dimensional space

\[
S_* =\{(c,f_2,f_3,-ct^2):
c\in C,\ f_2\in P_1,\ f_3\in\langle1,t^2\rangle\}.
\]

Since S has the same dimension, S=S_*. This space does have rational
rank three and does contain w in its rational span, so the exception
must not simply be discarded.

**Lemma C.** The exceptional set for q=3,k=5 is the single point S_*
in Gr(5,V), hence has parameter dimension zero.

## 6. Four-dimensional rank-three exceptions have parameter dimension at most four

Let q=3,k=4 and w in R. Again write the rational normal as

\[
z=(t^3p+t^2q_0,0,p,q_0).
\]

If p=0, its kernel in V is S_*. All possible S are in Gr(4,S_*),
which has dimension four.

If p is nonzero, normalize p=1 and put u=q_0/p. The C-span of

\[
1,t^2,t^3,u,t^2u,t^4+t^3u
\tag{1}
\]

has dimension at most four. If u lies in span(1,t^2,t^3), direct
comparison of the highest terms in the last two entries of (1) forces
u to be constant. This is a one-parameter family.

Otherwise 1,t^2,t^3,u are a basis of (1). Write

\[
\begin{aligned}
t^2u&=A+B t^2+C t^3+\lambda u,\\
t^4+t^3u&=D+E t^2+F_0 t^3+\mu u.
\end{aligned}
\]

Eliminating u and comparing coefficients gives

\[
C=-1,\quad F_0=B,\quad E=-\lambda,\quad
A=-\mu-\lambda B,\quad D=-\mu B-\lambda^2,
\quad\mu^2=\lambda^3.
\]

Over C write lambda=tau^2 and mu=tau^3 (including tau=0). Substitution
and cancellation then give

\[
u=-t+B-\frac{\tau^2}{t-\tau}.
\tag{2}
\]

This is a two-parameter family. For p nonzero, the span (1) has dimension
at least four: the dimension-three case was excluded in Section 5.
Thus its dimension is exactly four, the kernel of phi_z in V has
dimension four, and S is that kernel. These rational two-parameter
families have algebraic images of dimension at most two; their limiting
subspaces do not enlarge that bound. The p=0 family has dimension four.

**Lemma D.** The locus of q=3,k=4 subspaces whose rational row span
contains w has dimension at most four. This improves the crude ambient
Grassmannian dimension 16. It does not by itself finish the actual
receiver incidence inequalities.

## 7. Uniformly bounded exceptional nodes for nonzero augmented minors

For pure nodes satisfying

\[
Q_a(t)=t^{2L-1}+t-1=0,
\]

one has t^(2L)=t-t^2. If a nonzero polynomial
M(t)=t^L A(t)+B(t) vanishes at one such node, then

\[
H(t)=B(t)^2-t(1-t)A(t)^2
\]

also vanishes there. H is a nonzero polynomial whenever (A,B) is not
(0,0): otherwise the rational square (B/A)^2 would equal t(1-t),
which has odd valuation at t=0 and is not a square in C(t). If one
of A,B vanishes, nonvanishing is immediate. Therefore the number of
distinct exceptional nodes is at most

\[
\max(2\deg B,\ 2\deg A+2).
\]

For the four-column minors above this is at most fourteen. This node
count is independent of a, even though L grows with a. It is valid only
after an actual nonzero minor is chosen; the structurally vanishing
strata in Sections 5--6 require their separate incidence treatment.

## 8. Remaining interface obligations

These structural results concern subspaces of the actual eight-dimensional
polynomial relation space. To turn them into a universal detector, the
ongoing proof still has to bound every rank stratum of the full original
equations, include the actual radial input and both core-tail corrections,
account for all affine RHS parameters in the shared first reserve, and
show strict incidence inequalities at the promised cap. The unique S_*
stratum is genuine and must be counted with its special compatibility
constraints, not replaced by a fictitious augmented-rank-four assertion.
No finite-field sample is used as proof of these uniform structural lemmas.

## 9. Review of the completed uniform-cap manuscript

The entire file `nu3/FULL_PAIRED_NU3_CAP.md` was independently read at
SHA-256 `e090378d230b793aef3e983603d3733892f739a93f1bd4acaa44c4da2218c990`.
**Verdict:** the uniform proof is valid subject to its explicitly cited
previous actual-model, fixed-point, and openness lemmas. No additional
unproved general-position premise was found. This is independent paper
review, not machine verification of the geometry.

The decisive checks were as follows.

1. The eight actual columns include both stripe corrections, and the
   special coefficients enter the relation equations only on their right
   sides. The reserved actual radial response is D^3 times the previously
   studied response; multiplication by this invertible diagonal matrix
   preserves the deletion and injectivity assertions.
2. For four-slice padding, the proof chooses a nonzero evaluation minor
   of 1,t^2,t^3,t^4 among all sparse nodes. It does not incorrectly apply
   a positive-node theorem to an arbitrary four complex roots.
3. The first-covector and reserved-tail parameter space is irreducible.
   The deletion/injectivity witness and the independent transversality
   witness need not coincide; their nonempty opens intersect. In
   particular the proof does not freeze C0=t before invoking the generic
   reserved-basis lemma.
4. The sum of rank drops of the relation matrix is bounded by a minor's
   degree, using vanishing multiplicity. The additional radial rank drop
   is at most one at each exceptional node; the nonzero norm polynomial
   bounds their number uniformly. This gives 3d_q+6 without treating a
   single exceptional node as automatically full rank.
5. In radial-contained strata, the injective actual reserved-source map
   makes projection to strip variables and special coefficients injective.
   This justifies removing the gamma-dimensional reserved-source freedom
   from the estimate. It is an exact statement on every main node,
   including exceptional nodes.
6. All seven affine incidence bounds were checked independently. Their
   margins after multiplication by eight are exactly

   | k0 | Lower bound for eight times the margin |
   |---:|---|
   | 1 | 9a-9gamma-5epsilon-180 |
   | 2 | 2(5a-9gamma-epsilon-124) |
   | 3 | 19a-27gamma-7epsilon-348 |
   | 4 | 4(5a-9gamma-epsilon-96) |
   | 5 | 21a-37gamma-epsilon-316 |
   | 6 | 6(5a-9gamma-epsilon-72) |
   | 7 | 31a-55gamma-3epsilon-316 |

   They are nonnegative for a>=257, epsilon<=4 and
   5a-9gamma>=128. The second can attain zero under the relaxed bounds;
   projectivizing the nonzero candidate gives the strict dimension
   inequality needed for the bad incidence. The auxiliary relation RHS
   coefficients scale with the candidate, so they do not obstruct this
   projectivization.
7. The rank-zero stratum is removed by U-intersection-DU,
   U-intersection-D^2U, and the stripe condition b outside U+D^2U.
   It is not left to a negative-dimensional generic estimate.
8. Small projections use the safe no-overflow monomial formula only for
   j<=s-3. Their 5/7/9 block representation has exactly n slices and u
   independent paired rows, and no extra perfect blocks. Hence it has
   the same mixed-tuple orbit as the high-projection construction,
   including the specified single optional four-slice block. The fixed
   plane witnesses can therefore be transported to one tuple before the
   Borel argument.

The low-surplus inherited theorem and the new high-surplus theorem may
use different fixed tuples. Each supplies its own nonempty unrestricted
core open, which is sufficient when selecting the current critical
remainder. The manuscript states this distinction.

## 10. Review of exact critical counts and the both-parity conclusion

The entire final `EXACT_BOTH_PARITY_TAIL.md` was independently read,
including the corrected low/high-tuple wording and preservation of the
older coverage, at SHA-256
`df5a4762fc637bb3a82401179a9c3585ff8fb2f5551aa3ba24c30f152a9bd83f`.
The deductions below use the geometric input just reviewed; the final
header correctly records completed independent paper review.

Checked algebraically for arbitrary admissible integers:

\[
\gamma(a+2m-2)=a(a-2)^2+4\sigma,
\qquad q\gamma-Z_3(\gamma)=\sigma,
\qquad 0\le\sigma<a+2m-2.
\]

These show that the remainder is the least allowed residue at least
C/(a+2m-2), and establish the equivalence between M3 and parity rounding
of Theta. They cover every critical ceiling carry without deleting excess
points. The expected-core inequalities, positivity of q, and m>=a also
follow from the stated bounds.

The polynomial division in the explicit uniform estimate has zero
symbolic residual. At a=257 its positive remainder term is already below
125 and decreases thereafter. Together with the parity-rounding error
less than two, this proves the displayed constant 982. The prior nu1
explicit upper bound is strictly smaller than this nu3 sufficient bound.

The two parity classes are complementary, so the maximum of their exact
thresholds gives the all-width tail with leading coefficient 9/10.
Taking its union with the previous both-parity tail gives the minimum of
the two sufficient thresholds, while retaining all prior individual-parity
bands. The example at a=257 was independently recomputed from the prior
`MAXIMAL_SURPLUS_TAIL_COROLLARY.md`: its old G3=125, G*=127, k=96,
Z=4161632 give M_old=65666; the new M3=66719 is larger there. Thus the
new asymptotic coefficient is not misrepresented as pointwise improvement
at every finite first dimension.
Finally one N-square minor of the original tangent matrix has total
degree at most 2N, hence degree at most 2N in every coordinate. The
successive root-bound argument places the original factor arrays in
Fin(2N+1) at exactly the critical point count. The arrays are fixed before
forall target tensor; all three tangent arms remain present. No auxiliary
determinant product is used to assert the final coordinate bound.

**Remaining scope:** widths below the resulting threshold for unbounded
odd a remain open in the assigned parent. The cap and tail proof above
have not been formalized geometrically in Lean. The separate Lean
verification of a sparse-polynomial obstruction must not be described
as a kernel proof of the whole cap or tail theorem.
