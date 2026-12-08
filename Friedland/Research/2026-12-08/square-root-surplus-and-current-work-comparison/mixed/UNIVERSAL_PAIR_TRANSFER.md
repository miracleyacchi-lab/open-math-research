# Universal actual-pair detection with a jumping local conormal

2026-12-08 JST. Paper mathematics, with an exact linear-algebra verifier.
This continues the actual shared-factor mixed-arm route. It does not prove
general mixed-arm injectivity or add an original Friedland case. No claim
of historical novelty is made.

The frozen dependencies are
`next_round/mixed/ACTUAL_MIXED_RELATIVE_POSITION.md`, especially its
Proposition 2, and `next_round/root/OPENNESS_TRANSFER.md`. All maps below
use the same actual long-factor pairs and the original conormal equations.
No independently generic receiver plane is introduced.

## 1. A universal pair criterion, including excess source dimensions

Let W and Q be finite-dimensional complex vector spaces, let d >= 1, and
let P0,P1: W -> Q. Define P(lambda) = P0 + lambda P1 and

\[
\begin{aligned}
T_d:W^{\oplus d}&\longrightarrow Q^{\oplus(d+1)},\\
(v_0,\ldots,v_{d-1})&\longmapsto
(P_0v_0,\ P_0v_1+P_1v_0,\ldots,
 P_0v_{d-1}+P_1v_{d-2},\ P_1v_{d-1}).
\end{aligned}
\tag{1}
\]

**Theorem 1.** The following are equivalent, without assuming dim W = d.

1. For every subspace S of W of dimension at most d, there is a lambda
   in C for which P(lambda)|S is injective.
2. There is no nonzero vector polynomial v(lambda) in W[lambda] of
   degree at most d-1 satisfying P(lambda)v(lambda) = 0.
3. T_d is injective.

If dim W >= d, it is enough in condition 1 to test d-planes.
Allowing all homogeneous first components x0 e0 + x1 e1 gives the same
condition: a nonzero full minor is nonzero on an open subset of the
projective line and therefore also somewhere on the affine chart x0=1.

**Proof.** Conditions 2 and 3 are equivalent by taking coefficients of
P(lambda)v(lambda). If v is a nonzero polynomial as in condition 2, its
coefficient span S has dimension at most d. The restriction P(lambda)|S
has a nonzero kernel over C(lambda). Every maximal minor of this
restriction is consequently the zero polynomial; it is never injective
at any lambda. This includes the finitely many lambda at which the chosen
polynomial vector itself might vanish. Thus condition 1 implies 2.

Conversely, suppose condition 1 fails on a subspace S of dimension s <= d.
The restricted pencil has normal rank rho < s. If rho = 0, any nonzero
constant vector in S gives a polynomial kernel. Otherwise choose rho
independent columns and rho rows with a nonzero determinant, and add a
further column. The signed rho-minors give a nonzero polynomial relation.
It holds on all rows because the normal rank is rho. Every coefficient has
degree at most rho <= s-1 <= d-1. This contradicts condition 2. Finally,
any subspace of dimension less than d extends to a d-plane when
dim W >= d. QED.

The coefficient-span step is essential. Merely knowing that P(lambda)
has rank at least d does not imply this universal assertion.

### A sharp size filter

Put n = dim W and q = dim Q. Theorem 1 requires

\[
dn\le(d+1)q.
\tag{2}
\]

In an application with q = d+s, s >= 0, write n = d+e. Then

\[
e\le s+1+\left\lfloor\frac{s}{d}\right\rfloor.
\tag{3}
\]

In particular, with no receiver slack (q=d), the special pair kernel can
have at most **one** dimension in excess of the desired generic dimension.
This rules out candidate specializations before calculating a determinant.
It is a necessary filter, not a sufficient condition.

The bound is attainable for abstract pencils. Let W=C^(d+1), Q=C^d, and

\[
P(\lambda)(v_0,\ldots,v_d)
=(v_1-\lambda v_0,\ldots,v_d-\lambda v_{d-1}).
\tag{4}
\]

Every polynomial kernel vector is f(lambda)(1,lambda,...,lambda^d).
A nonzero one has degree at least d. Hence T_d is injective, while the
full pencil W -> Q can never be injective. For every proper subspace S
of dimension at most d some lambda detects S. This example shows that the
universal property can survive an actual drop of source dimension; it is
not equivalent to injecting the entire special source. **No assertion is
made that (4) has been realized by the original shared-factor constraints.**

## 2. Raw actual matrices: openness without choosing a basis of the kernel

Let mu vary in an irreducible actual-factor parameter space. Work on an
affine chart on which the long-arm target is a fixed vector space H.
Let E be a fixed pair-group ambient conormal space and

\[
C_\mu:E\longrightarrow F,\qquad W_\mu=\ker C_\mu.
\]

C_mu contains all original first-only and own-full-point equations. Its
rank is allowed to jump. Let

\[
M_{0,\mu},M_{1,\mu}:E\longrightarrow H
\]

be regular extensions of the actual mixed contraction maps for a fixed
basis of the two-dimensional first-factor group. Only their restriction
to W_mu is needed. Such extensions exist on a long-factor chart: project
the two ambient contraction covectors to the fixed chart representatives
of the annihilators of y_* and z_*. On W_mu the omitted radial values are
zero by the first-only equations, so this is the original intrinsic map.

Suppose the actual maps from the other groups, with their mixed first
components fixed as part of mu, have a regular matrix

\[
R_\mu:V\longrightarrow H,
\]

where V is fixed. To obtain this formulation from their own conormals,
choose a nonzero maximal minor for each other group's constraint matrix
on a constant-rank open and use its regular kernel basis. This assumption
does **not** keep the pair kernel dimension constant.

Define a fixed-size regular matrix

\[
\begin{aligned}
\mathcal J_{d,\mu}: E^{\oplus d}\oplus V^{\oplus(d+1)}
&\longrightarrow F^{\oplus d}\oplus H^{\oplus(d+1)},\\
(\mathbf v,\mathbf u)&\longmapsto
\bigl((C_\mu v_i)_{i=0}^{d-1},\
 M_{0,\mu}v_0-R_\mu u_0,\
 M_{0,\mu}v_1+M_{1,\mu}v_0-R_\mu u_1,\ldots,\
 M_{0,\mu}v_{d-1}+M_{1,\mu}v_{d-2}-R_\mu u_{d-1},\
 M_{1,\mu}v_{d-1}-R_\mu u_d\bigr).
\end{aligned}
\tag{5}
\]

All occurrences of C, M0, M1 and R use the same entries of the original
matrices. No occurrence is assigned independent coefficients.

**Theorem 2.** At a fixed mu, injectivity of (5) is equivalent to both:

* R_mu is injective;
* every subspace S of W_mu of dimension at most d is detected, modulo
  im R_mu, by some actual pair component e0+lambda e1.

Consequently this universal joint-detection property is Zariski open,
even when dim W_mu drops under unrestricted actual-factor deformation.

**Proof.** If R_mu has a nonzero kernel, set all v_i=0 and put a nonzero
kernel vector in a single u_i; this gives a nonzero kernel of (5).
When R_mu is injective, first impose C_mu v_i=0 and project the remaining
equations to Q_mu=H/im R_mu. The kernel of (5) is naturally isomorphic to
the kernel of the coefficient map (1) for

\[
P_i=\pi_{\operatorname{im}R_\mu} M_{i,\mu}|_{W_\mu}.
\]

Each lift u_i is unique. Theorem 1 now proves the asserted equivalence.
Full column rank of the fixed regular matrix (5) is an open condition.
Thus no arbitrary choice of quotient coordinates, and no constant-rank
assumption for C_mu, is required. QED.

This is a concrete pair-pencil counterpart of the projective-incidence
properness argument in `OPENNESS_TRANSFER.md`. That argument also proves
openness by parameterizing all S inside ker C_mu. Here (5) packages the
same universal property into one rank test. The changing quotient Q_mu
is handled by the actual R_mu columns, rather than being frozen as an
unrelated generic plane.

### Consequence for a shared-factor witness

Assume all of the following are verified on the **same actual parameter
space**.

1. At one actual tuple mu0, the other groups have their desired generic
   local dimensions, their actual joint map R_mu0 is injective, and
   J_(d,mu0) is injective.
2. There is a nonempty open on which dim W_mu <= d. For the floor
   allocations this is supplied by the exact local pair formula.
3. The constant-rank charts for the other groups contain mu0, and the
   parameter space and chart under consideration are irreducible.

Then the J-injectivity open intersects the local expected-rank open.
At a point of this intersection, Theorem 1 detects the entire pair kernel
with one actual pair component, and the original joint map is injective.
The resulting nonzero maximal minor is a rational function of the same
actual factors; clearing the chart denominators gives a nonzero original
determinant polynomial. This is a sufficient theorem for a general
construction, **not** a proof that its first hypothesis holds for all the
remaining Friedland formats.

The other local dimensions in hypothesis 1 must not be silently allowed
to jump: a fixed regular kernel basis for R was used. One can instead
impose their original constraints on each u_i in (5), using fixed ambient
spaces, but then the criterion injects their entire special kernel. In a
tight mixed count this precludes an excess dimension in those other
kernels. To permit simultaneous excesses in several groups one needs the
multi-Grassmannian universal property below, or another genuine argument.

## 3. The appropriate simultaneous property and a coordinate obstruction

For each group G let W_G(mu) be the original local conormal. Fix desired
dimensions d_G >= 0. A sufficient universal property at a special tuple is:

> For every tuple of subspaces V_G contained in W_G(mu), with
> dim V_G <= d_G, some tuple of actual mixed first components makes the
> original joint mixed map injective on their direct sum.

The choices of mixed components may depend on the whole tuple of subspaces.
This property is open under arbitrary common-factor deformation. Indeed,
for each dimension tuple use the closed incidence variety

\[
\{(\mu,(V_G)_G):C_{G,\mu}V_G=0\text{ for every }G\}
\subset M\times\prod_G\operatorname{Gr}(s_G,E_G).
\]

Its projection is projective. The noninjective locus for every actual
mixed-component choice is closed (equivalently take a finite good-open
subcover of the special projective fiber). Properness then gives an open
neighborhood avoiding it. Intersect the finitely many dimension tuples
0<=s_G<=d_G. This is exactly the proof of the frozen openness theorem on a
product of Grassmannians. It includes zero-dimensional and empty fibers.

The following gives a sharp obstruction to proving that property at the
most straightforward coordinate specialization.

**Theorem 3 (coordinate-product classification, one mixed mark).** Suppose
all common long-factor pairs, including the mixed pair, are coordinate
products. Own first factors are arbitrary. Write the mixed pair as
(e_p,f_q). Then the local conormals have a direct cell decomposition

\[
W_G=\bigoplus_{r,s} U_{G,r,s}\otimes e_r^*\otimes f_s^*,
\qquad U_{G,r,s}\subset A_G^*.
\tag{6}
\]

The mixed cell (p,q) is zero. The remaining mixed target has one coordinate
line for each cell in

\[
\mathcal S=\{(r,q):r\ne p\}\ \cup\ \{(p,s):s\ne q\}.
\]

Assume dim W_G >= d_G for every active group d_G>0. The simultaneous
universal property is equivalent to all three conditions:

1. Every active group has U_(G,r,s)=0 outside S.
2. At every star cell, at most one active group has nonzero U_(G,r,s).
3. If d_G>=2, then dim U_(G,r,s)<=1 for every star cell.

**Proof.** Because every own long vector is coordinate, each original
long-arm equation constrains only the first-factor covector in its cell.
Each first-only equation sets its entire marked cell to zero. Hence (6)
holds, with no hidden relation between distinct cells. At a star cell
the mixed map evaluates alpha in U_(G,r,s) at x_G, giving a scalar times
that cell's single target coordinate; every off-star cell maps to zero
for all x_G.

An off-star nonzero vector is never detected, proving necessity of 1.
If two active groups occupy a star cell, choose a nonzero vector from
each coefficient space. Their two-dimensional direct sum always maps to
one line. Extend their one-dimensional source spaces to the specified
d_G-planes if necessary; injectivity remains impossible. This proves 2.
If one group with d_G>=2 has a coefficient space of dimension at least
two, choose a two-plane in that cell and extend it if necessary. The
same one-line obstruction proves 3.

For sufficiency, each group with d_G>=2 has at most one source line per
nonzero cell. Choose x_G outside the finitely many annihilator
hyperplanes of these lines. Its mixed map is then injective on the
**entire** W_G. For d_G=1, a chosen nonzero source vector has some nonzero
cell coefficient alpha; choose x_G with alpha(x_G) nonzero, so its line
is detected. Different active groups have disjoint target-coordinate
supports by 2, so their images are independent. The choices for the
different first-factor groups are independent actual components of the
same mixed first vector. QED.

**Corollary.** If every active d_G>=2, coordinate universal detection is
equivalent to existence of an actual mixed map injective on

\[
\bigoplus_{G:\,d_G>0} W_G(\mu_0),
\]

the entire special direct sum of the **active** local kernels. It therefore
cannot exploit a drop of active local kernel dimensions under deformation
to avoid constructing that active-sum special witness. The universal
property says nothing about a group with d_G=0: its special kernel may be
nonzero. To infer injectivity on the special sum of **all** local kernels,
one must additionally prove W_G(mu0)=0 for every inactive group. Generic
vanishing of those kernels is not sufficient for that special-point claim.

This is a limitation of this coordinate universal-detection approach,
not an obstruction to generic mixed-arm rank. It does not apply to a
nongeneric long-factor tuple with genuine noncoordinate relations, or to
a transfer using only a proper subvariety of attainable kernel limits.
It also does not prevent a useful transfer in which inactive kernels vanish
after deformation: the corollary leaves those special kernels unrestricted.

### Negative control: an inactive kernel can jump

Take B=C=C^4, one active pair group with d_active=2, and one inactive
singleton group with d_inactive=0. Use six actual marked pairs: the mixed
pair (e0,f0), active own pairs (e1,f1),(e2,f2),(e3,f3), and two inactive
own pairs both equal to (e1,f1). The active own first vectors are
(1,0),(0,1),(1,1); both singleton first vectors are 1.

The active special kernel has precisely the six star cells, each with a
one-dimensional coefficient space. At mixed component (1,2) every such
line evaluates nontrivially. Thus the entire active kernel is injected,
and in particular the universal condition for all its at-most-two-planes
holds. The inactive special kernel has dimension six: its row 1 and
column 1 vanish, and the remaining diagonal cells (0,0),(2,2),(3,3) vanish,
leaving six off-diagonal cells. The special combined source has dimension
12 and the mixed target dimension is 6, so it cannot be injected.

The inactive desired dimension zero is its actual generic dimension,
not just an arbitrary label. The singleton generic formula is
[(4-2)^2-(6-2)]_+=0. The active pair generic formula is
[2*4^2-3*(4+4)-2*(6-3)]_+=2. Thus both desired dimensions are compatible
with the common generic parameter space, while the inactive kernel jumps
at this coordinate tuple. The verifier reconstructs both special kernels
from the original shared-factor equations and checks these dimensions.

## 4. Immediate implications for the pair/quadruple allocations

In a square format put H0=m^2-r and L=2m-2. The already proved local
formulas give, on their exact-rank opens,

\[
\delta_2=[2H_0-Lt_2]_+,
\qquad \delta_4=[4H_0-Lt_4]_+.
\]

Both positive dimensions are even, and hence at least two. Therefore
Theorem 3's corollary applies to every pair/quadruple-only active residual
configuration with one mixed mark. In the frozen 4+3+2 stress family the
triple's desired generic residual is zero, so the corollary applies to
the **active pair/quadruple sum**. To conclude that the whole special
kernel is injected, the triple kernel must also be proved zero at that
same special tuple. The generic value zero alone does not prove this.
If a triple has a one-dimensional desired residual, that active group
must be treated separately; the at-least-two corollary is not asserted
for it.

For the recorded stress family a=9, even m>=70, the frozen values are

\[
\delta_4=46,\quad d=\delta_2=m+22,\quad
q=L-46=2m-48,
\]

so s=q-d=m-70 and floor(q/d)=1. The pair transfer can only use a special
pair kernel of dimension at most

\[
d+(s+1)=2m-47.
\]

At m=70 its excess is at most one. These are filters for the proposed
construction, not new ranks; the a=9 family already had prior all-width
results. For an arbitrary one-mark allocation, use the actual total
dimension of the other injective group maps in q=L-dim(im R), not the
ambient dimension of a hypothetical generic receiver plane.

## 5. What remains mathematically open

The positive advance here is the exact universal pair criterion and its
fixed-size actual-matrix deformation transfer. It permits a jumping pair
conormal and identifies how much jump a potential construction can afford.
The coordinate classification explains why the easiest specialization
cannot provide that improvement without already injecting the special
**active** pair/quadruple kernel sum. It does not impose or imply special
vanishing of inactive groups, and a transfer can still exploit their
vanishing on the generic open.

The missing general step is an actual common-factor construction for which
(5) has full column rank on the permitted dimension budget, while the
other local conormals and their joint map meet the stated hypotheses.
Equivalently, one must establish the required nonzero actual determinant,
or use a less restrictive attainable-limit incidence argument. An abstract
pencil satisfying (4), generic independent matrix entries, individual
group injectivity, or a finite list of matrix samples does not supply that
step. No general original case coverage is claimed.

## Pinned dependencies

* `next_round/mixed/ACTUAL_MIXED_RELATIVE_POSITION.md`: actual maps,
  exterior-coefficient criterion, bounded polynomial-kernel certificate,
  and the already recorded stress-family dimensions.
* `next_round/root/OPENNESS_TRANSFER.md`, SHA256
  `3cd5d352547d86fdd30fbabe4875781961968d31e664e491288cb84d0cbbcb24`:
  properness transfer including jumping kernels. Its projective/proper
  inputs are Stacks Project tags 01WC and 01W0.
* `continuation/boundary/sources/EXACT_PAIR_RECTANGULAR.md`: exact actual
  pair conormal formula, including dependent outside evaluations.
* `next_round/mixed/sources/QUADRUPLE_SATELLITE_PROOF.md`, pinned source
  Git blob `25a939eca6d6d8f61020276bed7ea2bb128b4ba1`: exact quadruple
  local formula, promotion ranges, and original floor allocations.

The proof uses no assertion that a prior proposal or a formal proof
assistant submission has been accepted. The general assigned parent
remains open.
