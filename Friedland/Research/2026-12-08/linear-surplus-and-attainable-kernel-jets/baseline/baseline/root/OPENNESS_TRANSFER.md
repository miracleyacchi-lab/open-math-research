# Universal actual-head detection is open under unrestricted core deformation

2026-12-08 JST. This is a new argument in the current research continuation.
It uses the existing actual-head detector theorems as hypotheses. It does
not assert that a finite collection of matrix samples proves those hypotheses.
All varieties and vector spaces are over the complex numbers. Pairings are
algebraic bilinear pairings, without complex conjugation.

## 1. The fixed ambient formulation

Let `M` be an irreducible variety of actual mixed core factors. No fixed
support restriction is imposed on this variety. Let `E,W,R` be fixed finite
dimensional vector spaces, with `dim W=D` and `dim R=D+gamma`, where gamma
is a positive integer. Let

\[
C_\mu:E\longrightarrow F,\qquad K_\mu=\ker C_\mu
\]

be a matrix with regular entries in the mixed tuple mu. The dimension of
`K_mu` is allowed to jump. For each fixed actual pure head p, use actual
matrices

\[
H_{\mu,p}:W\longrightarrow R,\qquad
B_{\mu,p}:E\longrightarrow R.
\tag{1}
\]

Their entries are regular on a neighborhood of every point under discussion.
It suffices to have such matrices on a fixed nonzero radial-minor chart for
that p. A block is admissible when H is injective. On that open the intrinsic
residual map is

\[
S_{\mu,p}:K_\mu\longrightarrow R/\operatorname{im}H_{\mu,p},
\qquad v\longmapsto B_{\mu,p}v\bmod\operatorname{im}H_{\mu,p}.
\tag{2}
\]

In particular the number D is a fixed number of strip columns, not merely
the rank observed at a special tuple. Thus injection on a d-plane V is
exactly

\[
\operatorname{rank}H_{\mu,p}=D,
\qquad \operatorname{rank}[H_{\mu,p},B_{\mu,p}|_V]=D+d.
\tag{3}
\]

No arbitrary Grassmannian-valued residual map is substituted for (1).

## 2. Openness theorem, including dimension jumps

**Theorem.** Suppose that at one actual tuple mu0, for every subspace
`V subset K_mu0` of dimension at most gamma, some admissible actual head p
has `S_mu0,p` injective on V. Then the same statement holds for every mu in
a nonempty Zariski open subset of M containing mu0. Consequently any other
nonempty open in M, including an expected-core-rank open, intersects this
universal-detection open.

It is enough initially to assume that `dim K_mu0>=gamma` and every
gamma-plane is detected: any smaller plane extends to a gamma-plane in
`K_mu0` and is detected by the same head.

**Proof.** For each integer `0<=d<=gamma`, form the incidence variety

\[
\mathcal G_d=
\{(\mu,V)\in M\times\operatorname{Gr}(d,E):C_\mu V=0\}.
\tag{4}
\]

This is closed: on the Grassmannian the condition is the zero locus of
the bundle map from the tautological subbundle induced by C. Its projection
`pi_d:G_d -> M` is projective, hence proper and closed. This construction
requires neither constant rank of C nor a vector bundle with fibers K_mu.
For d=0 the Grassmannian is a point, G_0=M, and the good condition is
simply admissibility of a head. This includes the case K_mu0=0 without
an implicit assumption that some positive-dimensional fiber is nonempty.

For every fixed actual head p, (3) defines an open subset of G_d wherever
its chart is defined. At mu0 these opens cover the projective fiber
`Gr(d,K_mu0)`. A finite subcover supplies heads `p_1,...,p_L`. Intersect
their finitely many admissibility and chart neighborhoods in M, all of
which contain mu0. On the resulting neighborhood U, let B_d be the
complement in `G_d|_U` of the union of these good rank opens. It is closed.
Since the restriction of pi_d remains proper, `pi_d(B_d)` is closed in U.
It does not contain mu0. Its complement is therefore an open neighborhood
of mu0 on which every d-plane in the actual core kernel has one of these
fixed actual-head witnesses. If the fiber is empty the assertion is simply
vacuous, and the same argument still applies. Intersect the resulting
neighborhoods for the finitely many d. This proves the theorem. Irreducibility
of M gives the final intersection assertion. QED.

The only external geometric input in this proof is that a projective
morphism is proper and a proper morphism is universally closed. References:
The Stacks Project, tags [01WC](https://stacks.math.columbia.edu/tag/01WC)
and [01W0](https://stacks.math.columbia.edu/tag/01W0).

### What is and is not transferred

The property transferred is `for every residual subspace, some actual head
detects it`. The head may depend on the subspace. No claim is made that one
head detects every gamma-plane, which would usually be impossible. A finite
set of heads covers the relevant Grassmannian; successive different heads
may be chosen when stacking blocks. The proof does not assert that the
special support subspaces, the simplified monomial formulas, or the
dimension of the special core kernel persist under deformation.

If only rho independent residual rows have been proved, the theorem transfers
only rho-row detection. It does not upgrade rho to gamma when rho<gamma.

## 3. Why the width-two model satisfies the formulation

Let `A,B,C` have dimensions a,h,h and

\[
M=( (A\setminus\{0\})\times(B\setminus\{0\})
       \times(C\setminus\{0\}) )^k,
\qquad E=A^*\otimes B^*\otimes C^*.
\tag{5}
\]

The full three-arm core tangent at a mixed point `(x_l,y_l,z_l)` is

\[
A\otimes y_l\otimes z_l+
x_l\otimes B\otimes z_l+
x_l\otimes y_l\otimes C.
\]

Its annihilation equations, for all k points, define the polynomial matrix
C_mu. Thus K_mu is the entire actual core conormal.

Fix one pure width-two head containing a pure first-factor basis, head
parameters, and core tails. In that basis the literal one-slice conormal
representation and radial equations are (5)-(6) of the pinned
`EXTENDED_CORE_BORDER_AND_SCHUR.md`. Before radial elimination there are
`D0=a(2h+1)` strip/corner unknowns, `a(a-1)` radial equations, and `4k`
mixed-head equations. Set

\[
\nu=2h-a+2,\qquad \gamma=4k-a\nu.
\]

The raw homogeneous map has D0 columns and

\[
a(a-1)+4k=D_0+\gamma
\]

rows. The core-forcing columns are obtained from the same literal equations,
including both mixed core-tail correction terms. They are linear in the
core form and polynomial in mu once the fixed pure basis is chosen. This
raw matrix is already a valid instance of (1).

Alternatively freeze a nonzero full-row-rank radial minor of this fixed head.
Radial elimination leaves `a nu` free strip columns and `4k` rows. The radial
coefficients depend only on the frozen pure head, not on mu. Therefore this
chart and the fixed number `D=a nu` remain valid under unrestricted mixed
deformation. Both descriptions give exactly the same quotient rank condition.
They do not omit core-tail correction terms outside the special support.

The prior Borel theorem applies to the full K_mu0 at a fixed restricted
tuple, not just to its fully unused tensor sector. The unused sector enters
only to classify a hypothetical fixed point in the projective bad locus.
Once every lower-ideal plane has an actual detector at the same tuple, that
bad locus is empty in the entire Grassmannian of K_mu0. This verifies the
universal premise needed in Section 2.

## 4. Expected core rank on the unrestricted family

**Lemma.** If

\[
1\le k\le a,\qquad k-1\le(h-1)^2,
\tag{6}
\]

then generic actual mixed factors have tangent dimension

\[
k(a+2h-2),\qquad
Z:=\dim K_\mu=ah^2-k(a+2h-2).
\tag{7}
\]

**Proof.** Take independent first factors `e_1,...,e_k`. On each of the
`a-k` inactive first slices, the first tangent arms span the k marked
products `y_l tensor z_l`. These products are generically independent.
On the active slice i, its own two long arms span the matrix tangent
`B tensor z_i + y_i tensor C`, of dimension `2h-1`. The other `k-1`
products are generically independent in

\[
(B/\langle y_i\rangle)\otimes(C/\langle z_i\rangle),
\]

whose dimension is `(h-1)^2`. To verify nonemptiness of each such rank open,
fix the own nonzero pair, choose any `k-1` distinct quotient coordinate
products, and lift their two factors. Condition (6) allows this choice.
Every required pair-independence and quotient-rank condition is a nonempty
open in the same irreducible product of long-factor spaces, so they all
hold simultaneously. The slice rank sum is

\[
(a-k)k+k(2h-1+k-1)=k(a+2h-2).
\]

Each single-point tangent has dimension `a+2h-2`; the displayed value is
the maximal possible sum. A nonzero maximal minor proves that it holds
on a nonempty open of the unrestricted actual-factor space M. QED.

This is an unrestricted core calculation. It is compatible with failure of
expected rank on a smaller fixed-support family. In particular, the old
star-core deficit `a(k-1)` and the old pair-core reserve inequalities are
not necessary hypotheses after the openness transfer.

## 5. Stacking and the exact critical count

Assume a full-gamma universal detector is known at some tuple, with the
actual-head family of Section 3, and assume (6). Intersect the transferred
universal-detection open with the expected-core-rank open. For the resulting
common tuple, successive actual blocks reduce every current residual kernel
S by `min(gamma,dim S)`. Thus q blocks give core conormal dimension

\[
[Z-q\gamma]_+.
\tag{8}
\]

The finite determinant witnessing this stack is a nonzero polynomial on the
irreducible full actual-factor parameter space. Intersect its open with the
cross-head reconstruction opens from the pinned extended-core proof. These
cross-head coefficients are commutator matrices and do not acquire new
conditions on the core form when tails are nonzero. All blocks therefore
use the same mixed tuple and genuine rank-one factors in the original
tensor format.

Writing

\[
m=h+2q,\qquad r=aq+k,
\]

direct expansion gives the exact identity

\[
\gamma q-Z=r(a+2m-2)-am^2.
\tag{9}
\]

At the critical count `r=ceil(am^2/(a+2m-2))`, the right side is nonnegative,
so (8) is zero. This conclusion uses both the full-gamma theorem and the
unrestricted deformation; it is not justified by the old rho-only result
when rho<gamma.

The specific old detector range, new boundary extension, parity thresholds,
and remaining unproved widths are recorded separately. This general transfer
theorem by itself is not a proof of the entire assigned Friedland parent.
