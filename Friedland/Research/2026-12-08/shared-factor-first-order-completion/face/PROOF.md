# Exact first-order completion when old face points move

Started 2026-12-08 JST, baseline 3cb0f72. All statements are over C.
The [previous full-face obstruction](../../uniform-core-and-global-closure/core/GLOBAL_GROWTH_LIMITS.md)
kept every old second factor inside its old space. Here the old factors
move. The new full labels are required to have second factor in the
added space. For this precise family the first-order map is an exact
rank criterion, with no unresolved higher-order Schur terms.
Its uniform maximality is not proved. This is not a full Friedland proof.

## 1. The actual family

Let the old factor dimensions be A,B,C and let

\[
\{(x_i,y_i,z_i):1\le i\le r\}
\]

be actual factors whose full tangents span
\(W_0=\mathbb C^A\otimes\mathbb C^B\otimes\mathbb C^C\).
All full-point labels have nonzero factors, as points of the Segre cone
away from its vertex.
Adjoin a second-factor space F of dimension h>=1, and write
\(W_1=\mathbb C^A\otimes F\otimes\mathbb C^C\).

Fix K new actual points \((u_j,v_j,w_j)\), with \(v_j\in F\).
For arbitrary velocities \(f_i\in F\), move only the old second factors:

\[
(x_i,y_i,z_i)\longmapsto(x_i,y_i+\tau f_i,z_i).
\tag{1}
\]

The new points remain fixed. Every point retains all three original
tangent arms, with the same factors in each arm. Let J(tau) be the
literal Jacobian into \(W_0\oplus W_1\), using full parameter variations.
Its entries are affine in tau:

\[
J(\tau)=J_0+\tau J_1.
\]

The derivative has only the following nonzero contributions:

\[
J_1((\dot x_i,\dot y_i,\dot z_i)_i)
=\sum_i\bigl(\dot x_i\otimes f_i\otimes z_i
             +x_i\otimes f_i\otimes\dot z_i\bigr).
\tag{2}
\]

In particular, the second-arm columns have zero derivative.

Define the actual first-order map

\[
\kappa_f:\ker J_0\longrightarrow\operatorname{coker}J_0,
\qquad \kappa_f=\pi J_1|_{\ker J_0}.
\tag{3}
\]

Its source, target and entries all depend on the same old and new factors.
It is linear in the velocities f, but is not an arbitrary matrix of
the same size.

## 2. Exact rank theorem

**Theorem 1.** For the family (1), at every nonzero complex tau,

\[
\boxed{\operatorname{rank}J(\tau)
 =\operatorname{rank}J_0+\operatorname{rank}\kappa_f.}
\tag{4}
\]

Thus this family spans the whole enlarged tensor space if and only if
kappa_f is onto. Failure of that particular kappa_f cannot be repaired
by inspecting higher jets of the same family. Changing the factor
family or the velocities is a different operation.

### Literal block form

Split the columns into three lists:

* O: all old first/third arms and the old B-direction second arms;
* Q: old F-direction second arms, and new first/third/F-direction
  second arms;
* S: the new old-B-direction second arms.

With rows ordered as W0,W1, the matrix is exactly

\[
J(\tau)=
\begin{pmatrix}
J_{\rm old}&0&N\\
\tau C_f&Q&0
\end{pmatrix}.
\tag{5}
\]

Here J_old:O->W0 is onto. The columns N are
\(u_j\otimes e_b\otimes w_j\), one for every new label and old
second-factor coordinate. The matrix Q consists of the old arms
\(x_i\otimes F\otimes z_i\) and the new full tangents in W1.
The derivative C_f is precisely (2) on O. None of these matrices
has independently prescribed entries.

Choose a constant right inverse R of J_old, and let Z be a matrix
whose columns are a basis of ker J_old. The columns R and Z form
a basis of O, after choosing a basis of W0. First replace each S
column by S-O(RN), eliminating its old-face component. Then eliminate
the lower part of the O(R) pivot columns by row operations. The
unpivoted lower matrix is exactly

\[
\bigl[\ Q,\ \tau C_fZ,\ -\tau C_fRN\ \bigr].
\tag{6}
\]

For tau!=0 the last two column blocks can be divided by tau. Therefore

\[
\operatorname{rank}J(\tau)
=ABC+\operatorname{rank}[Q,C_fZ,-C_fRN].
\tag{7}
\]

At zero the rank is ABC+rank Q. Modulo im Q, the other two blocks
in (6) are exactly kappa_f: an element of ker J0 has an old-column
component \(Z\alpha-RNs\), and its Q-column component lies in ker Q.
The latter has zero J1 image. This proves (4).

This proof also supplies a compact computation of kappa_f. If L_Q
annihilates im Q with full quotient rank, its image is the image of

\[
\boxed{[L_QC_fZ,-L_QC_fRN].}
\tag{8}
\]

Changing R or a kernel/quotient basis changes this matrix only by
the appropriate invertible operations and redundant source columns.
Its rank is intrinsic.

### Why the first-order exactness is special

The retained
[general attainable-kernel criterion](../../linear-surplus-and-attainable-kernel-jets/mixed/ATTAINABLE_KERNEL_JETS.md)
already gives first-order sufficient tests, and the
[full-relation jet theorem](../../full-relation-jet-valuation/PROOF.md)
handles higher orders for arbitrary actual affine pencils.
Those statements do not assert (4) for every affine pencil.
Here it follows from the additional zero blocks in (5).

In particular, if new second factors have arbitrary old-B components,
their first/third arms also enter the upper row. The constant Q block
then becomes a tau-dependent block after old-pivot elimination, and
the proof of (4) no longer applies. The previous unchanged-face lower
bound allowed those components, but Theorem 1 has the more specific
new-point placement stated in Section 1.

## 3. Exact shear invariance and the real velocity space

Let Y:C^r->C^B have columns y_i, and let H:C^r->F have columns f_i.
For every linear map phi:C^B->F, set

\[
H'=H-\phi Y.
\tag{9}
\]

**Theorem 2.** The two families have the same tangent rank for every
tau, and \(\kappa_{H'}=\kappa_H\) as maps into coker J0.
The deformation map factors through the natural quotient

\[
\operatorname{Hom}(\mathbb C^r,F)/
\{\phi Y:\phi\in\operatorname{Hom}(\mathbb C^B,F)\}
\simeq\operatorname{Hom}(\ker Y,F).
\tag{10}
\]

If d=rank Y, this space has dimension h(r-d). In particular, after
choosing d labels whose y_i form a basis of im Y, their velocities
may all be normalized to zero.

**Proof.** On the enlarged second space, apply the invertible shear

\[
G_\tau(y+f)=y+f-\tau\phi(y),\qquad y\in\mathbb C^B, f\in F.
\]

It maps y_i+tau f_i to y_i+tau(f_i-phi(y_i)), and fixes every new
v_j in F. It therefore maps the entire actual tangent span of one
family isomorphically to the other, for every tau. At tau=0 the shear
is the identity. Differentiating its action on the Jacobian shows
that the change in J1 has the form T J0+J0 S for domain/target
linear maps; this vanishes on ker J0 modulo im J0. Equivalently,
the pure-shear family has constant rank and Theorem 1 gives zero
kappa, after which linearity in H proves equality.

Restriction H->H|kerY is onto. Its kernel consists exactly of maps
factoring through Y, and any map on im Y extends to C^B. This proves
(10). Choose phi to agree with f_i on the selected independent
y_i to obtain the normalization. QED.

Old fullness alone does not force d=B at arbitrary r. If r<AC, it
does: quotienting the old second space by span(y_i) leaves only
old second arms, whose first/third products span at most r<AC
dimensions. A nonzero quotient would prevent fullness. This covers
the critical old formats used below. Alternatively, d=B can be
imposed as a separate generic open condition.

## 4. How many old labels must move?

Suppose only m old velocities f_i are nonzero. The i-th summand
of (2) lies in

\[
f_i\otimes(\mathbb C^A\otimes z_i+x_i\otimes\mathbb C^C).
\]

For nonzero x_i,z_i its dimension is A+C-1. Its radial line
\(f_i\otimes x_i\otimes z_i\) is already in im Q, because the old
second arm includes every direction in F. Consequently

\[
\boxed{\operatorname{rank}\kappa_f\le m(A+C-2).}
\tag{11}
\]

Combining with (4), if the undeformed configuration has corank
delta0>0, full span requires

\[
m\ge\left\lceil\frac{\delta_0}{A+C-2}\right\rceil
\tag{12}
\]

when A+C>2. This is a necessary condition; it is not asserted to
be sufficient uniformly.

For nonzero factors this rank-increase bound also holds when the new
points have old-B components: im J(tau) is contained in im J0 plus
the m subspaces just displayed, each adding at most A+C-2 dimensions
after the radial line is factored out. In that broader setting the
exact equality (4) is not being used.

The previous obstruction supplies the universal lower bound
\(\delta_0\ge[KB+\sigma-\sigma']_+\), with the old/new surpluses
defined there. If h=2 and 2<=K<=min(A,C), the generic value is
exactly that expression by the retained pair theorem. Its other
branches apply for K=0,1 or overmarked K.

## 5. Fixed exact controls and sharp finite movement examples

The verifier uses a single predeclared integer tuple for each row,
the same tuple at GF1009 and GF1013, with no rank-dependent retries.
It computes an actual old right inverse and kernel, checks the
annihilation products, constructs (8) from the actual velocities,
and independently rebuilds the full original Jacobian at tau=1.

| Old format; r | New format; r+K | delta0 | Gain with one moving label | Gain with two moving labels | Minimum moved labels for this extension class |
| --- | --- | ---: | ---: | ---: | ---: |
| (6,8,6);16 | (6,10,6);18 | 16 | 10 | 16 | 2 |
| (4,4,4);7 | (4,6,4);8 | 10 | 6 | 10 | 2 |
| (5,6,5);11 | (5,8,5);13 | 8 | 8 | 8 | 1 |

For the first and third rows the generic frozen-face coranks follow
from the 2-own pair formula. For the middle row K=1, the exact
pair formula gives
\([9-7]_++[15-7]_+=10\). The universal frozen-face lower bound
also gives 10 there. Thus (11) proves the lower movement counts
for every initial full face with the stated dimensions and counts,
and the fixed integer witnesses attain them. These are exact finite
construction results, not previously unknown generic-rank formats.

The script additionally checks tau=2 at the minimal successful
movement count, and the zero-gain common-shear control on the same
factors. It saves only factors' hashes, compact rank records and code.

## 6. What remains for a general proof

For any proposed family of old seeds and new-point placements, the
remaining assertion is that the actual linear matrix space
\(H\mapsto\kappa_H\), factoring through (10), contains an onto map.
Theorem 1 makes that the exact obligation for this deformation family.
Dimension (11), individual block ranks, or finite successes do not
establish it for arbitrary dimensions. No independently generic
entries are substituted for the shared-factor expression (8).

The new pure-F placement is also a genuine restriction when K>h.
If K<=h and the K new second vectors are independent modulo the old
space, one can choose a complement F containing them. This observation
does not prove the necessary old-seed compatibility or maximal kappa
for every desired target. All such hypotheses remain explicit.
